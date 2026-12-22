import Mathlib

/-!
# Kräuter's minimum positive permanent conjecture for sign matrices

Source: https://yair-lavi.com/mincs-list/conjecture-36/ (Minc's list, Conjecture 36)
Credit: @dogebi

Conjecture 36 (Kräuter 1985): the minimum value of the permanent on the set of
`n x n` matrices with entries in `{+1, -1}` having positive permanent is
`2 ^ (n - floor (log₂ (n + 1)))`.

Since `2 ^ (n - Nat.log 2 (n + 1)) > 0`, the statement "the minimum positive value of
`Matrix.permanent` on the sign matrices of order `n` equals `krauterValue n`" unfolds to
exactly the two conjuncts of `main`: some sign matrix attains `krauterValue n` (a positive
value), and every sign matrix with positive permanent has permanent at least `krauterValue n`.

Conventions:
* A sign matrix of order `n` is a `Matrix (Fin n) (Fin n) ℤ` all of whose entries are `1` or `-1`.
* `Matrix.permanent A = ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) i`. The source defines
  `per A = ∑ σ, ∏ i, A i (σ i)`; the two sums agree term by term after reindexing by
  `σ ↦ σ⁻¹`, so they define the same function and no content is lost.
* `Nat.log 2 (n + 1)` is `floor (log₂ (n + 1))`, and `n - Nat.log 2 (n + 1)` is ordinary
  natural subtraction (`Nat.log 2 (n + 1) ≤ n` always holds, so nothing is truncated).
* `krauterValue n` is the natural number `2 ^ (n - Nat.log 2 (n + 1))` cast into `ℤ`,
  matching the integer values of the permanent.
-/

namespace OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent

/-- The conjectured minimum positive permanent of an `n x n` sign matrix:
`2 ^ (n - floor (log₂ (n + 1)))`, as an integer. -/
def krauterValue (n : ℕ) : ℤ := (2 ^ (n - Nat.log 2 (n + 1)) : ℕ)

/-- Kräuter's conjecture: for every `n ≥ 1`, the least positive permanent of an
`n x n` sign matrix is `krauterValue n`, in the sense that some sign matrix attains
this (positive) value and no sign matrix has a positive permanent below it. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      Matrix.permanent A = krauterValue n) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) →
      0 < Matrix.permanent A →
      krauterValue n ≤ Matrix.permanent A) := by
  sorry

end OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent
