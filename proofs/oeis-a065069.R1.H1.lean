import OMAReductions.R_oeis_a065069_R1
-- Step oeis-a065069.R1.H1: hypothesis H1 of reduction oeis-a065069.R1
-- Credit: @muhuuh

/-! For each listed index `n`, a prime `p ∣ n` with `p² ∣ F(n)` (found offline; `F(n)` is evaluated
by `norm_num`'s `Nat.fib` extension, fast doubling). -/

private lemma ns {x : ℕ} (p : ℕ) (hp : 2 ≤ p) (h : p * p ∣ x) : ¬ Squarefree x := by
  intro hs
  have hu := hs p h
  rw [Nat.isUnit_iff] at hu
  omega

set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_oeis_a065069_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ns 2 (by norm_num) (by norm_num), ns 5 (by norm_num) (by norm_num), ns 7 (by norm_num) (by norm_num), ns 13 (by norm_num) (by norm_num), ns 11 (by norm_num) (by norm_num), ns 17 (by norm_num) (by norm_num), ns 29 (by norm_num) (by norm_num), ns 37 (by norm_num) (by norm_num), ns 47 (by norm_num) (by norm_num), ns 41 (by norm_num) (by norm_num), ns 61 (by norm_num) (by norm_num), ns 89 (by norm_num) (by norm_num), ns 53 (by norm_num) (by norm_num), ns 43 (by norm_num) (by norm_num), ns 113 (by norm_num) (by norm_num), ns 73 (by norm_num) (by norm_num), ns 109 (by norm_num) (by norm_num), ns 233 (by norm_num) (by norm_num), ns 59 (by norm_num) (by norm_num), ns 199 (by norm_num) (by norm_num), ns 67 (by norm_num) (by norm_num), ns 97 (by norm_num) (by norm_num), ns 71 (by norm_num) (by norm_num), ns 149 (by norm_num) (by norm_num), ns 139 (by norm_num) (by norm_num), ns 281 (by norm_num) (by norm_num), ns 421 (by norm_num) (by norm_num), ns 137 (by norm_num) (by norm_num), ns 103 (by norm_num) (by norm_num), ns 157 (by norm_num) (by norm_num), ns 307 (by norm_num) (by norm_num), ns 521 (by norm_num) (by norm_num), ns 173 (by norm_num) (by norm_num), ns 127 (by norm_num) (by norm_num), ns 131 (by norm_num) (by norm_num), ns 557 (by norm_num) (by norm_num), ns 269 (by norm_num) (by norm_num), ns 193 (by norm_num) (by norm_num), ns 197 (by norm_num) (by norm_num), ns 353 (by norm_num) (by norm_num), ns 461 (by norm_num) (by norm_num)]
