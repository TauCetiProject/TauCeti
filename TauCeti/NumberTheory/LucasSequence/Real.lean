/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.NumberTheory.LucasSequence.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# Growth of real Lucas sequences of the second kind

For real parameters `P` and `Q`, the value `lucasV P Q n = xⁿ + yⁿ` is the `n`-th power sum of the
two roots `x`, `y` of `X² - P X + Q` (`TauCeti.lucasV_add_mul`). Its growth is decided by the sign
of the discriminant `P² - 4 Q`.

* If `P² ≤ 4 Q`, the roots are complex conjugates of absolute value `√Q`, so
  `|lucasV P Q n| ≤ 2 √Qⁿ`.
* If `4 Q < P²`, the roots are real and distinct, and the larger of their squares is some `r > Q`;
  then `lucasV P Q (2 n) = x²ⁿ + y²ⁿ ≥ rⁿ`.

For an adjacency eigenvalue `λ` of a `(q + 1)`-regular graph, `lucasV λ q m` is the contribution of
`λ` to the number of closed non-backtracking walks of length `m`, and the two regimes separate the
eigenvalues allowed in a Ramanujan graph, `|λ| ≤ 2 √q`, from the others.

## Main results

* `TauCeti.abs_lucasV_le_of_sq_le`: if `P² ≤ 4 Q`, then `|lucasV P Q n| ≤ 2 √Qⁿ`.
* `TauCeti.exists_lt_forall_pow_le_lucasV_two_mul`: if `4 Q < P²`, there is `r > Q` with
  `rⁿ ≤ lucasV P Q (2 n)` for every `n`.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- **Lucas sequences with a nonpositive discriminant.** If `P² ≤ 4 Q`, then
`|lucasV P Q n| ≤ 2 √Qⁿ`: the roots of `X² - P X + Q` are complex conjugates of absolute value
`√Q`. -/
theorem abs_lucasV_le_of_sq_le {P Q : ℝ} (h : P ^ 2 ≤ 4 * Q) (n : ℕ) :
    |lucasV P Q n| ≤ 2 * √Q ^ n := by
  -- the root `z = P / 2 + i √(4 Q - P²) / 2` and its conjugate
  have hd := Real.sq_sqrt (sub_nonneg.2 h)
  set z : ℂ := ⟨P / 2, √(4 * Q - P ^ 2) / 2⟩
  have hadd : z + conj z = P := Complex.ext (by simp [z]) (by simp [z])
  have hnormSq : Complex.normSq z = Q := by
    rw [Complex.normSq_mk]
    linear_combination hd / 4
  have hmul : z * conj z = Q := by rw [Complex.mul_conj, hnormSq]
  have hV : ((lucasV P Q n : ℝ) : ℂ) = z ^ n + conj z ^ n := by
    rw [← lucasV_add_mul, hadd, hmul]
    exact map_lucasV Complex.ofRealHom P Q n
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hV]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_pow, norm_pow, Complex.norm_conj, Complex.norm_def, hnormSq]
  ring

/-- **Lucas sequences with a positive discriminant.** If `4 Q < P²`, there is `r > Q` such that
`rⁿ ≤ lucasV P Q (2 n)` for every `n`: the roots `x`, `y` of `X² - P X + Q` are real with
`x² + y² = P² - 2 Q > 2 Q`, and `r = max (x², y²)`. -/
theorem exists_lt_forall_pow_le_lucasV_two_mul {P Q : ℝ} (h : 4 * Q < P ^ 2) :
    ∃ r, Q < r ∧ ∀ n, r ^ n ≤ lucasV P Q (2 * n) := by
  -- the real roots `x, y = (P ± √(P² - 4 Q)) / 2`
  have hd := Real.sq_sqrt (sub_nonneg.2 h.le)
  set x := (P + √(P ^ 2 - 4 * Q)) / 2
  set y := (P - √(P ^ 2 - 4 * Q)) / 2
  have hV (n : ℕ) : lucasV P Q n = x ^ n + y ^ n := by
    rw [← lucasV_add_mul]
    congr 1
    · ring
    · linear_combination hd / 4
  refine ⟨max (x ^ 2) (y ^ 2), ?_, fun n ↦ ?_⟩
  · have hsum : x ^ 2 + y ^ 2 = P ^ 2 - 2 * Q := by linear_combination hd / 2
    by_contra! hle
    linarith [max_le_iff.1 hle]
  · rw [hV, pow_mul, pow_mul]
    rcases le_total (x ^ 2) (y ^ 2) with hxy | hxy
    · rw [max_eq_right hxy]
      linarith [pow_nonneg (sq_nonneg x) n]
    · rw [max_eq_left hxy]
      linarith [pow_nonneg (sq_nonneg y) n]

end TauCeti
