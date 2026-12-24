/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Contraction.Cayley
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Von Neumann's inequality for rational functions

If a bounded operator `A` on a complex inner product space satisfies `re ⟪A x, x⟫ ≤ 0` for all `x`,
and `|p / q| ≤ c` on the open left half-plane, then `‖p(A) q(A)⁻¹‖ ≤ c` (J. von Neumann, Math.
Nachr. **4** (1951), 258–281). This is
`ContinuousLinearMap.norm_aeval_mul_ringInverse_le_of_re_inner_nonpos`. On a Hilbert space and for
`q ≠ 0`, `p(A) = F * q(A)` with `‖F‖ ≤ c`, whether or not `q(A)` is invertible
(`ContinuousLinearMap.exists_norm_le_mul_aeval_eq_of_re_inner_nonpos`). The proof uses the
disc-algebra calculus of the Cayley transform `(1 + A)(1 - A)⁻¹`.
-/

public section

namespace ContinuousLinearMap

open Complex InnerProductSpace Metric Polynomial TauCeti UniformSpace

/-- **Von Neumann's inequality for rational functions, without inverses.** On a complex Hilbert
space, if `re ⟪A x, x⟫ ≤ 0` for all `x`, `q ≠ 0` and `‖p.eval z / q.eval z‖ ≤ c` whenever
`z.re < 0`, then `p(A) = F * q(A)` for an operator `F` with `‖F‖ ≤ c`. The operator `q(A)` need not
be invertible: `F` is `(p / q)(A)` after cancelling common factors. -/
theorem exists_norm_le_mul_aeval_eq_of_re_inner_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {p q : ℂ[X]} (hq : q ≠ 0) {c : ℝ}
    (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ F : H →L[ℂ] H, ‖F‖ ≤ c ∧ F * aeval A q = aeval A p := by
  set V : H →L[ℂ] H := cayleyCoord 1 (-A)
  have hV : ‖V‖ ≤ 1 := norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos hA
  have hu : IsUnit (1 + -A) := by simpa [← sub_eq_add_neg] using
    A.isUnit_smul_one_sub_of_re_inner_le (a := 0) (by simpa using hA) (z := 1) (by simp)
  have hVu : IsUnit (V + 1) := by
    rw [add_comm]
    exact isUnit_one_add_cayleyCoord_one (.ofNat_of_algebra (K := ℂ) two_ne_zero.isUnit) (-A)
  have hVA : V - 1 = (V + 1) * A := by
    linear_combination (norm := noncomm_ring) (cayleyCoord_mul_add hu : V * (1 + -A) = 1 - -A)
  -- Substitute `(ζ - 1) / (ζ + 1)` and clear denominators.
  obtain ⟨n, hpn, hqn⟩ := exists_ge_ge p.natDegree q.natDegree
  have haeval {r : ℂ[X]} (hr : r.natDegree ≤ n) :
      aeval V (r.homogSubst n !![1, -1; 1, 1]) = (V + 1) ^ n * aeval A r := by
    simpa using aeval_homogSubst_of_eq_mul hr !![1, -1; 1, 1] (x := V) (y := A)
      (by simpa [← sub_eq_add_neg] using hVA)
  have hbound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖(p.homogSubst n !![1, -1; 1, 1]).eval ζ /
      (q.homogSubst n !![1, -1; 1, 1]).eval ζ‖ ≤ c := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    have hζ1 : ζ + 1 ≠ 0 := add_comm 1 ζ ▸ slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hζ)
    have heval {r : ℂ[X]} (hr : r.natDegree ≤ n) : (r.homogSubst n !![1, -1; 1, 1]).eval ζ =
        (ζ + 1) ^ n * r.eval ((ζ - 1) / (ζ + 1)) := by
      simpa [← sub_eq_add_neg] using
        eval_homogSubst hr !![1, -1; 1, 1] (x := ζ) (by simpa using hζ1)
    rw [heval hpn, heval hqn, mul_div_mul_left _ _ (pow_ne_zero n hζ1)]
    exact hc _ (re_sub_div_add_neg (by rwa [norm_one]))
  obtain ⟨f, hf, hfq⟩ := DiscAlgebra.exists_norm_le_mul_aeval_coord_eq one_pos
    ((homogSubst_eq_zero_iff hqn (by norm_num [Matrix.det_fin_two_of])).not.2 hq) hbound
  refine ⟨discAlgebraCalculus V hV f, (norm_discAlgebraCalculus_le hV f).trans hf,
    (hVu.pow n).mul_left_cancel ?_⟩
  have hcomm : Commute (discAlgebraCalculus V hV f) ((V + 1) ^ n) := by
    simpa using (Commute.all f ((DiscAlgebra.coord 0 1 + 1) ^ n)).map (discAlgebraCalculus V hV)
  rw [← mul_assoc, ← hcomm.eq, mul_assoc, ← haeval hpn, ← haeval hqn]
  simpa using congr(discAlgebraCalculus V hV $hfq)

/-- **Von Neumann's inequality for rational functions.** If `re ⟪A x, x⟫ ≤ 0` for all `x` and
`‖p.eval z / q.eval z‖ ≤ c` whenever `z.re < 0`, then `‖p(A) * Ring.inverse q(A)‖ ≤ c`. The space
need not be complete; if `q(A)` is not invertible, the left side is `0`. -/
theorem norm_aeval_mul_ringInverse_le_of_re_inner_nonpos {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (p q : ℂ[X])
    {c : ℝ} (hc : ∀ z : ℂ, z.re < 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖aeval A p * Ring.inverse (aeval A q)‖ ≤ c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc (-1) (by simp))
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using hc0
  by_cases hu : IsUnit (aeval A q)
  · have hA' : ∀ y : Completion H, (⟪A.completion y, y⟫_ℂ).re ≤ 0 := fun y => by
      induction y using Completion.induction_on with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih y => simpa using hA y
    obtain ⟨F, hF, hFq⟩ := exists_norm_le_mul_aeval_eq_of_re_inner_nonpos hA' hq hc
    have h (x : H) : ‖aeval A p x‖ ≤ c * ‖aeval A q x‖ := by
      rw [← Completion.norm_coe, ← Completion.norm_coe (aeval A q x), ← aeval_completion_apply_coe,
        ← aeval_completion_apply_coe, ← hFq]
      exact F.le_of_opNorm_le hF _
    refine opNorm_le_bound _ hc0 fun y => ?_
    simpa only [mul_apply_eq_comp, apply_ringInverse_apply hu] using h (Ring.inverse (aeval A q) y)
  · rwa [Ring.inverse_non_unit _ hu, mul_zero, norm_zero]

end ContinuousLinearMap
