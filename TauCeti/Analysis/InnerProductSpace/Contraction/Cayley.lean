/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Algebra.Ring.CayleyChart
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.Homogenize.Cayley
import TauCeti.Analysis.Complex.HalfPlaneUnbounded
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra
import TauCeti.Analysis.Polynomial.AtInfinity

/-!
# Cayley transform and rational von Neumann inequality

For a bounded operator `A : E →L[𝕜] E` on a real or complex inner product space `E`
(`[RCLike 𝕜]`) with nonpositive numerical range (`∀ x, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0`), the Cayley
transform `TauCeti.cayleyCoord (1 : E →L[𝕜] E) (-A) = (1 + A) * Ring.inverse (1 - A)` is a
contraction (`‖TauCeti.cayleyCoord 1 (-A)‖ ≤ 1`).

On a complex Hilbert space `H`, combining this contraction property with the disc-algebra form of
von Neumann's inequality (`ContinuousLinearMap.norm_discAlgebraCalculus_le`), we prove von
Neumann's inequality for rational functions of `A` bounded on the closed left half-plane
`{z : ℂ | z.re ≤ 0}`:
`‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c` whenever `q` has no roots in
`{z | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` there.

## Main statements

* `ContinuousLinearMap.norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos`: the Cayley transform
  `TauCeti.cayleyCoord 1 (-A)` is a contraction.
* `ContinuousLinearMap.norm_aeval_mul_ringInverse_le_of_re_inner_nonpos`: **von Neumann's inequality
  for rational functions of operators with nonpositive numerical range**.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open Complex Filter Metric Polynomial Set TauCeti TauCeti.DiscAlgebra Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Cayley

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Cayley transform `TauCeti.cayleyCoord 1 (-A) = (1 + A) * Ring.inverse (1 - A)` of a
bounded operator `A` with nonpositive numerical range is a contraction. -/
-- nolint: placement (Hilbert-space contraction theorem intentionally lives in Contraction/Cayley)
theorem norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos {A : E →L[𝕜] E}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) :
    ‖cayleyCoord (1 : E →L[𝕜] E) (-A)‖ ≤ 1 := by
  by_cases hu : IsUnit ((1 : E →L[𝕜] E) - A)
  · refine opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    set x : E := Ring.inverse ((1 : E →L[𝕜] E) - A) y
    have hxy : ((1 : E →L[𝕜] E) - A) x = y := apply_ringInverse_apply hu y
    have hVy : cayleyCoord (1 : E →L[𝕜] E) (-A) y = ((1 : E →L[𝕜] E) + A) x := by
      rw [cayleyCoord_neg, mul_def, comp_apply]
    rw [hVy, ← hxy]
    have hadd : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_add_sq (𝕜 := 𝕜) (A x) x
      rw [add_apply, one_def, id_apply, add_comm]
      linarith
    have hsub : ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := 𝕜) x (A x)
      have hre : RCLike.re ⟪x, A x⟫_𝕜 = RCLike.re ⟪A x, x⟫_𝕜 := by
        rw [← inner_conj_symm, RCLike.conj_re]
      rw [sub_apply, one_def, id_apply]
      linarith
    have hsq : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 ≤ ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 := by
      linarith [hA x]
    nlinarith [norm_nonneg (((1 : E →L[𝕜] E) + A) x), norm_nonneg (((1 : E →L[𝕜] E) - A) x)]
  · rw [cayleyCoord_neg, Ring.inverse_non_unit _ hu, mul_zero, norm_zero]
    exact zero_le_one

end Cayley

section RationalVonNeumann

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isUnit_two_clm : IsUnit (2 : H →L[ℂ] H) := by
  have h2 : (2 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) 2 := (map_ofNat _ 2).symm
  rw [h2]
  exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ (H →L[ℂ] H))

/-- Given `p, q : ℂ[X]` with `p.natDegree ≤ q.natDegree`, `q` nonvanishing on `{z | z.re ≤ 0}`,
and `‖p(z) / q(z)‖ ≤ c` there, the Cayley-transformed rational function `P / Q`, where
`P = p.homogSubst q.natDegree !![1, -1; 1, 1]` and `Q = q.homogSubst q.natDegree !![1, -1; 1, 1]`,
defines an element `G : discAlgebra 0 1` bounded by `c`. -/
private theorem exists_discAlgebra_cayleyRational {p q : ℂ[X]}
    (hdeg : p.natDegree ≤ q.natDegree) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ G : discAlgebra 0 1,
      (∀ ζ ∈ closedBall (0 : ℂ) 1, ‖DiscAlgebra.extend G ζ‖ ≤ c) ∧
      G * Polynomial.aeval (R := ℂ) (coord 0 1) (q.homogSubst q.natDegree !![1, -1; 1, 1]) =
        Polynomial.aeval (R := ℂ) (coord 0 1) (p.homogSubst q.natDegree !![1, -1; 1, 1]) := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hq 0 (by simp) (by simp)
  set d : ℕ := q.natDegree
  set P : ℂ[X] := p.homogSubst d !![1, -1; 1, 1]
  set Q : ℂ[X] := q.homogSubst d !![1, -1; 1, 1]
  -- Off `ζ = -1`, substitution along `!![1, -1; 1, 1]` is the Cayley change of variable.
  have heval : ∀ {r : ℂ[X]}, r.natDegree ≤ d → ∀ {ζ : ℂ}, ζ + 1 ≠ 0 →
      (r.homogSubst d !![1, -1; 1, 1]).eval ζ = (ζ + 1) ^ d * r.eval ((ζ - 1) / (ζ + 1)) :=
    fun hr ζ hζ1 => by
    simpa [← sub_eq_add_neg] using
      Polynomial.eval_homogSubst hr !![(1 : ℂ), -1; 1, 1] (x := ζ) (by simpa using hζ1)
  -- `Q` does not vanish anywhere on `closedBall 0 1`.
  have hQ_ne : ∀ ζ ∈ closedBall (0 : ℂ) 1, Q.eval ζ ≠ 0 := by
    intro ζ hζ
    by_cases hne : ζ = -1
    · subst hne
      rw [Polynomial.eval_homogSubst_of_mul_add_eq_zero _ _ _ (by simp)]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) (pow_ne_zero d (by norm_num))
    · have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
      rw [heval le_rfl hζ1]
      exact mul_ne_zero (pow_ne_zero d hζ1) (hq _
        (Complex.re_sub_one_div_add_one_nonpos_of_norm_le_one (by simpa [dist_eq_norm] using hζ)))
  set g : ℂ → ℂ := fun ζ => P.eval ζ / Q.eval ζ
  have hg_cont : ContinuousOn g (closedBall 0 1) :=
    P.continuous.continuousOn.div Q.continuous.continuousOn hQ_ne
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    P.differentiable.differentiableOn.div Q.differentiable.differentiableOn
      fun ζ hζ => hQ_ne ζ (ball_subset_closedBall hζ)
  have hg_eq : ∀ {ζ : ℂ}, ζ ≠ -1 →
      g ζ = p.eval ((ζ - 1) / (ζ + 1)) / q.eval ((ζ - 1) / (ζ + 1)) := fun {ζ} hne => by
    have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
    simp only [g, P, Q, heval hdeg hζ1, heval le_rfl hζ1]
    exact mul_div_mul_left _ _ (pow_ne_zero d hζ1)
  have hbound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ -1 → ‖g ζ‖ ≤ c := fun ζ hζ hne => by
    rw [hg_eq hne]
    have hnorm : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hζ
    exact hc _ (Complex.re_sub_one_div_add_one_nonpos_of_norm_le_one hnorm)
  refine ⟨DiscAlgebra.of 0 1 g hg_cont hg_diff, fun ζ hζ => ?_, ?_⟩
  · -- Pointwise bound `‖g ζ‖ ≤ c` on `closedBall 0 1` via continuity on `closure (ball 0 1)`.
    rw [DiscAlgebra.extend_of g hg_cont hg_diff hζ]
    by_cases hne : ζ = -1
    · subst hne
      exact le_on_closure (s := ball (0 : ℂ) 1)
        (fun w hw => hbound w (ball_subset_closedBall hw) (by rintro rfl; simp at hw))
        (by rw [closure_ball _ one_ne_zero]; exact hg_cont.norm)
        continuousOn_const (by rw [closure_ball _ one_ne_zero]; simp)
    · exact hbound ζ hζ hne
  · refine DiscAlgebra.ext fun ζ hζ => ?_
    rw [extend_mul, Pi.mul_apply, DiscAlgebra.extend_of g hg_cont hg_diff hζ,
      extend_aeval_coord Q hζ, extend_aeval_coord P hζ]
    exact div_mul_cancel₀ _ (hQ_ne ζ hζ)

/-- **Von Neumann's inequality for rational functions of operators with nonpositive numerical
range.** Let `A : H →L[ℂ] H` be a bounded operator on a complex Hilbert space with
`∀ x, (⟪A x, x⟫_ℂ).re ≤ 0`, and let `p, q : ℂ[X]` be complex polynomials such that `q` has no
roots in `{z : ℂ | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` for all `z` with `z.re ≤ 0`.
Then `‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c`. -/
theorem norm_aeval_mul_ringInverse_le_of_re_inner_nonpos
    {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0)
    (p q : ℂ[X]) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q)‖ ≤ c := by
  by_cases hp : p = 0
  · subst hp
    simpa using (norm_nonneg _).trans (hc 0 (by simp))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq 0 (by simp) (by simp)
  have hdeg : p.natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_forall_norm_eval_div_le hq0 (not_isBounded_setOf_re_le 0)
      fun z hz => hc z hz
  obtain ⟨G, hG_bound, hG_mul⟩ := exists_discAlgebra_cayleyRational hdeg hq hc
  set V : H →L[ℂ] H := cayleyCoord (1 : H →L[ℂ] H) (-A)
  have hA' : ∀ x : H, RCLike.re ⟪A x, x⟫_ℂ ≤ 0 :=
    fun x => by simpa only [RCLike.re_to_complex] using hA x
  have hV : ‖V‖ ≤ 1 := norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos hA'
  have hcalc_mul : discAlgebraCalculus V hV G *
      Polynomial.aeval (R := ℂ) V (q.homogSubst q.natDegree !![1, -1; 1, 1]) =
      Polynomial.aeval (R := ℂ) V (p.homogSubst q.natDegree !![1, -1; 1, 1]) := by
    rw [← discAlgebraCalculus_aeval_coord hV, ← discAlgebraCalculus_aeval_coord hV, ← map_mul,
      hG_mul]
  have hu1A : IsUnit ((1 : H →L[ℂ] H) - A) :=
    isUnit_one_sub_of_re_inner_nonpos (𝕜 := ℂ) hA'
  rw [Polynomial.aeval_cayleyCoord_one_neg_homogSubst isUnit_two_clm hu1A le_rfl,
    Polynomial.aeval_cayleyCoord_one_neg_homogSubst isUnit_two_clm hu1A hdeg] at hcalc_mul
  have hcomm_G : Commute (discAlgebraCalculus V hV G) ((1 : H →L[ℂ] H) + V) := by
    have h1V : (1 : H →L[ℂ] H) + V = discAlgebraCalculus V hV (1 + coord 0 1) := by simp
    rw [h1V, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have huV : IsUnit ((1 : H →L[ℂ] H) + V) :=
    isUnit_one_add_cayleyCoord_one isUnit_two_clm (-A)
  have hcancel : discAlgebraCalculus V hV G * Polynomial.aeval (R := ℂ) A q =
      Polynomial.aeval (R := ℂ) A p := by
    refine (huV.pow q.natDegree).mul_left_cancel ?_
    rw [← mul_assoc, ← (hcomm_G.pow_right q.natDegree).eq, mul_assoc]
    exact hcalc_mul
  have hG_eq : discAlgebraCalculus V hV G =
      Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q) := by
    rw [← hcancel, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_aeval_of_re_inner_nonpos hA q hq),
      mul_one]
  rw [← hG_eq]
  exact norm_discAlgebraCalculus_le_of_forall_norm_le hV G hG_bound

end RationalVonNeumann

end ContinuousLinearMap
