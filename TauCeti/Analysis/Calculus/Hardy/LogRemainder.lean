/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hardy.GroundState
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Hardy's inequality with a logarithmic remainder

Let `E` be a real inner product space of dimension `n` with an additive Haar measure, and let
`R` be real. For a real `C¹` function `u` supported in a closed subset of the punctured ball
`B_R ∖ {0}`,

`((n - 2) / 2)² ∫ u² / ‖x‖² + (1 / 4) ∫ u² / (‖x‖² log² (R / ‖x‖)) ≤ ∫ ‖∇u‖²`

(`TauCeti.hardy_log_remainder`). In the plane the first term vanishes, and the second one is a
Hardy-type inequality in the dimension where `∫ u² / ‖x‖²` alone obeys none. The same inequality
holds for every compactly supported `u` vanishing near the origin whose support misses the sphere
`‖x‖ = |R|` (`TauCeti.hardy_log_remainder_of_forall_norm_ne_abs`), for instance on exterior
domains.

The proof integrates by parts twice against radial fields, with `b = (n - 2) / 2` and
`h(x) = 1 / log (R / ‖x‖)`, which is smooth near the support of `u` and satisfies
`Dh(x) x = h(x)²`: the field `‖x‖⁻² x` gives `∫ ‖x‖⁻² D(u²)(x) x = -2b ∫ u² / ‖x‖²`, and the
field `h(x) ‖x‖⁻² x` gives `∫ h ‖x‖⁻² D(u²)(x) x = -∫ (2b h + h²) u² / ‖x‖²`
(`TauCeti.integral_norm_rpow_mul_mul_fderiv_apply_self`). Integrating the pointwise bound
`‖Du(x)‖² ≥ (Du(x) x)² / ‖x‖² ≥ -(2b + h) u Du(x) x / ‖x‖² - (b + h / 2)² u² / ‖x‖²`, the
square of `Du(x) x + (b + h / 2) u` being nonnegative, and inserting the two identities gives the
inequality. For `R = 0` the logarithmic term is `0` by the conventions of division by zero, and
the inequality is Hardy's (`TauCeti.groundState_identity`).

## Main results

* `TauCeti.hardy_log_remainder`: Hardy's inequality with a logarithmic remainder in the ball
  `B_R`.
* `TauCeti.hardy_log_remainder_of_forall_norm_ne_abs`: the same inequality for every `u` with
  compact support away from the origin and the sphere `‖x‖ = |R|`.

## References

* R. L. Frank, *Sobolev inequalities and uncertainty principles in mathematical physics, part I*,
  lecture notes, LMU Munich, 2011: Hardy's inequality and the ground state substitution.
-/

public section

namespace TauCeti

open MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise bound behind the logarithmic remainder: for a linear functional `ℓ`, a vector
`x` and reals `c`, `k`, the square `(ℓ x + k c)² ≥ 0` and `|ℓ x| ≤ ‖ℓ‖ ‖x‖` give
`-2k ‖x‖⁻² c ℓ x - k² ‖x‖⁻² c² ≤ ‖ℓ‖²`. -/
private theorem neg_mul_sub_le_sq_norm (ℓ : E →L[ℝ] ℝ) (x : E) (c k : ℝ) :
    -(2 * k) * (‖x‖ ^ (-2 : ℝ) * (c * ℓ x)) - k ^ 2 * (‖x‖ ^ (-2 : ℝ) * c ^ 2) ≤ ‖ℓ‖ ^ 2 := by
  have hq : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  have hP : ‖x‖ ^ (-2 : ℝ) * ℓ x ^ 2 ≤ ‖ℓ‖ ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [hq, inv_mul_le_iff₀ (by positivity), ← mul_pow, sq_le_sq, abs_mul, abs_norm, abs_norm,
      mul_comm]
    exact (Real.norm_eq_abs _ ▸ ℓ.le_opNorm x)
  have hsq : 0 ≤ ‖x‖ ^ (-2 : ℝ) * (ℓ x + k * c) ^ 2 := by positivity
  linear_combination hP + hsq

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The weights `‖x‖⁻² / log (R / ‖x‖) ^ k` are integrable against every continuous function
vanishing off the support of `u`. -/
private theorem integrable_norm_rpow_mul_inv_log_pow_mul [IsFiniteMeasureOnCompacts μ]
    {R : ℝ} {u : E → ℝ} (hc : HasCompactSupport u) (h0 : (0 : E) ∉ tsupport u)
    (hL : ∀ x ∈ tsupport u, Real.log R - Real.log ‖x‖ ≠ 0) (k : ℕ) {F : E → ℝ}
    (hF : Continuous F)
    (hF0 : ∀ x ∉ tsupport u, F x = 0) :
    Integrable (fun x ↦ ‖x‖ ^ (-2 : ℝ) * (Real.log R - Real.log ‖x‖)⁻¹ ^ k * F x) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (ContinuousOn.integrableOn_compact hc.isCompact fun x hx ↦ ?_) fun x hx ↦ by simp [hF0 x hx]
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  refine ((((contDiffAt_norm_rpow_of_ne (n := 0) _ hx0).continuousAt).mul (ContinuousAt.pow ?_ k)
    ).mul hF.continuousAt).continuousWithinAt
  exact (continuousAt_const.sub (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx0))).inv₀
    (hL x hx)

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Integration by parts of `D(u²)(x) x` against the weight `‖x‖⁻² / log (R / ‖x‖)`, with the
logarithm written as `log R - log ‖x‖`: the radial derivative of its reciprocal `h` is `h²`. -/
private theorem integral_inv_log_mul_fderiv_sq_apply_self {R : ℝ} {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (h0 : (0 : E) ∉ tsupport u)
    (hL : ∀ x ∈ tsupport u, Real.log R - Real.log ‖x‖ ≠ 0) :
    ∫ x, ‖x‖ ^ (-2 : ℝ) * (Real.log R - Real.log ‖x‖)⁻¹ *
        fderiv ℝ (fun y ↦ u y ^ 2) x x ∂μ =
      -∫ x, ‖x‖ ^ (-2 : ℝ) * ((finrank ℝ E + -2) * (Real.log R - Real.log ‖x‖)⁻¹ +
        ((Real.log R - Real.log ‖x‖)⁻¹) ^ 2) * u x ^ 2 ∂μ := by
  have hne {x : E} (hx : x ∈ tsupport u) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hd {x : E} (hx : x ∈ tsupport u) :
      HasFDerivAt (fun y : E ↦ (Real.log R - Real.log ‖y‖)⁻¹)
        ((-((Real.log R - Real.log ‖x‖) ^ 2)⁻¹) • (0 - (‖x‖ ^ 2)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv (hL x hx)).comp_hasFDerivAt x
      ((hasFDerivAt_const _ x).sub (hasFDerivAt_log_norm_of_ne (hne hx)))
  have hsub : tsupport (fun y ↦ u y ^ 2) ⊆ tsupport u :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u
  rw [integral_norm_rpow_mul_mul_fderiv_apply_self (φ := fun y ↦ (Real.log R - Real.log ‖y‖)⁻¹)
    (-2) (hu.pow 2)
    (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)) (fun h ↦ h0 (hsub h)) fun x hx ↦
      (contDiffAt_const.sub (ContDiffAt.log (contDiffAt_norm ℝ (hne (hsub hx)))
        (norm_ne_zero_iff.2 (hne (hsub hx))))).inv (hL x (hsub hx))]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport u
  · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (hne hx)
    have hLx := hL x hx
    rw [(hd hx).fderiv]
    simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Hardy's inequality with a logarithmic remainder, with the weights written as
`q(x) = ‖x‖ ^ (-2)` and `h(x) = (log R - log ‖x‖)⁻¹`. -/
private theorem hardy_log_remainder_aux {R : ℝ} {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (h0 : (0 : E) ∉ tsupport u)
    (hL : ∀ x ∈ tsupport u, Real.log R - Real.log ‖x‖ ≠ 0) :
    (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
        (∫ x, ‖x‖ ^ (-2 : ℝ) * (Real.log R - Real.log ‖x‖)⁻¹ ^ 0 * u x ^ 2 ∂μ) +
      1 / 4 * ∫ x, ‖x‖ ^ (-2 : ℝ) * (Real.log R - Real.log ‖x‖)⁻¹ ^ 2 * u x ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ((finrank ℝ E : ℝ) - 2) / 2 = b := ⟨_, rfl⟩
  have hn : (finrank ℝ E : ℝ) + -2 = 2 * b := by rw [← hb]; ring
  rw [hb]
  have hsub : tsupport (fun y ↦ u y ^ 2) ⊆ tsupport u :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u
  set q : E → ℝ := fun x ↦ ‖x‖ ^ (-2 : ℝ)
  set h : E → ℝ := fun x ↦ (Real.log R - Real.log ‖x‖)⁻¹
  set P : E → ℝ := fun x ↦ fderiv ℝ (fun y ↦ u y ^ 2) x x with hP_def
  -- the five functions to integrate are `q h ^ k P` and `q h ^ k u²`
  have iP (k : ℕ) : Integrable (fun x ↦ q x * h x ^ k * P x) μ :=
    integrable_norm_rpow_mul_inv_log_pow_mul hc h0 hL k
      (((hu.pow 2).continuous_fderiv one_ne_zero).clm_apply continuous_id) fun x hx ↦ by
        simp [hP_def, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h)]
  have iU (k : ℕ) : Integrable (fun x ↦ q x * h x ^ k * u x ^ 2) μ :=
    integrable_norm_rpow_mul_inv_log_pow_mul hc h0 hL k (hu.continuous.pow 2) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  -- the two integrations by parts
  have e1 : ∫ x, q x * h x ^ 0 * P x ∂μ = -(2 * b * ∫ x, q x * h x ^ 0 * u x ^ 2 ∂μ) := by
    simp only [pow_zero, mul_one, ← hn]
    exact integral_norm_rpow_mul_fderiv_apply_self (-2) (hu.pow 2)
      (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)) fun h ↦ h0 (hsub h)
  have e2 : ∫ x, q x * h x ^ 1 * P x ∂μ =
      -(2 * b * ∫ x, q x * h x ^ 1 * u x ^ 2 ∂μ + ∫ x, q x * h x ^ 2 * u x ^ 2 ∂μ) := by
    rw [← integral_const_mul, ← integral_add ((iU 1).const_mul _) (iU 2)]
    simp only [pow_one]
    rw [integral_inv_log_mul_fderiv_sq_apply_self hu hc h0 hL, hn]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ by ring))
  -- integrate the pointwise bound
  have hmono : ∫ x, (-b * (q x * h x ^ 0 * P x) - 1 / 2 * (q x * h x ^ 1 * P x) -
      b ^ 2 * (q x * h x ^ 0 * u x ^ 2) - b * (q x * h x ^ 1 * u x ^ 2) -
        1 / 4 * (q x * h x ^ 2 * u x ^ 2)) ∂μ ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
    refine integral_mono (by exact (((((iP 0).const_mul _).sub ((iP 1).const_mul _)).sub
      ((iU 0).const_mul _)).sub ((iU 1).const_mul _)).sub ((iU 2).const_mul _))
      (((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
        (hc.mono' (Function.support_subset_iff'.2 fun x hx ↦ by
          simp [fderiv_of_notMem_tsupport ℝ hx]))) fun x ↦ ?_
    have hsq : P x = 2 * u x * fderiv ℝ u x x := by
      simp [hP_def, ((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    linear_combination neg_mul_sub_le_sq_norm (fderiv ℝ u x) x (u x) (b + h x / 2) +
      (-b * q x - 1 / 2 * q x * h x) * hsq
  rw [integral_sub, integral_sub, integral_sub, integral_sub] at hmono
  · simp only [integral_const_mul] at hmono
    linear_combination hmono + b * e1 + 1 / 2 * e2
  all_goals first
    | exact (iU _).const_mul _ | exact (iP _).const_mul _
    | exact ((iP 0).const_mul _).sub ((iP 1).const_mul _)
    | exact (((iP 0).const_mul _).sub ((iP 1).const_mul _)).sub ((iU 0).const_mul _)
    | exact ((((iP 0).const_mul _).sub ((iP 1).const_mul _)).sub ((iU 0).const_mul _)).sub
        ((iU 1).const_mul _)

variable (μ) in
/-- **Hardy's inequality with a logarithmic remainder**, for every real `R` such that the sphere
of radius `|R|` misses the support of `u`. Let `E` be a real inner product space of dimension `n`
with an additive Haar measure. For a real `C¹` function `u` supported in a compact subset of
`E ∖ {0}` that does not meet the sphere `‖x‖ = |R|`,
`((n - 2) / 2)² ∫ u² / ‖x‖² + (1 / 4) ∫ u² / (‖x‖² log² (R / ‖x‖)) ≤ ∫ ‖∇u‖²`.
For `R = 0` the logarithmic term is `0` by the conventions of division by zero. -/
theorem hardy_log_remainder_of_forall_norm_ne_abs {R : ℝ} {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (h0 : (0 : E) ∉ tsupport u)
    (hR : ∀ x ∈ tsupport u, ‖x‖ ≠ |R|) :
    (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * (∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ) +
        1 / 4 * ∫ x, u x ^ 2 / (‖x‖ ^ 2 * Real.log (R / ‖x‖) ^ 2) ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  rcases eq_or_ne R 0 with rfl | hR0
  · -- for `R = 0` this is Hardy's inequality, by the ground state identity
    have h := groundState_identity (μ := μ) hu hc h0
    have : 0 ≤ ∫ x, ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) *
        ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (((finrank ℝ E : ℝ) - 2) / 2) * u y) x‖ ^ 2 ∂μ :=
      integral_nonneg fun x ↦ by positivity
    simp only [zero_div, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, div_zero, integral_zero, add_zero]
    linarith
  have hne {x : E} (hx : x ∈ tsupport u) : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ hx)
  convert hardy_log_remainder_aux (μ := μ) hu hc h0 (R := R) (fun x hx ↦ by
    rw [sub_ne_zero, ← Real.log_abs R]
    exact fun h ↦ hR x hx (Real.log_injOn_pos (abs_pos.2 hR0) (hne hx) h).symm) using 3
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [div_eq_inv_mul]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport u
    · rw [Real.log_div hR0 (hne hx).ne']
      simp only [Real.rpow_neg (norm_nonneg x), Real.rpow_two, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]

variable (μ) in
/-- **Hardy's inequality with a logarithmic remainder.** Let `E` be a real inner product space of
dimension `n` with an additive Haar measure. For a real `C¹` function `u` supported in a closed
subset of `B_R ∖ {0}`, where `B_R` is the open ball of radius `R` about the origin,
`((n - 2) / 2)² ∫ u² / ‖x‖² + (1 / 4) ∫ u² / (‖x‖² log² (R / ‖x‖)) ≤ ∫ ‖∇u‖²`. The support
is then compact, since `E` is finite-dimensional. -/
theorem hardy_log_remainder {R : ℝ} {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : (0 : E) ∉ tsupport u) (hR : tsupport u ⊆ Metric.ball 0 R) :
    (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * (∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ) +
        1 / 4 * ∫ x, u x ^ 2 / (‖x‖ ^ 2 * Real.log (R / ‖x‖) ^ 2) ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  refine hardy_log_remainder_of_forall_norm_ne_abs μ hu
    (Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport u)
      (Metric.isBounded_ball.subset hR)) h0 fun x hx ↦ ?_
  have hx := mem_ball_zero_iff.1 (hR hx)
  rw [abs_of_pos ((norm_nonneg x).trans_lt hx)]
  exact hx.ne

end TauCeti
