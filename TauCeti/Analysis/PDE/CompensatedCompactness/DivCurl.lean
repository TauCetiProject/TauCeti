/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import TauCeti.MeasureTheory.Integral.MaximalFunction.LIntegral
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Coifman–Lions–Meyer–Semmes div–curl lemma

This file proves the compensated compactness estimate of Coifman, Lions, Meyer and Semmes (1993)
on a finite-dimensional real inner product space `E` of dimension `n ≥ 2` equipped with an
additive Haar measure `μ`.

Using the smooth maximal function `TauCeti.MaximalFunction.smoothMaximalFunction` (`M_φ f`),
we prove the
pointwise and integrated div–curl estimates for a globally solenoidal vector field `V : E → E`
(`TauCeti.IsSolenoidalOn μ ⊤ V`) paired with the gradient `∇π` of a `C¹` scalar potential
`π : E → ℝ`.

## Main results

* `TauCeti.smoothMaximalFunction_inner_gradient_le`: for `V` solenoidal on `⊤`, `π` of
  class `C¹`, `φ ∈ C_c¹(B(0, 1))` with `‖∇φ‖ ≤ M`, and exponents `1 < α`, `1 ≤ β < n` with
  `α⁻¹ + β⁻¹ = 1 + n⁻¹`,
  `M_φ(⟪V, ∇π⟫)(x) ≤ C(n, α, β, M, μ) · (M(‖V‖ₑ^α)(x))^(1/α) · (M(‖∇π‖ₑ^β)(x))^(1/β)`.
* `TauCeti.exists_lintegral_smoothMaximalFunction_inner_gradient_le`: for `1 < p < ∞` with
  Hölder conjugate `p'`, there is a finite constant `C = C(n, p, M, μ)` such that every globally
  solenoidal `V` and every `C¹` potential `π` satisfy
  `∫⁻ x, M_φ(⟪V, ∇π⟫)(x) ∂μ ≤ C · ‖V‖_{Lᵖ} · ‖∇π‖_{L^{p'}}`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set MaximalFunction
open scoped ENNReal Gradient RealInnerProductSpace

section DivCurl

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: the gradient of the dilated profile `y ↦ t⁻ⁿ φ(t⁻¹ • (x - y))` has norm at most
`t^{-(n+1)} * M`. -/
private theorem norm_gradient_dilate_profile_le {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (y : E) :
    ‖∇ (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z))) y‖ ≤
      t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
  rw [norm_gradient_eq_norm_fderiv]
  -- Compute the Fréchet derivative of the dilated profile by the chain rule.
  have hfd : HasFDerivAt (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z)))
      (t ^ (-(finrank ℝ E : ℝ)) •
        ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))) y := by
    have h1 : HasFDerivAt (fun z : E => t⁻¹ • (x - z))
        ((-t⁻¹) • ContinuousLinearMap.id ℝ E) y := by
      have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
        simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
      have h2 : HasFDerivAt (fun z : E => t⁻¹ • (x - z))
          (t⁻¹ • (-ContinuousLinearMap.id ℝ E)) y := hsub.const_smul t⁻¹
      simpa [neg_smul, smul_neg] using h2
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp y h1).const_mul _
  rw [hfd.fderiv]
  -- Bound the operator norm and combine the powers of `t`.
  have hnorm_le :
      ‖t ^ (-(finrank ℝ E : ℝ)) •
        ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))‖ ≤
        t ^ (-(finrank ℝ E : ℝ)) * (‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    gcongr
    calc ‖(fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E)‖
        ≤ ‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * ‖(-t⁻¹) • ContinuousLinearMap.id ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 ht)]
          exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) ContinuousLinearMap.norm_id_le
  calc ‖t ^ (-(finrank ℝ E : ℝ)) •
          ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))‖
      ≤ t ^ (-(finrank ℝ E : ℝ)) * (‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹) := hnorm_le
    _ ≤ t ^ (-(finrank ℝ E : ℝ)) * (M * t⁻¹) := by
        gcongr
        rw [← norm_gradient_eq_norm_fderiv]
        exact hM _
    _ = t ^ (-(finrank ℝ E : ℝ)) * t ^ (-1 : ℝ) * M := by
        rw [Real.rpow_neg_one]; ring
    _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
        rw [← Real.rpow_add ht]; ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: the dilated profile `y ↦ t⁻ⁿ φ(t⁻¹ • (x - y))` is `C¹` with compact support
contained in `ball x t` and gradient norm bounded by `t^{-(n+1)} * M`. -/
private theorem dilate_profile_props {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    (x : E) {t : ℝ} (ht : 0 < t) :
    let φt : E → ℝ := fun y => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))
    ContDiff ℝ 1 φt ∧ HasCompactSupport φt ∧ tsupport φt ⊆ ball x t ∧
      ∀ y, ‖∇ φt y‖ ≤ t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
  intro φt
  -- Regularity and support containment follow from the affine rescaling `y ↦ t⁻¹ • (x - y)`.
  have haff : ContDiff ℝ 1 (fun y : E => t⁻¹ • (x - y)) :=
    contDiff_const.smul (contDiff_const.sub contDiff_id)
  have hφt : ContDiff ℝ 1 φt := contDiff_const.mul (hφ.comp haff)
  have htsupp : tsupport φt ⊆ ball x t := by
    have hcomp_supp : tsupport φt ⊆ (fun y : E => t⁻¹ • (x - y)) ⁻¹' tsupport φ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).preimage haff.continuous)
      intro y hy
      have hφy : t⁻¹ • (x - y) ∈ Function.support φ := fun h0 => hy (by simp [φt, h0])
      exact subset_tsupport φ hφy
    intro y hy
    have hmem := hsupp (hcomp_supp hy)
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      inv_mul_lt_iff₀ ht, mul_one] at hmem
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hmem
  have hcs : HasCompactSupport φt :=
    (isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport φt)
      (htsupp.trans ball_subset_closedBall)
  exact ⟨hφt, hcs, htsupp, norm_gradient_dilate_profile_le hφ hM x ht⟩

/-- Helper: integrate by parts against a globally solenoidal field `V` and bound the dilated
convolution by the ball integral of `‖V‖ * ‖π - c‖`. -/
private theorem enorm_integral_dilate_inner_gradient_le (μ : Measure E)
    {V : E → E} (hVdiv : IsSolenoidalOn μ ⊤ V)
    {π : E → ℝ} (hπ : ContDiff ℝ 1 π) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    (x : E) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hVdiv' := isSolenoidalOn_iff_hasWeakDivergenceOn.1 hVdiv
  have hVloc : LocallyIntegrable V μ := locallyIntegrableOn_univ.1 hVdiv'.locallyIntegrableOn
  set φt : E → ℝ := fun y => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))
  obtain ⟨hφt_cd, hφt_cs, hφt_supp, hφt_grad⟩ := dilate_profile_props hφ hsupp hM x ht
  -- Apply `IsSolenoidalOn μ ⊤ V` to `ψ(y) = φt(y) * (π(y) - c)`.
  set ψ : E → ℝ := fun y => φt y * (π y - c)
  have hdiv0 : ∫ y, ⟪V y, ∇ ψ y⟫ ∂μ = 0 := by
    have hψ_cd : ContDiff ℝ 1 ψ := hφt_cd.mul (hπ.sub contDiff_const)
    simpa only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] using
      hVdiv'.integral_inner_gradient_eq_neg_integral_mul_of_contDiff
        hψ_cd hφt_cs.mul_right (subset_univ _)
  have hgrad_ψ : ∀ y, ∇ ψ y = φt y • ∇ π y + (π y - c) • ∇ φt y := fun y => by
    have h1 := gradient_fun_mul (g := fun y => π y - c) (hφt_cd.differentiable one_ne_zero y)
      ((hπ.differentiable one_ne_zero y).sub (differentiableAt_const c))
    have h2 : ∇ (fun y => π y - c) y = ∇ π y := by
      simpa only [sub_eq_add_neg] using gradient_add_const (-c) (f := π) (x := y)
    rw [h2] at h1; simpa only [ψ, φt, starRingEnd_apply, star_trivial, add_comm] using h1
  have hint1 : Integrable (fun y => ⟪V y, φt y • ∇ π y⟫) μ :=
    hVloc.integrable_inner_right_of_hasCompactSupport (𝕜 := ℝ)
      (hφt_cd.continuous.smul (hπ.continuous_gradient one_ne_zero)) hφt_cs.smul_right
  have hint2 : Integrable (fun y => ⟪V y, (π y - c) • ∇ φt y⟫) μ :=
    hVloc.integrable_inner_right_of_hasCompactSupport (𝕜 := ℝ)
      ((hπ.continuous.sub continuous_const).smul (hφt_cd.continuous_gradient one_ne_zero))
      hφt_cs.gradient.smul_left
  have heq_neg : ∫ y, (φt y) • ⟪V y, ∇ π y⟫ ∂μ = - ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ := by
    have hsplit : (fun y => ⟪V y, ∇ ψ y⟫) =
        fun y => ⟪V y, φt y • ∇ π y⟫ + ⟪V y, (π y - c) • ∇ φt y⟫ :=
      funext fun y => by rw [hgrad_ψ y, inner_add_right]
    rw [hsplit, integral_add hint1 hint2] at hdiv0
    simp only [inner_smul_right] at hdiv0; simp only [smul_eq_mul]; linarith
  -- Restrict to `ball x t` and apply the pointwise bound on `∇ φt`.
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]).symm
  rw [heq_neg, eNorm_neg, hset_eq]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) hM0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Real.norm_eq_abs]
  calc ‖π y - c‖ * |⟪V y, ∇ φt y⟫|
      ≤ ‖π y - c‖ * (‖V y‖ * (t ^ (-((finrank ℝ E : ℝ) + 1)) * M)) := by
        gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hφt_grad y)
    _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * M * (‖V y‖ * ‖π y - c‖) := by ring

/-- Helper: scale and unit-ball volume cancellation in the pointwise CLMS estimate. -/
private theorem divCurl_scale_cancel (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn_pos : (0 : ℝ) < finrank ℝ E) {M α β βstar : ℝ} (hM0 : 0 ≤ M) (hα0 : 0 ≤ α)
    (hβ0 : 0 ≤ β) (hβstar0 : 0 ≤ βstar)
    (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (x : E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
          μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹) =
      ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1))) := by
  have hμ0_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  -- Express `μ(ball x t)` as `ofReal (t^n * μ.real (ball 0 1))` via Haar scaling.
  have hball : μ (ball x t) = ENNReal.ofReal (t ^ finrank ℝ E * μ.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos μ x ht,
      ENNReal.ofReal_mul (pow_nonneg ht.le _), Measure.real_def,
      ENNReal.ofReal_toReal (measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := 1)).ne]
  -- Simplify the power `(t^n)^(1 + 1/n) = t^(n + 1)`.
  have hpow_t :
      (t ^ finrank ℝ E) ^ (1 + (finrank ℝ E : ℝ)⁻¹) = t ^ ((finrank ℝ E : ℝ) + 1) := by
    rw [← Real.rpow_natCast t (finrank ℝ E), ← Real.rpow_mul ht.le]
    congr 1; field_simp
  -- Combine into `μ(ball x t)^(α⁻¹ + β⁻¹)`.
  have hμ_scale :
      μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹ =
        ENNReal.ofReal (t ^ ((finrank ℝ E : ℝ) + 1) *
          μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹)) := by
    rw [← ENNReal.rpow_add_of_nonneg (x := μ (ball x t)) α⁻¹ β⁻¹
      (inv_nonneg.2 hα0) (inv_nonneg.2 hβ0), hexp, hball,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg ht.le _) hμ0_pos.le) (by positivity),
      Real.mul_rpow (pow_nonneg ht.le _) hμ0_pos.le, hpow_t]
  rw [hμ_scale, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) hM0),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hM0)
      (div_nonneg (by positivity) (by positivity)))]
  congr 1
  have ht_cancel : t ^ (-((finrank ℝ E : ℝ) + 1)) * t ^ ((finrank ℝ E : ℝ) + 1) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hμ_cancel :
      μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹) /
        μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹ = μ.real (ball (0 : E) 1) := by
    rw [Real.rpow_add hμ0_pos, Real.rpow_one, mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hμ0_pos _).ne']
  calc t ^ (-((finrank ℝ E : ℝ) + 1)) * M *
          (2 ^ (finrank ℝ E + 5) * βstar / μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          (t ^ ((finrank ℝ E : ℝ) + 1) *
            μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹))
      = (t ^ (-((finrank ℝ E : ℝ) + 1)) * t ^ ((finrank ℝ E : ℝ) + 1)) *
          (M * (2 ^ (finrank ℝ E + 5) * βstar *
            (μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹) /
              μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹))) := by ring
    _ = M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1)) := by
        rw [ht_cancel, hμ_cancel, one_mul]

/-- **Pointwise Coifman–Lions–Meyer–Semmes div–curl estimate.**
On a finite-dimensional real inner product space `E` with an additive Haar measure `μ`, let
`V : E → E` be globally solenoidal (`IsSolenoidalOn μ ⊤ V`), let `π : E → ℝ`
be `C¹`, and let `φ : E → ℝ` be `C¹` with `tsupport φ ⊆ ball 0 1` and `‖∇φ‖ ≤ M`. For any
exponents `1 < α` and `1 ≤ β < n` with `α⁻¹ + β⁻¹ = 1 + n⁻¹`, at every point `x : E`,

`M_φ(⟪V, ∇π⟫)(x) ≤ C · (M(‖V‖ₑ^α)(x))^(1/α) · (M(‖∇π‖ₑ^β)(x))^(1/β)`,

with `C = M · 2^(n + 5) · (n β / (n - β)) · μ(B(0, 1))`. -/
theorem smoothMaximalFunction_inner_gradient_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : E → E} (hVdiv : IsSolenoidalOn μ ⊤ V)
    {π : E → ℝ} (hπ : ContDiff ℝ 1 π) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    {α β : ℝ} (hα : 1 < α) (hβ1 : 1 ≤ β) (hβn : β < finrank ℝ E)
    (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (x : E) :
    smoothMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ≤
      ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) *
          ((finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β)) * μ.real (ball 0 1))) *
        maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹ *
        maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹ := by
  have hn_pos : (0 : ℝ) < finrank ℝ E := by linarith
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hVloc : LocallyIntegrable V μ :=
    locallyIntegrableOn_univ.1 (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hVdiv).locallyIntegrableOn
  set βstar : ℝ := (finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β) with hβstar_def
  have hβstar_pos : 0 < βstar := div_pos (mul_pos hn_pos hβ_pos) (sub_pos.2 hβn)
  have hβstar_inv : βstar⁻¹ = β⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by rw [hβstar_def]; field_simp
  have hconj : α.HolderConjugate βstar := Real.holderConjugate_iff.2 ⟨hα, by linarith⟩
  -- Bound each scale `t > 0` by Hölder, critical Sobolev–Poincaré, and maximal bounds.
  refine smoothMaximalFunction_le fun t ht => ?_
  set c : ℝ := ⨍ y in ball x t, π y ∂μ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hholder : ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ ≤
      (∫⁻ y in ball x t, ‖V y‖ₑ ^ α ∂μ) ^ α⁻¹ *
        (∫⁻ y in ball x t, ‖π y - c‖ₑ ^ βstar ∂μ) ^ βstar⁻¹ := by
    simpa only [Pi.mul_apply, Pi.sub_apply, one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x t)) hconj
        hVloc.aestronglyMeasurable.eNorm.restrict
        ((hπ.continuous.sub (continuous_const (y := c))).aestronglyMeasurable.eNorm.restrict)
  have hsp_π :=
    lintegral_sub_setAverage_rpow_le_gradient_of_contDiff μ hπ hβ1 hβstar_pos hβstar_inv x t
  have hV_max := lintegral_rpow_ball_le_measure_mul_maximalFunction (μ := μ) (f := V)
    (x := x) (r := t) hα_pos.le measure_ball_lt_top.ne
  have hG_max := lintegral_rpow_ball_le_measure_mul_maximalFunction (μ := μ) (f := ∇ π)
    (x := x) (r := t) hβ_pos.le measure_ball_lt_top.ne
  calc ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • ⟪V y, ∇ π y⟫ ∂μ‖ₑ
      ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ :=
        enorm_integral_dilate_inner_gradient_le μ hVdiv hπ hφ hsupp hM x ht c
    _ ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ((∫⁻ y in ball x t, ‖V y‖ₑ ^ α ∂μ) ^ α⁻¹ *
            (∫⁻ y in ball x t, ‖π y - c‖ₑ ^ βstar ∂μ) ^ βstar⁻¹) := by gcongr
    _ ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ((μ (ball x t) ^ α⁻¹ * maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹) *
            (ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
              μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
              (μ (ball x t) ^ β⁻¹ * maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹))) := by
        gcongr
        exact hsp_π.trans (mul_le_mul_right hG_max _)
    _ = ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
            μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          (μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹) *
          maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹ := by ring
    _ = ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1))) *
          maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹ := by
        rw [divCurl_scale_cancel μ hn_pos hM0 hα_pos.le hβ_pos.le hβstar_pos.le hexp x ht]

/-- Helper: choose intermediate exponents `α, β` in the CLMS exponent window for `n ≥ 2` and
Hölder conjugate `(p, p')`. -/
private theorem exists_clms_exponents {n : ℕ} (hn : 2 ≤ n) {p p' : ℝ}
    (hp : p.HolderConjugate p') :
    ∃ α β : ℝ, 1 < α ∧ α < p ∧ 1 < β ∧ β < p' ∧ β < (n : ℝ) ∧
      α⁻¹ + β⁻¹ = 1 + (n : ℝ)⁻¹ := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp1 : 1 < p := hp.lt
  have hp'1 : 1 < p' := hp.symm.lt
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by linarith
  have hpinv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hninv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set u : ℝ := (max p⁻¹ (n : ℝ)⁻¹ + min 1 (p⁻¹ + (n : ℝ)⁻¹)) / 2
  set v : ℝ := 1 + (n : ℝ)⁻¹ - u
  have hlt : max p⁻¹ (n : ℝ)⁻¹ < min 1 (p⁻¹ + (n : ℝ)⁻¹) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hpinv_lt, lt_add_of_pos_right _ (inv_pos.2 hn_pos)⟩,
      ⟨hninv_lt, lt_add_of_pos_left _ (inv_pos.2 hp_pos)⟩⟩
  have hu_gt_max : max p⁻¹ (n : ℝ)⁻¹ < u := by simp only [u]; linarith
  have hu_lt_min : u < min 1 (p⁻¹ + (n : ℝ)⁻¹) := by simp only [u]; linarith
  have hu_gt_pinv : p⁻¹ < u := (le_max_left _ _).trans_lt hu_gt_max
  have hu_lt_one : u < 1 := hu_lt_min.trans_le (min_le_left _ _)
  have hu_lt_sum : u < p⁻¹ + (n : ℝ)⁻¹ := hu_lt_min.trans_le (min_le_right _ _)
  have hu_pos : 0 < u := (inv_pos.2 hp_pos).trans hu_gt_pinv
  have hv_gt_ninv : (n : ℝ)⁻¹ < v := by linarith
  have hv_gt_p'inv : p'⁻¹ < v := by linarith [hp.inv_add_inv_eq_one]
  have hv_lt_one : v < 1 := by linarith [(le_max_right p⁻¹ (n : ℝ)⁻¹).trans_lt hu_gt_max]
  have hv_pos : 0 < v := (inv_pos.2 hn_pos).trans hv_gt_ninv
  refine ⟨u⁻¹, v⁻¹, (one_lt_inv₀ hu_pos).2 hu_lt_one, ?_,
    (one_lt_inv₀ hv_pos).2 hv_lt_one, ?_, ?_, ?_⟩
  · exact (inv_lt_comm₀ hu_pos hp_pos).2 hu_gt_pinv
  · exact (inv_lt_comm₀ hv_pos hp'_pos).2 hv_gt_p'inv
  · exact (inv_lt_comm₀ hv_pos hn_pos).2 hv_gt_ninv
  · simp only [inv_inv, v]; ring

/-- **The Coifman–Lions–Meyer–Semmes div–curl lemma in `H¹` (maximal-function form).**
On a finite-dimensional real inner product space `E` of dimension `n ≥ 2` with an additive Haar
measure `μ`, let `1 < p < ∞` with Hölder conjugate `p'`, and let `φ : E → ℝ` be `C¹` with
`tsupport φ ⊆ ball 0 1` and `‖∇φ‖ ≤ M`. Then there exists a finite constant
`C = C(n, p, M, μ)` such that for every globally solenoidal vector field `V : E → E`
(`IsSolenoidalOn μ ⊤ V`) and every `C¹` scalar function `π : E → ℝ`,

`∫⁻ x, M_φ(⟪V, ∇π⟫)(x) ∂μ ≤ C · ‖V‖_{Lᵖ(μ)} · ‖∇π‖_{L^{p'}(μ)}`. -/
theorem exists_lintegral_smoothMaximalFunction_inner_gradient_le (μ : Measure E)
    [μ.IsAddHaarMeasure] (hn : 2 ≤ finrank ℝ E) {p p' : ℝ} (hp : p.HolderConjugate p')
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {V : E → E}, IsSolenoidalOn μ ⊤ V →
      ∀ {π : E → ℝ}, ContDiff ℝ 1 π →
        ∫⁻ x, smoothMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ∂μ ≤
          C * eLpNorm V (ENNReal.ofReal p) μ * eLpNorm (∇ π) (ENNReal.ofReal p') μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp.lt
  have hp'_pos : 0 < p' := zero_lt_one.trans hp.symm.lt
  obtain ⟨α, β, hα1, hαp, hβ1, hβp', hβn, hexp⟩ := exists_clms_exponents hn hp
  set C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) *
      ((finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β)) * μ.real (ball (0 : E) 1)))
  set C : ℝ≥0∞ := C₀ * maximalFunctionConst (finrank ℝ E) (p / α) ^ p⁻¹ *
    maximalFunctionConst (finrank ℝ E) (p' / β) ^ p'⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp_pos.le) (maximalFunctionConst_ne_top _ _)))
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp'_pos.le) (maximalFunctionConst_ne_top _ _)),
    fun {V} hVdiv {π} hπ => ?_⟩
  -- Integrate the pointwise CLMS estimate and apply Hölder + strong-type maximal bounds.
  have hVloc : LocallyIntegrable V μ :=
    locallyIntegrableOn_univ.1 (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hVdiv).locallyIntegrableOn
  have hpt : ∀ x, smoothMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ≤
      C₀ * (maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹ *
        maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹) := fun x => by
    simpa only [C₀, mul_assoc] using smoothMaximalFunction_inner_gradient_le μ hVdiv
      hπ hφ hsupp hM hα1 hβ1.le hβn hexp x
  calc ∫⁻ x, smoothMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ∂μ
      ≤ C₀ * ∫⁻ x, maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono hpt
    _ ≤ C₀ * ((∫⁻ x, (maximalFunction μ (fun y => ‖V y‖ₑ ^ α) x ^ α⁻¹) ^ p ∂μ) ^ p⁻¹ *
          (∫⁻ x, (maximalFunction μ (fun y => ‖∇ π y‖ₑ ^ β) x ^ β⁻¹) ^ p' ∂μ) ^ p'⁻¹) := by
        gcongr
        simpa only [Pi.mul_apply, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
          ((measurable_maximalFunction μ _).pow_const α⁻¹).aemeasurable
          ((measurable_maximalFunction μ _).pow_const β⁻¹).aemeasurable
    _ ≤ C₀ * ((maximalFunctionConst (finrank ℝ E) (p / α) ^ p⁻¹ * eLpNorm V (ENNReal.ofReal p) μ) *
          (maximalFunctionConst (finrank ℝ E) (p' / β) ^ p'⁻¹ *
            eLpNorm (∇ π) (ENNReal.ofReal p') μ)) := by
        gcongr
        · exact lintegral_maximalFunction_rpow_rpow_inv_le μ hVloc.aestronglyMeasurable.eNorm
            (zero_lt_one.trans hα1) hαp
        · exact lintegral_maximalFunction_rpow_rpow_inv_le μ
            (hπ.continuous_gradient one_ne_zero).aestronglyMeasurable.eNorm
            (zero_lt_one.trans hβ1) hβp'
    _ = C * eLpNorm V (ENNReal.ofReal p) μ * eLpNorm (∇ π) (ENNReal.ofReal p') μ := by
        simp only [C]; ring

end DivCurl

end TauCeti
