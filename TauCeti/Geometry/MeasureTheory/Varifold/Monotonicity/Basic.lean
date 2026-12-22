/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Analysis.Calculus.Deriv.RescaledProfile
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# The weighted monotonicity identity for Euclidean varifolds

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open, `V` a `k`-varifold on `W`
and `x ∈ E`. The monotonicity formula compares the mass ratios `ρ⁻ᵏ ‖V‖(B_ρ(x))` at different
radii by testing the first variation of `V` with radial vector fields. This file proves its
differential form for a smooth cut-off of the ball and a weight.

Let `φ : ℝ → ℝ` be a `C¹` profile, constant near `0` and vanishing on `[1, ∞)`, `h : E → ℝ` a
weight that is `C¹` on `W` and `ρ > 0` with the closed ball of radius `ρ` about `x` in `W`. Write
`r = ‖y - x‖`. The **radial cut-off field** `X_ρ(y) = φ(r / ρ) h(y) (y - x)` is a `C¹` test vector
field on `W` (`Euclidean.radialCutoffField`). Along a plane `P ∈ G(E, k)` its tangential divergence
is

`div_P X_ρ (y) = k φ(r / ρ) h(y) + (r / ρ) φ'(r / ρ) h(y) (1 - |P^⊥(y - x)|² / r²)
  + φ(r / ρ) ⟪P(y - x), ∇h(y)⟫`

(`Euclidean.tangentialDivergence_comp_norm_sub_div_mul_smul_sub`), where `P^⊥ = 1 - P` is the
projection onto the orthogonal complement of the plane; integrating against `V` computes
`δV(X_ρ)` (`Euclidean.firstVariation_radialCutoffField`). Since `(r / ρ) φ'(r / ρ)` is `-ρ`
times the derivative of `φ(r / ρ)` in `ρ`, differentiating under the integral sign
(`Euclidean.hasDerivAt_integral_comp_norm_sub_div_mul`) turns this into the **weighted
monotonicity identity** (`Euclidean.hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul`): for
`I(ρ) = ∫ φ(r / ρ) h d‖V‖` and `J(ρ) = ∫ φ(r / ρ) h |P^⊥(y - x)|² r⁻² dV(y, P)`,

`d/dρ (ρ⁻ᵏ I(ρ)) = ρ⁻ᵏ J'(ρ) + ρ⁻ᵏ⁻¹ (∫ φ(r / ρ) ⟪P(y - x), ∇h(y)⟫ dV(y, P) - δV(X_ρ))`.

For `h = 1` and profiles `φ` increasing to the indicator of `(-∞, 1)`, `I(ρ)` tends to
`‖V‖(B_ρ(x))`; this is how the identity leads to the monotonicity identity for the mass ratios,
a passage to the limit not carried out in this file.

## Main definitions

* `Euclidean.radialCutoffField`: the test vector field `y ↦ φ(‖y - x‖ / ρ) h(y) (y - x)`.

## Main results

* `Euclidean.tangentialDivergence_comp_norm_sub_div_mul_smul_sub`: the tangential divergence of
  the radial cut-off field.
* `Euclidean.firstVariation_radialCutoffField`: the first variation of the radial cut-off field.
* `Euclidean.hasDerivAt_integral_comp_norm_sub_div_mul`: the derivative in the radius of
  `ρ ↦ ∫ φ(‖y - x‖ / ρ) c(y, P) dV(y, P)` for a measurable `c` bounded on a closed ball of
  radius `R > ρ` about `x` contained in `W`.
* `Euclidean.hasDerivAt_integral_comp_norm_sub_div_mul_normal`: the same derivative for the
  integrand `c(y, P) |P^⊥(y - x)|² / ‖y - x‖²` with the normal part of `y - x`.
* `Euclidean.hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul`: the weighted monotonicity
  identity.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, §17, §18 and §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Distributions Topology InnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {φ : ℝ → ℝ} {h : E → ℝ} {x y : E} {ρ : ℝ}

/-! ### The tangential divergence of a radial cut-off field -/

/-- **The tangential divergence of a radial cut-off field.** For a profile `φ` constant near `0` and
a weight `h`, differentiable at the relevant points, the field
`X(z) = φ(‖z - x‖ / ρ) h(z) (z - x)` has, along a plane `P ∈ G(E, k)` and with `r = ‖y - x‖`,

`div_P X (y) = k φ(r / ρ) h(y) + (r / ρ) φ'(r / ρ) h(y) (1 - ‖P^⊥(y - x)‖² / r²)
  + φ(r / ρ) Dh(y) (P (y - x))`,

where `P^⊥(y - x) = (y - x) - P (y - x)`. At `y = x` the middle term is `0`. -/
theorem tangentialDivergence_comp_norm_sub_div_mul_smul_sub {P : E →L[ℝ] E}
    (hP : P ∈ grassmannian ℝ E k) (hφ : DifferentiableAt ℝ φ (‖y - x‖ / ρ))
    (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hh : DifferentiableAt ℝ h y) :
    tangentialDivergence (fun z ↦ (φ (‖z - x‖ / ρ) * h z) • (z - x)) y P =
      k * (φ (‖y - x‖ / ρ) * h y) +
        ‖y - x‖ / ρ * deriv φ (‖y - x‖ / ρ) * h y *
          (1 - ‖y - x - P (y - x)‖ ^ 2 / ‖y - x‖ ^ 2) +
        φ (‖y - x‖ / ρ) * fderiv ℝ h y (P (y - x)) := by
  have hg : HasFDerivAt (fun z ↦ φ (‖z - x‖ / ρ) * h z) _ y :=
    (hφ.hasFDerivAt_comp_norm_sub_div hφ0).mul hh.hasFDerivAt
  rw [tangentialDivergence_smul (X := fun z ↦ z - x) hg.differentiableAt
      ((differentiableAt_id).sub_const x),
    tangentialDivergence_sub_const hP, hg.fderiv]
  rcases eq_or_ne y x with rfl | hyx
  · simp only [sub_self, norm_zero, zero_div, map_zero, mul_zero]
    ring
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyx)
  have hPs := ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
    (grassmannian.isStarProjection hP)
  have hsq := hPs.norm_sq_eq_add_norm_sq (y - x)
  have hin := hPs.inner_self_apply_eq_norm_sq (y - x)
  simp only [LinearMap.sub_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe,
    RCLike.ofReal_real_eq_id, id_eq] at hsq hin
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hin,
    eq_sub_of_add_eq' hsq.symm]
  field_simp
  ring

/-! ### The radial cut-off test field -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The radial profile `z ↦ φ (‖z - x‖ / ρ)` vanishes off the closed ball of radius `ρ`. -/
private theorem comp_norm_sub_div_eq_zero (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hρ : 0 < ρ)
    {z : E} (hz : ρ ≤ ‖z - x‖) : φ (‖z - x‖ / ρ) = 0 :=
  hφ1 _ ((one_le_div hρ).2 hz)

omit [FiniteDimensional ℝ E] in
/-- The radial cut-off field `z ↦ φ(‖z - x‖ / ρ) h(z) (z - x)` is `C¹` when `h` is `C¹` on an open
set containing the closed ball of radius `ρ` about `x`. -/
private theorem contDiff_comp_norm_sub_div_mul_smul_sub {W : Opens E} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hh : ContDiffOn ℝ 1 h W)
    (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) :
    ContDiff ℝ 1 fun z ↦ (φ (‖z - x‖ / ρ) * h z) • (z - x) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : ‖z - x‖ ≤ ρ
  · exact (((hφ.comp_norm_sub_div hφ0 x ρ).contDiffAt).mul (hh.contDiffAt
      (W.isOpen.mem_nhds (hρW (mem_closedBall_iff_norm.2 hz))))).smul
      (contDiffAt_id.sub contDiffAt_const)
  · -- Outside the closed ball the field vanishes on a neighbourhood.
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_sub_right x).norm).mem_nhds
      (not_le.1 hz)] with w hw
    simp [comp_norm_sub_div_eq_zero hφ1 hρ (le_of_lt hw)]

/-- The **radial cut-off field** `X_ρ(y) = φ(‖y - x‖ / ρ) h(y) (y - x)` about `x`, for a `C¹`
profile `φ` that is constant near `0` and vanishes on `[1, ∞)` and a weight `h` that is `C¹` on
`W`, as a `C¹` test vector field on `W` when the closed ball of radius `ρ` about `x` lies in `W`.
These are the fields whose first variation gives the monotonicity formula. -/
def radialCutoffField {W : Opens E} (φ : ℝ → ℝ) (h : E → ℝ) (x : E) (ρ : ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hh : ContDiffOn ℝ 1 h W) (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) : 𝓓^{1}(W, E) where
  toFun z := (φ (‖z - x‖ / ρ) * h z) • (z - x)
  contDiff' := contDiff_comp_norm_sub_div_mul_smul_sub hφ hφ0 hφ1 hh hρ hρW
  hasCompactSupport' := HasCompactSupport.intro (isCompact_closedBall x ρ) fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    simp [comp_norm_sub_div_eq_zero hφ1 hρ hz.le]
  tsupport_subset' := by
    refine (closure_minimal (fun z hz ↦ ?_) isClosed_closedBall).trans hρW
    by_contra hzb
    rw [mem_closedBall, dist_eq_norm, not_le] at hzb
    exact hz (by simp [comp_norm_sub_div_eq_zero hφ1 hρ hzb.le])

/-- The radial cut-off field is `y ↦ φ(‖y - x‖ / ρ) h(y) (y - x)`. -/
@[simp]
theorem coe_radialCutoffField {W : Opens E} {hφ : ContDiff ℝ 1 φ}
    {hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0} {hφ1 : ∀ t, 1 ≤ t → φ t = 0} {hh : ContDiffOn ℝ 1 h W}
    {hρ : 0 < ρ} {hρW : closedBall x ρ ⊆ W} :
    ⇑(radialCutoffField φ h x ρ hφ hφ0 hφ1 hh hρ hρW) =
      fun y ↦ (φ (‖y - x‖ / ρ) * h y) • (y - x) :=
  (rfl)

/-! ### The first variation of the radial cut-off field -/

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-- **The first variation of a radial cut-off field**: `δV(X_ρ)` is the integral against `V` of the
tangential divergence computed in
`Euclidean.tangentialDivergence_comp_norm_sub_div_mul_smul_sub`. -/
theorem firstVariation_radialCutoffField [IsFiniteMeasureOnCompacts V] (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hh : ContDiffOn ℝ 1 h W)
    (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) :
    firstVariation V (radialCutoffField φ h x ρ hφ hφ0 hφ1 hh hρ hρW) =
      ∫ p, (k * (φ (‖(p.1 : E) - x‖ / ρ) * h p.1) +
        ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * h p.1 *
          (1 - ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) +
        φ (‖(p.1 : E) - x‖ / ρ) * fderiv ℝ h p.1 ((p.2 : E →L[ℝ] E) (p.1 - x))) ∂V := by
  rw [firstVariation_apply, coe_radialCutoffField]
  congr 1
  ext p
  exact tangentialDivergence_comp_norm_sub_div_mul_smul_sub p.2.property
    (hφ.differentiable one_ne_zero _) hφ0
    ((hh.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds p.1.property))

/-! ### Differentiation in the radius -/

/-- A measurable function on `W × G(E, k)` that is bounded over the closed ball of radius `R`
about `x` and vanishes outside it is integrable, when that ball lies in `W`. -/
private theorem integrable_of_abs_le_of_eq_zero [IsFiniteMeasureOnCompacts V]
    {f : W × grassmannian ℝ E k → ℝ} (hf : AEStronglyMeasurable f V) {R B : ℝ}
    (hRW : closedBall x R ⊆ W) (hB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |f p| ≤ B)
    (h0 : ∀ p : W × grassmannian ℝ E k, R < ‖(p.1 : E) - x‖ → f p = 0) : Integrable f V := by
  set K : Set (W × grassmannian ℝ E k) := Prod.fst ⁻¹' (Subtype.val ⁻¹' closedBall x R)
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x R)
      (by simpa using hRW))
  exact integrable_of_forall_notMem_eq_zero_of_norm_le hK.isClosed.measurableSet hf.restrict
    (integrableOn_const (C := B) hK.measure_lt_top.ne)
    (fun p hp ↦ h0 p (not_le.1 (by simpa [K, dist_eq_norm] using hp)))
    (fun p hp ↦ by rw [Real.norm_eq_abs]; exact hB p (by simpa [K, dist_eq_norm] using hp))

/-- A radial cut-off `φ(‖y - x‖ / ρ) c(y, P)` of a function `c` bounded over a closed ball of
radius at least `ρ` in `W` is integrable. -/
private theorem integrable_comp_norm_sub_div_mul [IsFiniteMeasureOnCompacts V]
    (hφ : Continuous φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {R B : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : AEStronglyMeasurable c V)
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B) :
    Integrable (fun p ↦ φ (‖(p.1 : E) - x‖ / ρ) * c p) V := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  refine integrable_of_abs_le_of_eq_zero ((hφ.comp (((continuous_subtypeVal.comp
    continuous_fst).sub continuous_const).norm.div_const ρ)).aestronglyMeasurable.mul hc) hRW
    (B := M₀ * B) (fun p hp ↦ ?_)
    fun p hp ↦ by rw [comp_norm_sub_div_eq_zero hφ1 hρ (hρR.trans hp.le), zero_mul]
  by_cases hpρ : ‖(p.1 : E) - x‖ < ρ
  · rw [abs_mul]
    exact mul_le_mul (hM₀ _ ⟨by positivity, (div_le_one hρ).2 hpρ.le⟩) (hcB p hp)
      (abs_nonneg _) hM₀0
  · rw [comp_norm_sub_div_eq_zero hφ1 hρ (not_lt.1 hpρ), zero_mul, abs_zero]
    exact mul_nonneg hM₀0 ((abs_nonneg _).trans (hcB p hp))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative in the radius `s ∈ (ρ / 2, R)` of a radial cut-off is dominated by a constant
over the closed ball of radius `R` and vanishes outside it. -/
private theorem norm_deriv_comp_norm_sub_div_mul_le (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {M R B s : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ M)
    (hρ : 0 < ρ) (hs : ρ / 2 < s) (hsR : s < R) {c : W × grassmannian ℝ E k → ℝ}
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B)
    (p : W × grassmannian ℝ E k) :
    ‖-s⁻¹ * (‖(p.1 : E) - x‖ / s * deriv φ (‖(p.1 : E) - x‖ / s) * c p)‖ ≤
      {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ ≤ R}.indicator (fun _ ↦ 2 / ρ * M * B) p := by
  have hs0 : 0 < s := (half_pos hρ).trans hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hps : ‖(p.1 : E) - x‖ < s
  · have hpR : ‖(p.1 : E) - x‖ ≤ R := (hps.trans hsR).le
    have hq : ‖(p.1 : E) - x‖ / s ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hs0).2 hps.le⟩
    have h1 : s⁻¹ ≤ 2 / ρ := by
      rw [inv_le_comm₀ hs0 (by positivity), inv_div]
      linarith
    have h2 := hM _ hq
    have h3 := hcB p hpR
    rw [indicator_of_mem (by exact hpR)]
    calc ‖-s⁻¹ * (‖(p.1 : E) - x‖ / s * deriv φ (‖(p.1 : E) - x‖ / s) * c p)‖
        = s⁻¹ * (‖(p.1 : E) - x‖ / s * ‖deriv φ (‖(p.1 : E) - x‖ / s)‖ * ‖c p‖) := by
          simp only [norm_mul, norm_neg, norm_inv, norm_div, norm_norm, Real.norm_of_nonneg hs0.le]
      _ ≤ 2 / ρ * (1 * M * B) := by
          rw [Real.norm_eq_abs (c p)]
          gcongr
          exact hq.2
      _ = 2 / ρ * M * B := by ring
  · rw [TauCeti.deriv_eq_zero_of_forall_le_eq hφ1 ((one_le_div hs0).2 (not_lt.1 hps)), mul_zero,
      zero_mul, mul_zero, norm_zero]
    by_cases hpR : ‖(p.1 : E) - x‖ ≤ R
    · rw [indicator_of_mem (by exact hpR)]
      have : 0 ≤ B := (abs_nonneg _).trans (hcB p hpR)
      positivity
    · rw [indicator_of_notMem (by exact hpR)]

/-- The radial cut-off integrand and its derivative in the radius are integrable, and
`s ↦ ∫ φ(‖y - x‖ / s) c(y, P) dV(y, P)` is differentiable at `ρ`. -/
private theorem integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul
    [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {R B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : AEStronglyMeasurable c V)
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B) :
    Integrable (fun p ↦ φ (‖(p.1 : E) - x‖ / ρ) * c p) V ∧
    Integrable (fun p ↦ ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * c p) V ∧
    HasDerivAt (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) * c p ∂V)
      (-ρ⁻¹ * ∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * c p ∂V) ρ := by
  have hφd := hφ.differentiable one_ne_zero
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ'c.continuousOn
  have hr : Continuous fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ :=
    ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm
  -- The radii `s` within `ε` of `ρ` lie in `(ρ / 2, R)`.
  have hε : 0 < min (ρ / 2) (R - ρ) := lt_min (half_pos hρ) (sub_pos.2 hρR)
  have hs {s : ℝ} (hs : s ∈ ball ρ (min (ρ / 2) (R - ρ))) : ρ / 2 < s ∧ s < R := by
    have := abs_lt.1 (mem_ball_iff_norm.1 hs)
    have := min_le_left (ρ / 2) (R - ρ)
    have := min_le_right (ρ / 2) (R - ρ)
    constructor <;> linarith
  have hS : MeasurableSet {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ ≤ R} :=
    measurableSet_le hr.measurable measurable_const
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V) (x₀ := ρ)
    (F := fun s p ↦ φ (‖(p.1 : E) - x‖ / s) * c p)
    (F' := fun s p ↦ -s⁻¹ * (‖(p.1 : E) - x‖ / s * deriv φ (‖(p.1 : E) - x‖ / s) * c p))
    (ball_mem_nhds ρ hε)
    (Eventually.of_forall fun s ↦
      (hφ.continuous.comp (hr.div_const s)).aestronglyMeasurable.mul hc)
    (integrable_comp_norm_sub_div_mul hφ.continuous hφ1 hρ hρR.le hRW hc hcB)
    (continuous_const.aestronglyMeasurable.mul
      (((hr.div_const ρ).mul (hφ'c.comp (hr.div_const ρ))).aestronglyMeasurable.mul hc))
    (Eventually.of_forall fun p s hs' ↦ norm_deriv_comp_norm_sub_div_mul_le hφ1 hM hρ
      (hs hs').1 (hs hs').2 hcB p)
    (integrable_of_abs_le_of_eq_zero (aestronglyMeasurable_const.indicator hS) hRW
      (B := |2 / ρ * M * B|) (fun p hp ↦ by rw [indicator_of_mem (by exact hp)])
      fun p hp ↦ by rw [indicator_of_notMem (by exact not_le.2 hp)])
    (Eventually.of_forall fun p s hs' ↦ by
      convert ((hφd _).hasDerivAt_comp_const_div
        ((half_pos hρ).trans (hs hs').1).ne').mul_const (c p) using 1
      rw [smul_eq_mul]
      ring)
  refine ⟨integrable_comp_norm_sub_div_mul hφ.continuous hφ1 hρ hρR.le hRW hc hcB,
    (key.1.const_mul (-ρ)).congr (ae_of_all _ fun p ↦ ?_), ?_⟩
  · field_simp
  · simpa only [neg_mul, integral_neg, integral_const_mul] using key.2

/-- **Differentiating a radial cut-off integral in the radius.** Let `φ` be a `C¹` profile vanishing
on `[1, ∞)` and `c` a measurable function on `W × G(E, k)` bounded by `B` over the closed ball of
radius `R > ρ` about `x`, a ball lying in `W`. Then `s ↦ ∫ φ(‖y - x‖ / s) c(y, P) dV(y, P)` is
differentiable at `ρ > 0`, with derivative `-ρ⁻¹ ∫ (‖y - x‖ / ρ) φ'(‖y - x‖ / ρ) c(y, P) dV`. -/
theorem hasDerivAt_integral_comp_norm_sub_div_mul [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {R B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : AEStronglyMeasurable c V)
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B) :
    HasDerivAt (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) * c p ∂V)
      (-ρ⁻¹ * ∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * c p ∂V) ρ :=
  (integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul hφ hφ1 hρ hρR hRW hc hcB).2.2

/-! ### The weighted monotonicity identity -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `P ∈ G(E, k)`, `0 ≤ ‖v - P v‖² / ‖v‖² ≤ 1`. -/
private theorem abs_norm_sub_apply_sq_div_le_one {P : E →L[ℝ] E} (hP : P ∈ grassmannian ℝ E k)
    (v : E) : |‖v - P v‖ ^ 2 / ‖v‖ ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h : ‖v - P v‖ ≤ ‖v‖ := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
    (grassmannian.isStarProjection hP)).norm_sub_apply_le v
  gcongr

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `P ∈ G(E, k)` and a linear form `L`, `|L (P v)| ≤ ‖L‖ ‖v‖`. -/
private theorem abs_apply_apply_le (L : E →L[ℝ] ℝ) {P : E →L[ℝ] E} (hP : P ∈ grassmannian ℝ E k)
    (v : E) : |L (P v)| ≤ ‖L‖ * ‖v‖ := by
  have h : ‖P v‖ ≤ ‖v‖ := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
    (grassmannian.isStarProjection hP)).norm_apply_le v
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- The radial cut-off integrals of `c(y, P) |P^⊥(y - x)|² / ‖y - x‖²`, for a measurable `c`
bounded by `B` over a closed ball of radius `R > ρ` about `x` lying in `W`. -/
private theorem integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul_normal
    [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {R B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : AEStronglyMeasurable c V)
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B) :
    Integrable (fun p ↦ φ (‖(p.1 : E) - x‖ / ρ) * (c p *
      (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2))) V ∧
    Integrable (fun p ↦ ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * (c p *
      (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2))) V ∧
    HasDerivAt (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) * (c p *
        (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V)
      (-ρ⁻¹ * ∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * (c p *
        (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V) ρ := by
  have hy : Continuous fun p : W × grassmannian ℝ E k ↦ (p.1 : E) :=
    continuous_subtypeVal.comp continuous_fst
  have hPv : Continuous fun p : W × grassmannian ℝ E k ↦ (p.2 : E →L[ℝ] E) (p.1 - x) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply (hy.sub continuous_const)
  refine integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul hφ hφ1 hρ hρR hRW (B := B)
    (hc.mul (((hy.sub continuous_const).sub hPv).norm.measurable.pow_const 2 |>.div
      ((hy.sub continuous_const).norm.measurable.pow_const 2)).aestronglyMeasurable)
    fun p hp ↦ ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_norm_sub_apply_sq_div_le_one p.2.property _)).trans (hcB p hp)

/-- **Differentiating the normal-part integral in the radius.** For a measurable `c` bounded by
`B` over a closed ball of radius `R > ρ` about `x` lying in `W`, the function
`s ↦ ∫ φ(‖y - x‖ / s) c(y, P) |P^⊥(y - x)|² / ‖y - x‖² dV(y, P)` is differentiable at `ρ > 0`,
with derivative `-ρ⁻¹ ∫ (‖y - x‖ / ρ) φ'(‖y - x‖ / ρ) c(y, P) |P^⊥(y - x)|² / ‖y - x‖² dV`. -/
theorem hasDerivAt_integral_comp_norm_sub_div_mul_normal [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {R B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : AEStronglyMeasurable c V)
    (hcB : ∀ p : W × grassmannian ℝ E k, ‖(p.1 : E) - x‖ ≤ R → |c p| ≤ B) :
    HasDerivAt (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) * (c p *
        (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V)
      (-ρ⁻¹ * ∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * (c p *
        (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V) ρ :=
  (integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul_normal hφ hφ1 hρ hρR hRW hc hcB).2.2

/-- A radial cut-off integral against the weight `‖V‖` is the corresponding integral against `V`. -/
private theorem integral_weight_comp_norm_sub_div_mul (hφ : Continuous φ) (hh : ContinuousOn h W)
    (s : ℝ) : ∫ y, φ (‖y - x‖ / s) * h y ∂weight V = ∫ p, φ (‖(p.1 : E) - x‖ / s) * h p.1 ∂V := by
  refine integral_weight ?_
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 weight_compl_opens)]
  exact ((hφ.comp ((continuous_sub_right x).norm.div_const s)).continuousOn.mul
    hh).aestronglyMeasurable W.isOpen.measurableSet

/-- The first variation of the radial cut-off field, split into the integrals of the weighted
monotonicity identity. -/
private theorem firstVariation_radialCutoffField_eq_add [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hh : ContDiffOn ℝ 1 h W) (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W)
    (hI₁ : Integrable (fun p ↦ φ (‖(p.1 : E) - x‖ / ρ) * h p.1) V)
    (hI₂ : Integrable (fun p ↦ ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * h p.1) V)
    (hJ₂ : Integrable (fun p ↦ ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * (h p.1 *
      (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2))) V)
    (hD₁ : Integrable (fun p ↦
      φ (‖(p.1 : E) - x‖ / ρ) * fderiv ℝ h p.1 ((p.2 : E →L[ℝ] E) (p.1 - x))) V) :
    firstVariation V (radialCutoffField φ h x ρ hφ hφ0 hφ1 hh hρ hρW) =
      (k : ℝ) * (∫ p, φ (‖(p.1 : E) - x‖ / ρ) * h p.1 ∂V) +
        ((∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * h p.1 ∂V) -
          ∫ p, ‖(p.1 : E) - x‖ / ρ * deriv φ (‖(p.1 : E) - x‖ / ρ) * (h p.1 *
            (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V) +
        ∫ p, φ (‖(p.1 : E) - x‖ / ρ) * fderiv ℝ h p.1 ((p.2 : E →L[ℝ] E) (p.1 - x)) ∂V := by
  rw [firstVariation_radialCutoffField, ← integral_const_mul, ← integral_sub hI₂ hJ₂,
    ← integral_add (hI₁.const_mul _) (hI₂.sub' hJ₂),
    ← integral_add ((hI₁.const_mul _).fun_add (hI₂.sub' hJ₂)) hD₁]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)

/-- **The weighted monotonicity identity.** Let `V` be a varifold on `W`, `x ∈ E` and `ρ > 0` with
the closed ball of radius `ρ` about `x` in `W`. Let `φ` be a `C¹` profile, constant near `0` and
vanishing on `[1, ∞)`, and `h` a weight that is `C¹` on `W`; put `r = ‖y - x‖`,
`I(s) = ∫ φ(r / s) h d‖V‖` and `J(s) = ∫ φ(r / s) h |P^⊥(y - x)|² r⁻² dV(y, P)`, where
`P^⊥ = 1 - P` is the projection onto the orthogonal complement of the plane. With `X_ρ` the radial
cut-off field `y ↦ φ(r / ρ) h(y) (y - x)`,

`d/dρ (ρ⁻ᵏ I(ρ)) = ρ⁻ᵏ J'(ρ) + ρ⁻ᵏ⁻¹ (∫ φ(r / ρ) ⟪P(y - x), ∇h(y)⟫ dV - δV(X_ρ))`

(Simon, *Lectures on Geometric Measure Theory*, 18.1 and 40.4). The function `J` is differentiable
at `ρ` by `Euclidean.hasDerivAt_integral_comp_norm_sub_div_mul`. -/
theorem hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hh : ContDiffOn ℝ 1 h W) (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) :
    HasDerivAt (fun s ↦ s ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / s) * h y ∂weight V)
      (ρ ^ (-(k : ℤ)) * deriv (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) * (h p.1 *
          (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)) ∂V) ρ +
        ρ ^ (-(k : ℤ) - 1) *
          ((∫ p, φ (‖(p.1 : E) - x‖ / ρ) * fderiv ℝ h p.1 ((p.2 : E →L[ℝ] E) (p.1 - x)) ∂V) -
            firstVariation V (radialCutoffField φ h x ρ hφ hφ0 hφ1 hh hρ hρW))) ρ := by
  -- A slightly larger closed ball still lies in `W`; bound `h` and `Dh` over it.
  obtain ⟨R, hρR, hRW⟩ := W.isOpen.exists_gt_closedBall_subset hρW
  have hDh := hh.continuousOn_fderiv_of_isOpen W.isOpen le_rfl
  obtain ⟨Bh, hBh⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (hh.continuousOn.mono hRW)
  obtain ⟨BD, hBD⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (hDh.mono hRW)
  have hy : Continuous fun p : W × grassmannian ℝ E k ↦ (p.1 : E) :=
    continuous_subtypeVal.comp continuous_fst
  have hyW (p : W × grassmannian ℝ E k) : (p.1 : E) ∈ W := p.1.property
  have hPv : Continuous fun p : W × grassmannian ℝ E k ↦ (p.2 : E →L[ℝ] E) (p.1 - x) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply (hy.sub continuous_const)
  -- Radial cut-off integrals of the weights `h`, `h |P^⊥(y - x)|² / r²`, `Dh(y) (P (y - x))`.
  obtain ⟨hI₁, hI₂, hI⟩ :=
    integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul (V := V) hφ hφ1 hρ hρR hRW
      (c := fun p ↦ h p.1) (hh.continuousOn.comp_continuous hy hyW).aestronglyMeasurable
      fun p hp ↦ hBh _ (mem_closedBall_iff_norm.2 hp)
  obtain ⟨-, hJ₂, hJ⟩ :=
    integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul_normal (V := V) hφ hφ1 hρ hρR hRW
      (c := fun p ↦ h p.1) (hh.continuousOn.comp_continuous hy hyW).aestronglyMeasurable
      fun p hp ↦ hBh _ (mem_closedBall_iff_norm.2 hp)
  obtain ⟨hD₁, -, -⟩ :=
    integrable_and_hasDerivAt_integral_comp_norm_sub_div_mul (V := V) hφ hφ1 hρ hρR hRW
      (c := fun p ↦ fderiv ℝ h p.1 ((p.2 : E →L[ℝ] E) (p.1 - x)))
      ((hDh.comp_continuous hy hyW).clm_apply hPv).aestronglyMeasurable
      (B := BD * R) fun p hp ↦ (abs_apply_apply_le _ p.2.property _).trans (mul_le_mul
        (hBD _ (mem_closedBall_iff_norm.2 hp)) hp (norm_nonneg _)
        ((norm_nonneg _).trans (hBD _ (mem_closedBall_iff_norm.2 hp))))
  -- Rewrite `I` as an integral against `V`, and expand the first variation of `X_ρ`.
  have hIw : (fun s ↦ s ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / s) * h y ∂weight V) =
      fun s ↦ s ^ (-(k : ℤ)) * ∫ p, φ (‖(p.1 : E) - x‖ / s) * h p.1 ∂V :=
    funext fun s ↦ congrArg _
      (integral_weight_comp_norm_sub_div_mul hφ.continuous hh.continuousOn s)
  rw [hIw, hJ.deriv,
    firstVariation_radialCutoffField_eq_add hφ hφ0 hφ1 hh hρ hρW hI₁ hI₂ hJ₂ hD₁]
  convert ((hasDerivAt_zpow (-(k : ℤ)) ρ (Or.inl hρ.ne')).mul hI) using 1
  rw [zpow_sub_one₀ hρ.ne']
  push_cast
  ring

end Euclidean
