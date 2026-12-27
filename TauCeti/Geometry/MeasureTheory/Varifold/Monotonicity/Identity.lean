/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.MeanCurvature
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Basic
import TauCeti.MeasureTheory.Integral.Radial.CutoffLimit
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# The monotonicity identity for Euclidean varifolds

Let `V` be a `k`-varifold on an open set `W` of a Euclidean space, `x` a point and
`0 < σ ≤ ρ` with the closed ball of radius `ρ` about `x` in `W`; write `r = ‖y - x‖`. Suppose that
the first variation of `V` is represented as `δV(X) = -∫ ⟪H, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dτ` on `C¹` fields
with compact support in `W`. The **monotonicity identity** (`Euclidean.monotonicity_identity`)
compares the mass ratios of `V` at the radii `σ` and `ρ`:

`ρ⁻ᵏ ‖V‖(B_ρ(x)) - σ⁻ᵏ ‖V‖(B_σ(x)) = ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)
  - ∫_σ^ρ t⁻ᵏ⁻¹ δV(1_{B_t(x)} (y - x)) dt`,

where `δV(1_{B_t(x)} (y - x)) = -∫_{B_t(x)} ⟪H, y - x⟫ d‖V‖ + ∫_{B_t(x)} ⟪η, y - x⟫ dτ`.

It is obtained from the weighted identity of `Varifold/Monotonicity/Basic.lean` for the radial
cut-offs `TauCeti.radialCutoffDeriv n`, by integrating over the radii in `[σ, ρ]` and letting the
cut-offs increase to the indicator of the ball.

## Main results

* `Euclidean.monotonicity_identity`: the identity, for any representation `(H, τ, η)` of `δV`.
* `Euclidean.monotonicity_identity_firstVariationMeasure`: the identity in terms of the total
  variation measure `‖δV‖` and its polar field.
* `Euclidean.IsStationary.monotonicity_identity`: the stationary case, without first variation
  term.
* `Euclidean.IsStationary.zpow_mul_weight_real_ball_eq`: the mass ratio of a stationary cone with
  vertex `x` is constant.
* `Euclidean.IsStationary.integrableOn_zpow_mul_norm_sub_apply_sq`: for a stationary varifold
  `r⁻ᵏ⁻² |P^⊥(y - x)|²` is integrable over the whole ball `{r < ρ}`.
* `Euclidean.tendsto_setIntegral_zpow_mul_norm_sub_apply_sq`: when it is integrable there, the
  normal term over the ball is the limit of the normal terms over the annuli `{σ ≤ r < ρ}` as `σ`
  decreases to `0`.
* `Euclidean.IsStationary.ae_apply_sub_eq_sub_of_zpow_mul_weight_real_ball_eq`: the case of
  equality. If `V` is stationary, `closedBall x ρ ⊆ W` and the mass ratios at the radii `σ > 0` and
  `ρ` are equal, then `y - x ∈ P` for `V`-almost every `(y, P)` with `σ ≤ |y - x| < ρ`.
* `Euclidean.IsStationary.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq`: if the mass
  ratio is constant on `(0, ρ]`, this holds for `V`-almost every `(y, P)` with `|y - x| < ρ`.
* `Euclidean.exp_mul_add_integral_le_of_firstVariationMass_le`: if `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))`
  for `σ < t < ρ`, then `e^{Λσ} σ⁻ᵏ ‖V‖(B_σ(x)) + ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV` is at most
  `e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`. The hypothesis holds when `|H_V| ≤ Λ` and `σ_V = 0` on the ball
  (`Euclidean.firstVariationMass_le_mul_weight`).

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, 17.2-17.5 and 40.1-40.3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric TauCeti
open scoped Distributions Topology InnerProductSpace NNReal ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {W : Opens E} {x : E} {σ ρ R s : ℝ}

/-! ### The normal part of the radius vector -/

omit [FiniteDimensional ℝ E] in
/-- `‖v‖⁻ᵏ (‖v - P v‖² / ‖v‖²) = ‖v‖⁻ᵏ⁻² ‖v - P v‖²`; at `v = 0` both sides vanish. -/
private theorem zpow_mul_normalRatio (P : E →L[ℝ] E) (v : E) :
    ‖v‖ ^ (-(k : ℤ)) * (‖v - P v‖ ^ 2 / ‖v‖ ^ 2) = ‖v‖ ^ (-(k : ℤ) - 2) * ‖v - P v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [zpow_sub₀ (norm_ne_zero_iff.2 hv)]
    norm_cast
    ring

/-- The distance to `x` is a continuous function of the base point of a pair `(y, P)`. -/
private theorem continuous_norm_fst_sub (x : E) :
    Continuous fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ :=
  ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm

variable [MeasurableSpace E] [BorelSpace E] {V : Measure (W × grassmannian ℝ E k)}

/-- The ratio `|P^⊥(y - x)|² / |y - x|²` is a measurable function of `(y, P)`. -/
private theorem measurable_normalRatio (x : E) : Measurable fun p : W × grassmannian ℝ E k ↦
    ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2 := by
  have hy : Continuous fun p : W × grassmannian ℝ E k ↦ (p.1 : E) - x :=
    (continuous_subtypeVal.comp continuous_fst).sub continuous_const
  have hP := (continuous_subtypeVal.comp continuous_snd).clm_apply hy
  exact ((hy.sub hP).norm.measurable.pow_const 2).div (hy.norm.measurable.pow_const 2)

/-- The varifold has finite mass over a closed ball contained in `W`. -/
private theorem measure_norm_fst_sub_le_lt_top [IsFiniteMeasureOnCompacts V]
    (hRW : closedBall x R ⊆ W) :
    V {p | ‖(p.1 : E) - x‖ ≤ R} < ∞ := by
  have h := weight_lt_top_of_isCompact (V := V) (isCompact_closedBall x R) hRW
  rw [weight_apply measurableSet_closedBall] at h
  convert h using 2
  ext p
  exact (mem_closedBall_iff_norm (a := x) (b := (p.1 : E))).symm

/-- A bounded measurable function is integrable over a closed ball contained in `W`. -/
private theorem integrableOn_norm_fst_sub_le [IsFiniteMeasureOnCompacts V]
    (hRW : closedBall x R ⊆ W) {c : W × grassmannian ℝ E k → ℝ} (hc : Measurable c)
    {B : ℝ} (hB : ∀ p, ‖c p‖ ≤ B) : IntegrableOn c {p | ‖(p.1 : E) - x‖ ≤ R} V :=
  have : IsFiniteMeasure (V.restrict {p | ‖(p.1 : E) - x‖ ≤ R}) :=
    ⟨by simpa using measure_norm_fst_sub_le_lt_top hRW⟩
  Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ hB)

/-- The mass of `V` over the open ball of radius `s` about `x`, as an integral over pairs. -/
private theorem setIntegral_one_eq_weight_real (s : ℝ) :
    ∫ _ in {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < s}, (1 : ℝ) ∂V =
      (weight V).real (ball x s) := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def,
    weight_apply measurableSet_ball]
  congr 2
  ext p
  exact (mem_ball_iff_norm (a := x) (b := (p.1 : E))).symm

/-- `r⁻ᵏ⁻² |P^⊥(y - x)|²` is integrable over an annulus with positive inner radius whose outer
closed ball lies in `W`. -/
theorem integrableOn_zpow_mul_norm_sub_apply_sq [IsFiniteMeasureOnCompacts V] (hσ : 0 < σ)
    (hρW : closedBall x ρ ⊆ W) :
    IntegrableOn (fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2)
      {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} V := by
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  simp only [← zpow_mul_normalRatio]
  have hlt : V {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} < ∞ :=
    (measure_mono (show {p : W × grassmannian ℝ E k | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} ⊆
      {p | ‖(p.1 : E) - x‖ ≤ ρ} from fun p hp ↦ hp.2.le)).trans_lt
      (measure_norm_fst_sub_le_lt_top (V := V) hρW)
  have hfin : IsFiniteMeasure (V.restrict {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}) :=
    ⟨by simpa using hlt⟩
  refine Integrable.of_bound ((hr.pow_const _).mul (measurable_normalRatio x)).aestronglyMeasurable
    (σ ^ (-(k : ℤ))) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_le measurable_const hr).inter
    (measurableSet_lt hr measurable_const))] with p hp
  rw [norm_mul, norm_zpow, norm_norm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine (mul_le_of_le_one_right (by positivity) ((Real.norm_eq_abs _).trans_le
    (grassmannian.abs_norm_sub_apply_sq_div_le_one p.2.property _))).trans ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hσ.le hp.1 _)

/-! ### The identity for a smooth cut-off -/

/-- The differential identity for the smooth cut-off `φₙ`, with the derivative of the normal term
moved to the left-hand side: for `I(s) = ∫ φₙ(r / s) dV` and
`J(s) = ∫ φₙ(r / s) |P^⊥(y - x)|² r⁻² dV`,
`d/ds (s⁻ᵏ (I(s) - J(s))) = s⁻ᵏ⁻¹ (k J(s) - δV(φₙ(r / s) (y - x)))`. -/
private theorem hasDerivAt_zpow_mul_integral_sub [IsFiniteMeasureOnCompacts V] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    HasDerivAt (fun s ↦ s ^ (-(k : ℤ)) * ((∫ p, φ (‖(p.1 : E) - x‖ / s) * 1 ∂V) -
        ∫ p, φ (‖(p.1 : E) - x‖ / s) *
          (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V))
      (s ^ (-(k : ℤ) - 1) * (k * (∫ p, φ (‖(p.1 : E) - x‖ / s) *
          (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) -
        firstVariation V
          (radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs hsW))) s := by
  obtain ⟨R, hsR, hRW⟩ := W.isOpen.exists_gt_closedBall_subset hsW
  have hI := hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul (V := V) (h := fun _ ↦ 1)
    hφ hφ0 hφ1 contDiffOn_const hs hsW
  have hJ := hasDerivAt_integral_comp_norm_sub_div_mul (V := V) hφ hφ1 hs hsR hRW
    (measurable_normalRatio x).aestronglyMeasurable (B := 1)
    fun p _ ↦ grassmannian.abs_norm_sub_apply_sq_div_le_one p.2.property _
  have hw (t : ℝ) : ∫ y, φ (‖y - x‖ / t) * 1 ∂weight V =
      ∫ p, φ (‖(p.1 : E) - x‖ / t) * 1 ∂V :=
    integral_weight (by have := hφ.continuous; fun_prop)
  simp only [hw, one_mul, fderiv_fun_const, zero_apply, mul_zero,
    integral_zero] at hI
  rw [hJ.deriv] at hI
  convert hI.sub ((hasDerivAt_zpow (-(k : ℤ)) s (Or.inl hs.ne')).mul hJ) using 1
  · ext t
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  · push_cast
    ring

variable {H : W → E} {τ : Measure W} {η : W → E}

/-- For a vector field `Z` integrable over the points of `W` in a closed ball about `x`,
`⟪Z(y), y - x⟫` is integrable there. -/
private theorem integrableOn_inner_sub {Z : W → E} {μ : Measure W}
    (hRW : closedBall x R ⊆ W) (hZ : LocallyIntegrable Z μ) :
    IntegrableOn (fun y : W ↦ ⟪Z y, (y : E) - x⟫_ℝ) {y : W | ‖(y : E) - x‖ ≤ R} μ := by
  have hK : IsCompact {y : W | ‖(y : E) - x‖ ≤ R} := by
    convert Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x R)
      (by simpa using hRW) using 1
    ext y
    exact (mem_closedBall_iff_norm (a := x) (b := (y : E))).symm
  have hc : Continuous fun y : W ↦ (y : E) - x := continuous_subtypeVal.sub continuous_const
  refine ((hZ.integrableOn_isCompact hK).norm.mul_const R).mono'
    ((hZ.integrableOn_isCompact hK).aestronglyMeasurable.inner hc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

/-- The first variation of the radial cut-off field, through a representation of `δV`. -/
private theorem firstVariation_radialCutoffField_eq {φ : ℝ → ℝ}
    (hrep : ∀ X : 𝓓^{1}(W, E), firstVariation V X =
      -∫ y, ⟪H y, X y⟫_ℝ ∂(weight V).comap (↑) + ∫ y, ⟪η y, X y⟫_ℝ ∂τ)
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    firstVariation V (radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs hsW) =
      -(∫ y : W, φ (‖(y : E) - x‖ / s) * ⟪H y, (y : E) - x⟫_ℝ ∂(weight V).comap (↑)) +
        ∫ y : W, φ (‖(y : E) - x‖ / s) * ⟪η y, (y : E) - x⟫_ℝ ∂τ := by
  simp only [hrep, coe_radialCutoffField, mul_one, inner_smul_right]

/-- `s ↦ s⁻ᵏ⁻¹` is continuous on an interval of positive radii. -/
private theorem continuousOn_zpow_neg_sub_one (k : ℕ) (hσ : 0 < σ) :
    ContinuousOn (fun s : ℝ ↦ s ^ (-(k : ℤ) - 1)) (Icc σ ρ) :=
  continuousOn_id.zpow₀ _ fun _ hs ↦ Or.inl (hσ.trans_le hs.1).ne'

/-- The integrated identity for a smooth cut-off, with its first variation term written through a
representation of `δV`. -/
private theorem zpow_mul_integral_sub_eq [IsFiniteMeasureOnCompacts V]
    (hH : LocallyIntegrable H ((weight V).comap (↑))) (hη : LocallyIntegrable η τ)
    (hrep : ∀ X : 𝓓^{1}(W, E), firstVariation V X =
      -∫ y, ⟪H y, X y⟫_ℝ ∂(weight V).comap (↑) + ∫ y, ⟪η y, X y⟫_ℝ ∂τ)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρW : closedBall x ρ ⊆ W) (n : ℕ) :
    ρ ^ (-(k : ℤ)) * ((∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / ρ) * 1 ∂V) -
        ∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / ρ) *
          (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) -
      σ ^ (-(k : ℤ)) * ((∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / σ) * 1 ∂V) -
        ∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / σ) *
          (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) =
      k * (∫ s in σ..ρ, s ^ (-(k : ℤ) - 1) *
          ∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / s) *
            (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) +
        (∫ s in σ..ρ, s ^ (-(k : ℤ) - 1) * ∫ y : W, radialCutoffDeriv (n + 1)
          (‖(y : E) - x‖ / s) * ⟪H y, (y : E) - x⟫_ℝ ∂(weight V).comap (↑)) -
        ∫ s in σ..ρ, s ^ (-(k : ℤ) - 1) * ∫ y : W, radialCutoffDeriv (n + 1)
          (‖(y : E) - x‖ / s) * ⟪η y, (y : E) - x⟫_ℝ ∂τ := by
  have hw := continuousOn_zpow_neg_sub_one (ρ := ρ) k hσ
  have hrV := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  have hrW : Measurable fun y : W ↦ ‖(y : E) - x‖ :=
    (continuous_subtypeVal.sub continuous_const).norm.measurable
  have i₁ := intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul hrV
    (integrableOn_norm_fst_sub_le (V := V) hρW (measurable_normalRatio x)
      fun p ↦ (Real.norm_eq_abs _).trans_le
        (grassmannian.abs_norm_sub_apply_sq_div_le_one p.2.property _)) (n + 1) hσ hσρ hw
  have i₂ := intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul hrW
    (integrableOn_inner_sub hρW hH) (n + 1) hσ hσρ hw
  have i₃ := intervalIntegrable_mul_integral_radialCutoffDeriv_div_mul hrW
    (integrableOn_inner_sub hρW hη) (n + 1) hσ hσρ hw
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i₁.const_mul _) i₂,
    ← intervalIntegral.integral_sub ((i₁.const_mul _).add i₂) i₃]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ s ^ (-(k : ℤ)) *
    ((∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / s) * 1 ∂V) -
      ∫ p, radialCutoffDeriv (n + 1) (‖(p.1 : E) - x‖ / s) *
        (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V))
    (fun s hs ↦ ?_)
    (((i₁.const_mul _).add i₂).sub i₃)).symm
  rw [uIcc_of_le hσρ] at hs
  have hs0 : 0 < s := hσ.trans_le hs.1
  have hsW : closedBall x s ⊆ W := (closedBall_subset_closedBall hs.2).trans hρW
  have key := hasDerivAt_zpow_mul_integral_sub (V := V) (x := x)
    (contDiff_radialCutoffDeriv (n + 1) (n := 1))
    (by
      rw [radialCutoffDeriv_zero]
      exact radialCutoffDeriv_eventuallyEq_one n.succ_ne_zero)
    (fun t ↦ radialCutoffDeriv_of_one_le) hs0 hsW
  rw [firstVariation_radialCutoffField_eq hrep] at key
  convert key using 1
  ring

/-! ### The monotonicity identity -/

/-- **The monotonicity identity.** Let `V` be a varifold on `W` whose first variation is represented
as `δV(X) = -∫ ⟪H, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dτ` on the `C¹` fields with compact support in `W`, with `H`
locally `‖V‖`-integrable and `η` locally `τ`-integrable; the latter holds when `τ` is a Radon
measure and `η` is `τ`-measurable with `|η| ≤ 1`. If `0 < σ ≤ ρ` and the closed ball of radius `ρ`
about `x` lies in `W`, then, with `r = ‖y - x‖`,

`ρ⁻ᵏ ‖V‖(B_ρ(x)) - σ⁻ᵏ ‖V‖(B_σ(x)) = ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)
  - ∫_σ^ρ t⁻ᵏ⁻¹ (∫_{B_t(x)} ⟪η, y - x⟫ dτ - ∫_{B_t(x)} ⟪H, y - x⟫ d‖V‖) dt`

(Simon, *Lectures on Geometric Measure Theory*, 17.2-17.5 and 40.1-40.3). The last integrand is
`δV` at the truncated radial field `1_{B_t(x)} (y - x)`, read through the representation. The
representation by `H_V`, `σ_V` and the polar field of `δV` is
`Euclidean.firstVariation_eq_neg_integral_add_integral`. -/
theorem monotonicity_identity [IsFiniteMeasureOnCompacts V]
    (hH : LocallyIntegrable H ((weight V).comap (↑))) (hη : LocallyIntegrable η τ)
    (hrep : ∀ X : 𝓓^{1}(W, E), firstVariation V X =
      -∫ y, ⟪H y, X y⟫_ℝ ∂(weight V).comap (↑) + ∫ y, ⟪η y, X y⟫_ℝ ∂τ)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρW : closedBall x ρ ⊆ W) :
    ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) - σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      (∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
          ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V) -
        ∫ t in σ..ρ, t ^ (-(k : ℤ) - 1) *
          ((∫ y in {y : W | ‖(y : E) - x‖ < t}, ⟪η y, (y : E) - x⟫_ℝ ∂τ) -
            ∫ y in {y : W | ‖(y : E) - x‖ < t}, ⟪H y, (y : E) - x⟫_ℝ ∂(weight V).comap (↑)) := by
  have hρ := hσ.trans_le hσρ
  have hw := continuousOn_zpow_neg_sub_one (ρ := ρ) k hσ
  have hrV := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  have hrW : Measurable fun y : W ↦ ‖(y : E) - x‖ :=
    (continuous_subtypeVal.sub continuous_const).norm.measurable
  have h1 := integrableOn_norm_fst_sub_le (V := V) hρW (measurable_const (a := (1 : ℝ)))
    (B := 1) fun _ ↦ by simp
  have hq := integrableOn_norm_fst_sub_le (V := V) hρW (measurable_normalRatio x)
    fun p ↦ (Real.norm_eq_abs _).trans_le
      (grassmannian.abs_norm_sub_apply_sq_div_le_one p.2.property _)
  have hHi := integrableOn_inner_sub hρW hH
  have hηi := integrableOn_inner_sub hρW hη
  -- Let the cut-offs increase to the indicator of the ball in the integrated identity.
  have hn := tendsto_add_atTop_nat 1
  have hL := (((tendsto_integral_radialCutoffDeriv_div_mul hrV h1 hρ le_rfl).sub
    (tendsto_integral_radialCutoffDeriv_div_mul hrV hq hρ le_rfl)).const_mul
      (ρ ^ (-(k : ℤ)))).sub (((tendsto_integral_radialCutoffDeriv_div_mul hrV h1 hσ hσρ).sub
    (tendsto_integral_radialCutoffDeriv_div_mul hrV hq hσ hσρ)).const_mul (σ ^ (-(k : ℤ))))
  have hR := (((tendsto_intervalIntegral_mul_integral_radialCutoffDeriv_div_mul hrV hq hσ hσρ
    hw).const_mul (k : ℝ)).add (tendsto_intervalIntegral_mul_integral_radialCutoffDeriv_div_mul
      hrW hHi hσ hσρ hw)).sub (tendsto_intervalIntegral_mul_integral_radialCutoffDeriv_div_mul
      hrW hηi hσ hσρ hw)
  have key := tendsto_nhds_unique (hL.comp hn) ((hR.comp hn).congr fun n ↦
    (zpow_mul_integral_sub_eq hH hη hrep hσ hσρ hρW n).symm)
  simp only [setIntegral_one_eq_weight_real] at key
  -- Evaluate the normal term by integration by parts in the radius.
  have hF : ∀ s ∈ Icc σ ρ, HasDerivAt (fun s : ℝ ↦ -s ^ (-(k : ℤ)))
      (k * s ^ (-(k : ℤ) - 1)) s := fun s hs ↦ by
    convert (hasDerivAt_zpow (-(k : ℤ)) s (Or.inl (hσ.trans_le hs.1).ne')).neg using 1
    push_cast
    ring
  have hparts := intervalIntegral_mul_setIntegral_lt_eq_sub hrV hσρ hF
    (continuousOn_const.mul hw).integrableOn_Icc
    (hq.mono_set fun p (hp : _ < ρ) ↦ hp.le)
  simp only [mul_assoc, intervalIntegral.integral_const_mul, neg_mul, zpow_mul_normalRatio,
    integral_neg] at hparts
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_setIntegral_lt hrW hηi hσ hσρ hw)
    (intervalIntegrable_mul_setIntegral_lt hrW hHi hσ hσρ hw)]
  rw [hparts] at key
  linarith

/-- **The monotonicity identity through the total variation measure.** If `V` has locally bounded
first variation, `0 < σ ≤ ρ` and the closed ball of radius `ρ` about `x` lies in `W`, then

`ρ⁻ᵏ ‖V‖(B_ρ(x)) - σ⁻ᵏ ‖V‖(B_σ(x)) = ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)
  - ∫_σ^ρ t⁻ᵏ⁻¹ ∫_{B_t(x)} ⟪ν, y - x⟫ d‖δV‖ dt`,

with `ν` the polar field of `δV`. -/
theorem monotonicity_identity_firstVariationMeasure [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hρW : closedBall x ρ ⊆ W) :
    ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) - σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      (∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
          ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V) -
        ∫ t in σ..ρ, t ^ (-(k : ℤ) - 1) * ∫ y in {y : W | ‖(y : E) - x‖ < t},
          ⟪firstVariationVector V y, (y : E) - x⟫_ℝ ∂firstVariationMeasure V := by
  simpa using monotonicity_identity (V := V) (H := 0) locallyIntegrable_zero
    locallyIntegrable_firstVariationVector
    (fun X ↦ by simpa using firstVariation_eq_integral_inner hV X) hσ hσρ hρW

/-- **The monotonicity identity for stationary varifolds**: for a stationary varifold, `0 < σ ≤ ρ`
and the closed ball of radius `ρ` about `x` in `W`,
`ρ⁻ᵏ ‖V‖(B_ρ(x)) - σ⁻ᵏ ‖V‖(B_σ(x)) = ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)`. -/
theorem IsStationary.monotonicity_identity [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρW : closedBall x ρ ⊆ W) :
    ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) - σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      ∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
          ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V := by
  simpa [hV.firstVariationMeasure_eq_zero] using monotonicity_identity_firstVariationMeasure
    hV.hasLocallyBoundedFirstVariation hσ hσρ hρW

/-- **The mass ratio of a stationary cone is constant.** If `V` is stationary and, for almost
every `(y, P)`, the radius vector `y - x` lies in the plane of `P`, then `ρ⁻ᵏ ‖V‖(B_ρ(x))` is the
same for all radii `ρ > 0` with the closed ball of radius `ρ` about `x` in `W`. -/
theorem IsStationary.zpow_mul_weight_real_ball_eq [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hcone : ∀ᵐ p ∂V, (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρW : closedBall x ρ ⊆ W) :
    σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) = ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) := by
  refine (sub_eq_zero.1 ((hV.monotonicity_identity hσ hσρ hρW).trans
    (integral_eq_zero_of_ae (ae_restrict_of_ae ?_)))).symm
  filter_upwards [hcone] with p hp
  simp [hp]

/-! ### The normal term over a ball -/

/-- The annuli `{σ ≤ r < ρ}` exhaust the punctured ball as `σ` decreases to `0`. -/
private theorem aecover_annulus {ι : Type*} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l (𝓝 0)) :
    AECover (V.restrict {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}) l
      fun i ↦ {p | u i ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} := by
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  refine ⟨?_, fun i ↦ (measurableSet_le measurable_const hr).inter
    (measurableSet_lt hr measurable_const)⟩
  filter_upwards [ae_restrict_mem ((measurableSet_lt measurable_const hr).inter
    (measurableSet_lt hr measurable_const))] with p hp
  filter_upwards [hu.eventually (Iio_mem_nhds hp.1)] with i hi
  exact ⟨le_of_lt hi, hp.2⟩

/-- For a positive inner radius, integrating over the annulus against the restriction of `V` to the
punctured ball is integrating against `V`. -/
private theorem restrict_restrict_annulus (hσ : 0 < σ) :
    (V.restrict {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}).restrict
      {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} =
      V.restrict {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} := by
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  have hS : MeasurableSet {p : W × grassmannian ℝ E k |
      σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)
  rw [Measure.restrict_restrict hS]
  congr 1
  exact inter_eq_left.2 fun p hp ↦ ⟨hσ.trans_le hp.1, hp.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The integrand `r⁻ᵏ⁻² |P^⊥(y - x)|²` vanishes on the pairs in the ball `{r < ρ}` outside the
punctured ball, where `r = 0`. -/
private theorem zpow_mul_norm_sub_apply_sq_eq_zero {p : W × grassmannian ℝ E k}
    (hp : p ∈ {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ} \
      {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}) :
    ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) * ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 = 0 := by
  have h0 : ‖(p.1 : E) - x‖ = 0 :=
    le_antisymm (not_lt.1 fun h ↦ hp.2 ⟨h, hp.1⟩) (norm_nonneg _)
  simp only [norm_eq_zero.1 h0, map_zero, sub_zero, norm_zero]
  simp

/-- For a stationary varifold, `r⁻ᵏ⁻² |P^⊥(y - x)|²` is integrable over a ball whose closure lies in
`W`. -/
theorem IsStationary.integrableOn_zpow_mul_norm_sub_apply_sq [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hρW : closedBall x ρ ⊆ W) :
    IntegrableOn (fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2) {p | ‖(p.1 : E) - x‖ < ρ} V := by
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ} = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ (hρ.trans (norm_nonneg ((p.1 : E) - x))).not_gt hp
    simp [this]
  -- The annuli with inner radii `ρ / (n + 1)` have integrals bounded by the mass ratio.
  have hu : Tendsto (fun n : ℕ ↦ ρ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ
  have hu0 (n : ℕ) : 0 < ρ * (1 / ((n : ℝ) + 1)) := by positivity
  have huρ (n : ℕ) : ρ * (1 / ((n : ℝ) + 1)) ≤ ρ :=
    mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).2 (by simp))
  have hi := (aecover_annulus (V := V) (x := x) (ρ := ρ)
    hu).integrable_of_integral_bounded_of_nonneg_ae (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ))
    (f := fun p ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2)
    (fun n ↦ by
      rw [IntegrableOn, restrict_restrict_annulus (hu0 n)]
      exact Euclidean.integrableOn_zpow_mul_norm_sub_apply_sq (hu0 n) hρW)
    (ae_of_all _ fun p ↦ by positivity) (Eventually.of_forall fun n ↦ by
      rw [restrict_restrict_annulus (hu0 n), ← hV.monotonicity_identity (hu0 n) (huρ n) hρW]
      exact sub_le_self _ (by positivity))
  exact IntegrableOn.of_forall_sdiff_eq_zero hi (measurableSet_lt hr measurable_const)
    fun p hp ↦ zpow_mul_norm_sub_apply_sq_eq_zero hp

/-- If `r⁻ᵏ⁻² |P^⊥(y - x)|²` is integrable over the ball `{r < ρ}`, its integrals over the annuli
`{σ ≤ r < ρ}` converge to its integral over the ball as `σ` decreases to `0`. For a stationary
varifold it is integrable by `Euclidean.IsStationary.integrableOn_zpow_mul_norm_sub_apply_sq`. -/
theorem tendsto_setIntegral_zpow_mul_norm_sub_apply_sq
    (h : IntegrableOn (fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2) {p | ‖(p.1 : E) - x‖ < ρ} V) :
    Tendsto (fun σ : ℝ ↦ ∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ},
        ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) * ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V)
      (𝓝[>] 0) (𝓝 (∫ p in {p | ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
        ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V)) := by
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  -- The integrand vanishes at the centre, so the ball can be replaced by the punctured ball, which
  -- the annuli exhaust.
  have hsub : {p : W × grassmannian ℝ E k | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} ⊆
      {p | ‖(p.1 : E) - x‖ < ρ} := fun p hp ↦ hp.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_lt hr measurable_const)
    hsub fun p hp ↦ zpow_mul_norm_sub_apply_sq_eq_zero hp]
  refine ((aecover_annulus (V := V) (x := x) (ρ := ρ) (l := 𝓝[>] 0) (u := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds)).integral_tendsto_of_countably_generated
    (h.mono_set fun p hp ↦ hp.2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [id, restrict_restrict_annulus hs]

/-- **Equality in the monotonicity formula at two radii.** If `V` is stationary, the closed ball of
radius `ρ` about `x` lies in `W` and the mass ratios of `V` at the radii `σ` and `ρ` are equal, then
`y - x` lies in the plane `P` for `V`-almost every `(y, P)` with `σ ≤ |y - x| < ρ`. -/
theorem IsStationary.ae_apply_sub_eq_sub_of_zpow_mul_weight_real_ball_eq
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V) (hσ : 0 < σ) (hρW : closedBall x ρ ⊆ W)
    (h : σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)) :
    ∀ᵐ p ∂V, σ ≤ ‖(p.1 : E) - x‖ → ‖(p.1 : E) - x‖ < ρ →
      (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x := by
  rcases lt_or_ge ρ σ with hσρ | hσρ
  · exact ae_of_all _ fun p hp hpρ ↦ absurd (hp.trans_lt hpρ) hσρ.not_gt
  have hr := (continuous_norm_fst_sub (W := W) (k := k) x).measurable
  have hS : MeasurableSet {p : W × grassmannian ℝ E k |
      σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)
  -- The normal term over the annulus is the difference of the mass ratios, so it vanishes.
  have hzero := hV.monotonicity_identity hσ hσρ hρW
  rw [h, sub_self, eq_comm, setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun p ↦ by positivity)
    (Euclidean.integrableOn_zpow_mul_norm_sub_apply_sq hσ hρW),
    EventuallyEq, ae_restrict_iff' hS] at hzero
  filter_upwards [hzero] with p hp hpσ hpρ
  have := (mul_eq_zero.1 (hp ⟨hpσ, hpρ⟩)).resolve_left (zpow_ne_zero _ (hσ.trans_le hpσ).ne')
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))).symm

/-- **Equality in the monotonicity formula.** If `V` is stationary, the closed ball of radius `ρ`
about `x` lies in `W` and the mass ratio `σ⁻ᵏ ‖V‖(B_σ(x))` is the same for all `0 < σ ≤ ρ`, then
`y - x` lies in the plane `P` for `V`-almost every `(y, P)` with `|y - x| < ρ`. -/
theorem IsStationary.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V) (hρW : closedBall x ρ ⊆ W)
    (h : ∀ σ ∈ Ioo 0 ρ, σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)) :
    ∀ᵐ p ∂V, ‖(p.1 : E) - x‖ < ρ → (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x := by
  -- The annuli with rational inner radii exhaust the punctured ball.
  have hann : ∀ᵐ p ∂V, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 ρ → (q : ℝ) ≤ ‖(p.1 : E) - x‖ →
      ‖(p.1 : E) - x‖ < ρ → (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : (q : ℝ) ∈ Ioo 0 ρ
    · filter_upwards [hV.ae_apply_sub_eq_sub_of_zpow_mul_weight_real_ball_eq hq.1 hρW (h q hq)]
        with p hp _ using hp
    · exact ae_of_all _ fun p hq' ↦ absurd hq' hq
  filter_upwards [hann] with p hp hpρ
  rcases eq_or_ne ((p.1 : E) - x) 0 with hx | hx
  · simp [hx]
  · obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (norm_pos_iff.2 hx)
    exact hp q ⟨hq0, hq.trans hpρ⟩ hq.le hpρ

/-! ### The monotonicity inequality with the normal term -/

/-- The first variation of the truncated radial field is at most the total first variation of the
ball times the radius. -/
private theorem setIntegral_inner_le [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) {Λ : ℝ≥0} (hs : 0 < s) (hsW : closedBall x s ⊆ W)
    (hΛ : firstVariationMass V (ball x s) ≤ Λ * weight V (ball x s)) :
    ∫ y in {y : W | ‖(y : E) - x‖ < s}, ⟪firstVariationVector V y, (y : E) - x⟫_ℝ
      ∂firstVariationMeasure V ≤ s * (Λ * (weight V).real (ball x s)) := by
  have hset : {y : W | ‖(y : E) - x‖ < s} = (↑) ⁻¹' ball x s := by
    ext y
    exact (mem_ball_iff_norm (a := x) (b := (y : E))).symm
  have hw : Λ * weight V (ball x s) < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (weight_ball_ne_top hsW).lt_top
  have hm : firstVariationMeasure V {y : W | ‖(y : E) - x‖ < s} ≤ Λ * weight V (ball x s) := by
    rwa [hset, firstVariationMeasure_preimage_coe hV isOpen_ball]
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const_ae' (C := s)
    (hm.trans_lt hw) ?_).trans ?_)
  · filter_upwards [ae_norm_firstVariationVector_eq_one (V := V)] with y hy hys
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hy, one_mul]
    exact le_of_lt hys
  · refine mul_le_mul_of_nonneg_left ?_ hs.le
    simpa [measureReal_def] using ENNReal.toReal_mono hw.ne hm

/-- **The monotonicity inequality with the normal term.** Let `V` have locally bounded first
variation, `0 < σ ≤ ρ` with the closed ball of radius `ρ` about `x` in `W`, and suppose that
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `σ < t < ρ`. Then

`e^{Λσ} σ⁻ᵏ ‖V‖(B_σ(x)) + ∫_{σ ≤ r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV ≤ e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`

(Simon, *Lectures on Geometric Measure Theory*, 40.2). -/
theorem exp_mul_add_integral_le_of_firstVariationMass_le [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hρW : closedBall x ρ ⊆ W) {Λ : ℝ≥0}
    (hΛ : ∀ t ∈ Ioo σ ρ, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    Real.exp (Λ * σ) * (σ ^ (-(k : ℤ)) * (weight V).real (ball x σ)) +
        ∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
          ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V ≤
      Real.exp (Λ * ρ) * (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)) := by
  -- `m` is the mass ratio, `N` the normal term and `D` the first variation term.
  set m : ℝ → ℝ := fun t ↦ t ^ (-(k : ℤ)) * (weight V).real (ball x t) with hm
  set N : ℝ → ℝ := fun t ↦ ∫ p in {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < t},
    ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) * ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V
  set D : ℝ → ℝ := fun t ↦ t ^ (-(k : ℤ) - 1) * ∫ y in {y : W | ‖(y : E) - x‖ < t},
    ⟪firstVariationVector V y, (y : E) - x⟫_ℝ ∂firstVariationMeasure V
  have hsub {t : ℝ} (ht : t ≤ ρ) : closedBall x t ⊆ W := (closedBall_subset_closedBall ht).trans hρW
  have hid {t : ℝ} (ht : t ∈ Icc σ ρ) : m t - m σ = N t - ∫ s in σ..t, D s :=
    monotonicity_identity_firstVariationMeasure hV hσ ht.1 (hsub ht.2)
  have hNmono {t : ℝ} (ht : t ≤ ρ) : N t ≤ N ρ :=
    setIntegral_mono_set (integrableOn_zpow_mul_norm_sub_apply_sq hσ hρW)
      (ae_of_all _ fun p ↦ by positivity)
      (Eventually.of_forall fun p hp ↦ ⟨hp.1, hp.2.trans_le ht⟩)
  have hN0 : 0 ≤ N ρ := integral_nonneg fun p ↦ by positivity
  have hDi : IntervalIntegrable D volume σ ρ := intervalIntegrable_mul_setIntegral_lt
    (continuous_subtypeVal.sub continuous_const).norm.measurable
    (integrableOn_inner_sub hρW locallyIntegrable_firstVariationVector) hσ hσρ
    (continuousOn_zpow_neg_sub_one k hσ)
  have hgr := exp_mul_mul_le_exp_mul_mul_sub_integral (c := m σ + N ρ) (Λ := Λ) hσρ hDi <|
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      have ht0 : 0 < t := hσ.trans ht.1
      have h1 : D t ≤ Λ * m t := by
        have := mul_le_mul_of_nonneg_left (setIntegral_inner_le hV ht0 (hsub ht.2.le) (hΛ t ht))
          (zpow_nonneg ht0.le (-(k : ℤ) - 1))
        refine this.trans_eq ?_
        rw [hm, zpow_sub_one₀ ht0.ne']
        field_simp
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ Λ.coe_nonneg)
      linarith [hid ⟨ht.1.le, ht.2.le⟩, hNmono ht.2.le]
  have hρid := hid ⟨hσρ, le_rfl⟩
  rw [show m σ + N ρ - ∫ s in σ..ρ, D s = m ρ by linarith, mul_add] at hgr
  have h1 : 1 ≤ Real.exp (Λ * σ) := Real.one_le_exp (by positivity)
  exact (add_le_add_right (le_mul_of_one_le_left hN0 h1) _).trans hgr

end Euclidean
