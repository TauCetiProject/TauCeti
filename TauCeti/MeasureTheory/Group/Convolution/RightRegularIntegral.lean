/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The right regular representation integrated against a kernel

Let `G` be a semigroup with a topology in which multiplication is separately continuous, and `μ`
a measure on `G`. An integrable function `e : G → ℂ` acts on the bounded continuous functions on
`G` by

```text
(ρ(e) F)(x) = ∫ g, e g * F (x * g) ∂μ.
```

The integral is taken pointwise: for each `F` and each `x` it is the Bochner integral of the
scalar function `g ↦ e g * F (x * g)`. In this weak sense `ρ(e)` is the superposition of the right
translations `(R_g F)(x) = F (x * g)` weighted by `e`; it is not an operator-valued Bochner
integral, which need not exist: `g ↦ R_g` is in general not strongly measurable for the operator
norm (on `G = ℝ`, `‖R_g - R_h‖ = 2` whenever `g ≠ h`).
The operator `ρ(e)` has norm at most `∫ ‖e‖`, commutes with left translations, and depends
linearly on `e` and only on its class modulo `μ`-null sets.

For a group with a left-invariant measure, right translation of `ρ(e) F` is integration against a
left translate of `e`, and composition corresponds to convolution: `ρ(e) ∘ ρ(e')` is `ρ` of
`h ↦ ∫ g, e g * e' (g⁻¹ * h) ∂μ`. In particular `ρ(e)` is idempotent when `e` is idempotent for
convolution almost everywhere.

## Main definitions

* `TauCeti.rightRegularIntegral e μ`: the operator `F ↦ (x ↦ ∫ g, e g * F (x * g) ∂μ)` on
  bounded continuous functions, for integrable `e`, and `0` otherwise.

## Main results

* `TauCeti.rightRegularIntegral_apply`, `TauCeti.norm_rightRegularIntegral_le`: the defining
  integral and the bound `‖ρ(e)‖ ≤ ∫ ‖e‖`; `TauCeti.rightRegularIntegral_of_not_integrable`: the
  operator is `0` for non-integrable `e`.
* `TauCeti.rightRegularIntegral_congr_ae`, `TauCeti.rightRegularIntegral_add`,
  `TauCeti.rightRegularIntegral_smul`: `ρ(e)` depends only on the class of `e` modulo null sets,
  and linearly on integrable `e`.
* `TauCeti.rightRegularIntegral_compContinuous_mulLeft`: `ρ(e)` commutes with left translations.
* `TauCeti.rightRegularIntegral_apply_mul`: right translation of `ρ(e) F` is integration against
  a left translate of `e`.
* `TauCeti.integral_mul_integral_mul_apply_mul`: for an essentially bounded `f`, integrating
  against `e'` and then against `e` is integration against the convolution of `e` and `e'`;
  `TauCeti.rightRegularIntegral_rightRegularIntegral_apply`, its case `f = F (x * ·)`:
  `ρ(e) ∘ ρ(e')` is integration against the convolution of `e` and `e'`.
* `TauCeti.isIdempotentElem_rightRegularIntegral`: `ρ(e)` is idempotent when `e ⋆ e = e` almost
  everywhere.
* `TauCeti.stronglyMeasurable_integral_smul_apply_mul`: strong measurability of
  `y ↦ ∫ a, e a • F (y * a) ∂μ` for integrable `e` and strongly measurable `F`, without
  σ-finiteness of `μ`.
* `TauCeti.continuous_integral_smul_apply_mul`: for an integrable `e : G → 𝕜` and an essentially
  bounded `F : G → E` (`MemLp F ∞ μ`), the convolution `g ↦ ∫ t, e t • F (g * t) ∂μ` is continuous.
* `TauCeti.continuous_integral_smul_apply_mul_of_hasCompactSupport`: the same for a continuous `e`
  with compact support and a locally integrable `F`.
* `TauCeti.equicontinuous_integral_smul_apply_mul`: for an integrable `e` with compact support, the
  convolutions of functions `F i` that are uniformly bounded on compact sets are equicontinuous.
* `TauCeti.continuous_integral_smul_apply_mul_of_hasCompactSupport`: for a left-invariant `μ`, this
  convolution is continuous if `e` is continuous of compact support and `F` is locally integrable.

## Provenance

`TauCeti.continuous_integral_smul_apply_mul` follows `New.IsBoundedMeasurable.continuous_convolve`
in `grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ENNReal

namespace TauCeti

variable {G : Type*}

section Semigroup

variable [Semigroup G] [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G]
  [OpensMeasurableSpace G] {e : G → ℂ} {μ : Measure G}

omit [Semigroup G] [SeparatelyContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The pointwise bound `‖a * F y‖ ≤ ‖a‖ * ‖F‖` for a bounded continuous `F`. -/
private theorem norm_mul_apply_le (a : ℂ) (F : G →ᵇ ℂ) (y : G) : ‖a * F y‖ ≤ ‖a‖ * ‖F‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)

omit [Semigroup G] in
/-- For integrable `e` and bounded continuous `F`, the integrand `g ↦ e g * F (x * g)` is
integrable. -/
private theorem integrable_mul_apply_mul [Mul G] [SeparatelyContinuousMul G]
    (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) : Integrable (fun g => e g * F (x * g)) μ :=
  he.mul_bdd (F.continuous.comp (continuous_const_mul x)).aestronglyMeasurable
    (Eventually.of_forall fun g => F.norm_coe_le_norm (x * g))

private theorem continuous_integral_mul_apply_mul [FirstCountableTopology G]
    (he : Integrable e μ) (F : G →ᵇ ℂ) : Continuous fun x => ∫ g, e g * F (x * g) ∂μ :=
  continuous_of_dominated (bound := fun g => ‖e g‖ * ‖F‖)
    (fun x => (integrable_mul_apply_mul he F x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun g => norm_mul_apply_le (e g) F (x * g))
    (he.norm.mul_const _)
    (Eventually.of_forall fun g =>
      continuous_const.mul (F.continuous.comp (continuous_mul_const g)))

omit [SeparatelyContinuousMul G] [OpensMeasurableSpace G] in
private theorem norm_integral_mul_apply_mul_le (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) :
    ‖∫ g, e g * F (x * g) ∂μ‖ ≤ (∫ g, ‖e g‖ ∂μ) * ‖F‖ :=
  norm_integral_smul_le he (Eventually.of_forall fun g => F.norm_coe_le_norm (x * g))

/-- The bounded continuous function `x ↦ ∫ g, e g * F (x * g) ∂μ`, for integrable `e`. -/
private def rightRegularIntegralAux [FirstCountableTopology G] (he : Integrable e μ)
    (F : G →ᵇ ℂ) : G →ᵇ ℂ :=
  .ofNormedAddCommGroup _ (continuous_integral_mul_apply_mul he F) _
    (norm_integral_mul_apply_mul_le he F)

variable [FirstCountableTopology G]

/-- The linear map `F ↦ (x ↦ ∫ g, e g * F (x * g) ∂μ)`, for integrable `e`. -/
private def rightRegularIntegralₗ (he : Integrable e μ) : (G →ᵇ ℂ) →ₗ[ℂ] G →ᵇ ℂ where
  toFun := rightRegularIntegralAux he
  map_add' F F' := by
    ext x
    simp [rightRegularIntegralAux, mul_add,
      integral_add (integrable_mul_apply_mul he F x) (integrable_mul_apply_mul he F' x)]
  map_smul' c F := by
    ext x
    simp [rightRegularIntegralAux, mul_left_comm _ c, integral_const_mul]

private theorem norm_rightRegularIntegralₗ_apply_le (he : Integrable e μ) (F : G →ᵇ ℂ) :
    ‖rightRegularIntegralₗ he F‖ ≤ (∫ g, ‖e g‖ ∂μ) * ‖F‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
    (norm_integral_mul_apply_mul_le he F)

open scoped Classical in
variable (e μ) in
/-- **The right regular representation integrated against `e`**: the operator
`F ↦ (x ↦ ∫ g, e g * F (x * g) ∂μ)` on bounded continuous functions, for integrable `e`, and `0`
otherwise. The integral is taken pointwise, for each `F` and `x`; it is not an operator-valued
integral. The operator commutes with left translations, and for a left-invariant measure on a
group composition corresponds to convolution
(`TauCeti.rightRegularIntegral_rightRegularIntegral_apply`). -/
def rightRegularIntegral : (G →ᵇ ℂ) →L[ℂ] G →ᵇ ℂ :=
  if he : Integrable e μ then
    (rightRegularIntegralₗ he).mkContinuous (∫ g, ‖e g‖ ∂μ) (norm_rightRegularIntegralₗ_apply_le he)
  else 0

/-- `ρ(e)` is `0` when `e` is not integrable. -/
@[simp]
theorem rightRegularIntegral_of_not_integrable (he : ¬Integrable e μ) :
    rightRegularIntegral e μ = 0 := by
  simp [rightRegularIntegral, he]

/-- The value of `ρ(e) F` at `x` is `∫ g, e g * F (x * g) ∂μ`, for integrable `e`. -/
@[simp]
theorem rightRegularIntegral_apply (he : Integrable e μ) (F : G →ᵇ ℂ) (x : G) :
    rightRegularIntegral e μ F x = ∫ g, e g * F (x * g) ∂μ := by
  simp only [rightRegularIntegral, he, ↓reduceDIte, LinearMap.mkContinuous_apply,
    rightRegularIntegralₗ, LinearMap.coe_mk, AddHom.coe_mk, rightRegularIntegralAux,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- The operator norm of `ρ(e)` is at most `∫ ‖e‖`. -/
theorem norm_rightRegularIntegral_le : ‖rightRegularIntegral e μ‖ ≤ ∫ g, ‖e g‖ ∂μ := by
  have h0 : 0 ≤ ∫ g, ‖e g‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  by_cases he : Integrable e μ
  · simp only [rightRegularIntegral, he, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ h0 (norm_rightRegularIntegralₗ_apply_le he)
  · simpa [rightRegularIntegral_of_not_integrable he] using h0

/-- `ρ(e)` only depends on the class of `e` modulo `μ`-null sets. -/
theorem rightRegularIntegral_congr_ae {e' : G → ℂ} (h : e =ᵐ[μ] e') :
    rightRegularIntegral e μ = rightRegularIntegral e' μ := by
  by_cases he : Integrable e μ
  · ext F x
    rw [rightRegularIntegral_apply he, rightRegularIntegral_apply (he.congr h)]
    exact integral_congr_ae (h.mono fun g hg => by simp only [hg])
  · rw [rightRegularIntegral_of_not_integrable he,
      rightRegularIntegral_of_not_integrable fun he' => he (he'.congr h.symm)]

variable (μ) in
/-- `ρ(0) = 0`. -/
@[simp]
theorem rightRegularIntegral_zero : rightRegularIntegral (0 : G → ℂ) μ = 0 := by
  ext F x
  simp [rightRegularIntegral_apply (integrable_zero G ℂ μ)]

/-- `ρ(e + e') = ρ(e) + ρ(e')` for integrable `e` and `e'`. -/
theorem rightRegularIntegral_add {e' : G → ℂ} (he : Integrable e μ) (he' : Integrable e' μ) :
    rightRegularIntegral (e + e') μ = rightRegularIntegral e μ + rightRegularIntegral e' μ := by
  ext F x
  simp [rightRegularIntegral_apply (he.add he'), rightRegularIntegral_apply he,
    rightRegularIntegral_apply he', add_mul,
    integral_add (integrable_mul_apply_mul he F x) (integrable_mul_apply_mul he' F x)]

variable (e μ) in
/-- `ρ(c • e) = c • ρ(e)`. -/
@[simp]
theorem rightRegularIntegral_smul (c : ℂ) :
    rightRegularIntegral (c • e) μ = c • rightRegularIntegral e μ := by
  by_cases he : Integrable e μ
  · ext F x
    simp [rightRegularIntegral_apply (he.smul c), rightRegularIntegral_apply he, mul_assoc,
      integral_const_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · ext F x
    simp
  · ext F x
    simp [rightRegularIntegral_of_not_integrable he,
      rightRegularIntegral_of_not_integrable ((integrable_smul_iff hc e).not.2 he)]

variable (e μ) in
/-- `ρ(-e) = -ρ(e)`. -/
@[simp]
theorem rightRegularIntegral_neg : rightRegularIntegral (-e) μ = -rightRegularIntegral e μ := by
  by_cases he : Integrable e μ
  · ext F x
    simp [rightRegularIntegral_apply he.neg, rightRegularIntegral_apply he, integral_neg]
  · rw [rightRegularIntegral_of_not_integrable he, neg_zero,
      rightRegularIntegral_of_not_integrable (integrable_neg_iff.not.2 he)]

/-- `ρ(e - e') = ρ(e) - ρ(e')` for integrable `e` and `e'`. -/
theorem rightRegularIntegral_sub {e' : G → ℂ} (he : Integrable e μ) (he' : Integrable e' μ) :
    rightRegularIntegral (e - e') μ = rightRegularIntegral e μ - rightRegularIntegral e' μ := by
  rw [sub_eq_add_neg, rightRegularIntegral_add he he'.neg, rightRegularIntegral_neg,
    sub_eq_add_neg]

/-- `ρ(e)` commutes with left translations. -/
@[simp]
theorem rightRegularIntegral_compContinuous_mulLeft (F : G →ᵇ ℂ) (r : G) :
    rightRegularIntegral e μ (F.compContinuous (ContinuousMap.mulLeft r)) =
      (rightRegularIntegral e μ F).compContinuous (ContinuousMap.mulLeft r) := by
  by_cases he : Integrable e μ
  · ext x
    simp [rightRegularIntegral_apply he, mul_assoc]
  · simp [rightRegularIntegral_of_not_integrable he]

end Semigroup

/-- **Strong measurability of right-regular convolution without σ-finiteness.** For a measurable
multiplication on `G`, a `μ`-integrable scalar function `e : G → 𝕜`, and a strongly measurable
`F : G → E`, `y ↦ ∫ a, e a • F (y * a) ∂μ` is strongly measurable (restricting `μ` to the σ-finite
support `AEFinStronglyMeasurable.sigmaFiniteSet` of `e`). -/
theorem stronglyMeasurable_integral_smul_apply_mul [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    {𝕜 E : Type*} [NormedAddCommGroup 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SMulWithZero 𝕜 E] [ContinuousSMul 𝕜 E] {μ : Measure G} {e : G → 𝕜} {F : G → E}
    (he : Integrable e μ) (hF : StronglyMeasurable F) :
    StronglyMeasurable fun y => ∫ a, e a • F (y * a) ∂μ := by
  let t := he.aefinStronglyMeasurable.sigmaFiniteSet
  have : SigmaFinite (μ.restrict t) := he.aefinStronglyMeasurable.sigmaFinite_restrict
  let e₀ := he.aestronglyMeasurable.mk e
  have heq (y : G) : ∫ a, e a • F (y * a) ∂μ = ∫ a in t, e₀ a • F (y * a) ∂μ := by
    have hzero : ∀ᵐ a ∂μ, a ∉ t → e a • F (y * a) = 0 := by
      filter_upwards [(ae_restrict_iff' he.aefinStronglyMeasurable.measurableSet.compl).mp
        he.aefinStronglyMeasurable.ae_eq_zero_compl] with a ha hat
      simp [ha hat]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
    exact integral_congr_ae (ae_restrict_of_ae (he.aestronglyMeasurable.ae_eq_mk.mono
      fun a ha => by simp only [e₀, ha]))
  simp_rw [heq]
  exact StronglyMeasurable.integral_prod_right' (f := fun p : G × G => e₀ p.2 • F (p.1 * p.2))
    ((he.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).smul
      (hF.comp_measurable measurable_mul))

section Group

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {e : G → ℂ} {μ : Measure G}
  [μ.IsMulLeftInvariant]

/-- Right translation of `ρ(e) F` is left translation of `e`:
`(ρ(e) F)(x * b) = ∫ g, e (b⁻¹ * g) * F (x * g) ∂μ`. -/
theorem rightRegularIntegral_apply_mul (he : Integrable e μ) (F : G →ᵇ ℂ) (x b : G) :
    rightRegularIntegral e μ F (x * b) = ∫ g, e (b⁻¹ * g) * F (x * g) ∂μ := by
  rw [rightRegularIntegral_apply he,
    ← integral_mul_left_eq_self (fun g => e (b⁻¹ * g) * F (x * g)) b]
  simp [mul_assoc]

omit [FirstCountableTopology G] in
/-- **Right-regular convolution with an integrable kernel is continuous.** For an integrable
`e : G → 𝕜` and an essentially bounded `F : G → E` (`MemLp F ∞ μ`),
`g ↦ ∫ t, e t • F (g * t) ∂μ` is continuous: `∫ t, e t • F (g * t) ∂μ = ∫ u, e (g⁻¹ * u) • F u ∂μ`
pairs a left translate of `e` in `L¹` with `F` in `L^∞`, and translation is continuous in
`L¹(μ)`. -/
theorem continuous_integral_smul_apply_mul [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {e : G → 𝕜} {F : G → E}
    (he : Integrable e μ) (hF : MemLp F ∞ μ) :
    Continuous fun g => ∫ t, e t • F (g * t) ∂μ := by
  have hF_eq : (fun g => ∫ t, e t • F (g * t) ∂μ) =
      fun g => ∫ u, (Lp.leftTranslation μ 1 𝕜 g (he.toL1 e)) u • F u ∂μ := by
    ext g
    rw [← integral_mul_left_eq_self (fun t => e t • F (g * t)) g⁻¹]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) g (he.toL1 e),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae he.coeFn_toL1] with u hu₁ hu₂
    rw [mul_inv_cancel_left, hu₁, hu₂]
  rw [hF_eq]
  exact hF.lipschitzWith_integral_L1_smul.continuous.comp
    (Lp.continuous_leftTranslation_apply (𝕜 := 𝕜) ENNReal.one_ne_top (he.toL1 e))

omit [FirstCountableTopology G] in
open Pointwise in
/-- **Convolution of a continuous function of compact support with a locally integrable function is
continuous.** For `e` continuous of compact support and `F` locally integrable, the function
`g ↦ ∫ t, e t • F (g * t) ∂μ` is continuous. -/
theorem continuous_integral_smul_apply_mul_of_hasCompactSupport [LocallyCompactSpace G]
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] {e : G → 𝕜} {F : G → E} (he : Continuous e) (hes : HasCompactSupport e)
    (hF : LocallyIntegrable F μ) : Continuous fun g ↦ ∫ t, e t • F (g * t) ∂μ := by
  have h (g : G) : ∫ t, e t • F (g * t) ∂μ = ∫ t, e (g⁻¹ * t) • F t ∂μ := by
    simpa using integral_mul_left_eq_self (μ := μ) (fun t ↦ e (g⁻¹ * t) • F t) g
  simp only [h]
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  -- For `g` in a compact neighbourhood `K` of `a`, the integrand vanishes outside `K * tsupport e`.
  obtain ⟨K, hK, ha⟩ := exists_compact_mem_nhds a
  have hKe := hK.mul hes.isCompact
  have hcont : ContinuousOn (fun g t ↦ e (g⁻¹ * t)).uncurry (K ×ˢ Set.univ) :=
    (he.comp (by fun_prop : Continuous fun p : G × G ↦ p.1⁻¹ * p.2)).continuousOn
  have := continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (ContinuousLinearMap.lsmul 𝕜 𝕜 (E := E)).flip hKe hcont (fun g t hg ht ↦ by
      by_contra h0
      exact ht ⟨g, hg, g⁻¹ * t, subset_tsupport e h0, by simp⟩) (hF.integrableOn_isCompact hKe)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at this
  exact this.continuousAt ha

omit [FirstCountableTopology G] in
open Pointwise Topology in
/-- **Convolutions with one integrable kernel of compact support are equicontinuous.** Let `e` be
integrable with compact support, and let the functions `F i` be almost everywhere strongly
measurable and uniformly bounded on every compact set. Then the functions
`g ↦ ∫ t, e t • F i (g * t) ∂μ` are equicontinuous. -/
theorem equicontinuous_integral_smul_apply_mul [LocallyCompactSpace G] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {ι 𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {e : G → 𝕜} {F : ι → G → E}
    (he : Integrable e μ) (hes : HasCompactSupport e) (hFm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hF : ∀ S : Set G, IsCompact S → ∃ M : ℝ, ∀ i, ∀ x ∈ S, ‖F i x‖ ≤ M) :
    Equicontinuous fun i g => ∫ t, e t • F i (g * t) ∂μ := by
  intro a
  -- For `g` in a compact neighbourhood `U` of `a`, only the values of `F i` on one compact set `C`
  -- enter.
  obtain ⟨U, hU, haU⟩ := exists_compact_mem_nhds a
  let C := closure (U * tsupport e)
  obtain ⟨M, hM⟩ := hF C (hU.mul hes).closure
  let F' (i : ι) : G → E := C.indicator (F i)
  have hF' (i : ι) (x : G) : ‖F' i x‖ ≤ max M 0 := by
    by_cases hx : x ∈ C
    · simpa [F', hx] using Or.inl (hM i x hx)
    · simp [F', hx]
  have hF'm (i : ι) : AEStronglyMeasurable (F' i) μ :=
    (hFm i).indicator isClosed_closure.measurableSet
  have hint (g : G) : Integrable (fun u => e (g⁻¹ * u)) μ :=
    he.comp_mul_left g⁻¹
  have hint' (i : ι) (g : G) : Integrable (fun u => e (g⁻¹ * u) • F' i u) μ :=
    (hint g).smul_bdd _ (hF'm i) (.of_forall (hF' i))
  have heq (i : ι) {g : G} (hg : g ∈ U) :
      ∫ t, e t • F i (g * t) ∂μ = ∫ u, e (g⁻¹ * u) • F' i u ∂μ := by
    rw [← integral_mul_left_eq_self (fun u => e (g⁻¹ * u) • F' i u) g]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ tsupport e
    · simp [F', C, subset_closure (Set.mul_mem_mul hg ht)]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  -- The left translates of `e` depend continuously on `g` in `L¹`.
  have hL : Tendsto (fun g => (∫ u, ‖e (g⁻¹ * u) - e (a⁻¹ * u)‖ ∂μ) * max M 0) (𝓝 a) (𝓝 0) := by
    have h := (hint a).tendsto_integral_norm_comp_inv_mul_sub.comp
      (show Tendsto (fun g => g * a⁻¹) (𝓝 a) (𝓝 1) by
        simpa using (continuous_mul_const a⁻¹).tendsto a)
    simpa [Function.comp_def, mul_assoc] using h.mul_const (max M 0)
  refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
  filter_upwards [hL.eventually_lt_const hε, haU] with g hg hgU i
  rw [dist_comm, dist_eq_norm, heq i hgU, heq i (mem_of_mem_nhds haU),
    ← integral_sub (hint' i g) (hint' i a)]
  refine (norm_integral_le_of_norm_le (((hint g).sub (hint a)).norm.mul_const (max M 0))
    (.of_forall fun u => ?_)).trans_lt (by simpa only [Pi.sub_apply, integral_mul_const] using hg)
  rw [← sub_smul]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hF' i u) (norm_nonneg _))

open scoped Pointwise in
omit [FirstCountableTopology G] in
/-- **Right-regular convolution of a locally integrable function is continuous.** For a
left-invariant measure `μ`, a continuous `e : G → 𝕜` of compact support and a locally integrable
`F : G → E`, the function `g ↦ ∫ t, e t • F (g * t) ∂μ` is continuous. -/
theorem continuous_integral_smul_apply_mul_of_hasCompactSupport {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {e : G → 𝕜}
    {F : G → E} (he : Continuous e) (hec : HasCompactSupport e) (hF : LocallyIntegrable F μ) :
    Continuous fun g => ∫ t, e t • F (g * t) ∂μ := by
  obtain rfl | _ := hec.eq_zero_or_locallyCompactSpace_of_group he
  · simp [continuous_const]
  -- After `t ↦ g⁻¹ t` the variable `g` occurs only in the continuous factor.
  have h (g : G) : ∫ t, e t • F (g * t) ∂μ = ∫ t, e (g⁻¹ * t) • F t ∂μ := by
    simpa only [inv_mul_cancel_left] using
      integral_mul_left_eq_self (μ := μ) (fun t => e (g⁻¹ * t) • F t) g
  simp_rw [h]
  -- Scalars act by bounded real linear maps, which depend continuously on the scalar.
  let L (c : 𝕜) : E →L[ℝ] E :=
    (DistribSMul.toAddMonoidHom E c).toRealLinearMap (continuous_const_smul c)
  have hLx (c : 𝕜) (x : E) : L c x = c • x :=
    congrFun (AddMonoidHom.coe_toRealLinearMap _ _) x
  have hL : Continuous L := (LipschitzWith.of_dist_le_mul (K := 1) fun c d => by
    rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    simpa [hLx, sub_smul] using norm_smul_le (c - d) x).continuous
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨C, hC, hgC⟩ := exists_compact_mem_nhds g₀
  have hK : IsCompact (C * tsupport e) := hC.mul hec
  have hcont : Continuous fun p : G × G => L (e (p.1⁻¹ * p.2)) := by fun_prop
  exact (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).flip hK (f := fun g t => L (e (g⁻¹ * t)))
    hcont.continuousOn
    (fun g t hg ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => ht ⟨g, hg, _, h', mul_inv_cancel_left g t⟩]
      ext; simp [hLx])
    (hF.integrableOn_isCompact hK)).continuousAt hgC

variable [MeasurableMul₂ G] [SFinite μ]

omit [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [BorelSpace G] in
/-- **Iterated integration against `e` and `e'` is integration against their convolution**: for
integrable `e`, `e'` and an essentially bounded `f`,
`∫ g, e g * ∫ h, e' h * f (g * h) ∂μ ∂μ = ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * f h ∂μ`. -/
theorem integral_mul_integral_mul_apply_mul [MeasurableInv G] {e' : G → ℂ} (he : Integrable e μ)
    (he' : Integrable e' μ) {f : G → ℂ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∫ g, e g * ∫ h, e' h * f (g * h) ∂μ ∂μ = ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * f h ∂μ := by
  have key (g : G) : ∫ h, e' h * f (g * h) ∂μ = ∫ h, e' (g⁻¹ * h) * f h ∂μ := by
    rw [← integral_mul_left_eq_self (fun h => e' (g⁻¹ * h) * f h) g]
    simp
  simp_rw [key, ← integral_const_mul, ← mul_assoc]
  exact integral_integral_mul_comp_inv_mul_swap he he' hf hC

/-- **Composition is convolution**: `ρ(e) (ρ(e') F)` is integration against the convolution
`h ↦ ∫ g, e g * e' (g⁻¹ * h) ∂μ` of `e` and `e'`. -/
theorem rightRegularIntegral_rightRegularIntegral_apply {e' : G → ℂ} (he : Integrable e μ)
    (he' : Integrable e' μ) (F : G →ᵇ ℂ) (x : G) :
    rightRegularIntegral e μ (rightRegularIntegral e' μ F) x =
      ∫ h, (∫ g, e g * e' (g⁻¹ * h) ∂μ) * F (x * h) ∂μ := by
  simp_rw [rightRegularIntegral_apply he, rightRegularIntegral_apply he', mul_assoc]
  exact integral_mul_integral_mul_apply_mul he he'
    (F.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (.of_forall fun _ => F.norm_coe_le_norm _)

/-- **`ρ(e)` is idempotent when `e` is idempotent for convolution almost everywhere**,
`∫ z, e z * e (z⁻¹ * y) ∂μ = e y` for almost every `y`. -/
theorem isIdempotentElem_rightRegularIntegral
    (he_idem : (fun y => ∫ z, e z * e (z⁻¹ * y) ∂μ) =ᵐ[μ] e) :
    IsIdempotentElem (rightRegularIntegral e μ) := by
  by_cases he : Integrable e μ
  · ext F x
    rw [mul_apply_eq_comp, rightRegularIntegral_rightRegularIntegral_apply he he,
      rightRegularIntegral_apply he]
    refine integral_congr_ae ?_
    filter_upwards [he_idem] with h hh
    rw [hh]
  · rw [rightRegularIntegral_of_not_integrable he]
    exact IsIdempotentElem.zero

end Group

end TauCeti
