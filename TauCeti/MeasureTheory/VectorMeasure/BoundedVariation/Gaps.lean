/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
import TauCeti.MeasureTheory.VectorMeasure.DistributionFunction
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim

/-!
# Stieltjes vector measures on linear orders with gaps

Mathlib associates to a function `f : α → E` of bounded variation, with values in a complete normed
group, the vector measure `BoundedVariationOn.vectorMeasure`, which is only constructed when `α` is
densely ordered. This file constructs it on every linear order `α` with compact closed intervals, a
second-countable order topology and its Borel σ-algebra, for instance on `ℕ`, a finite chain,
`ℝ≥0` or a closed interval of `ℝ`. This is the measure against which paths of finite variation are
integrated when discrete and continuous time are treated together.

The measure gives mass `f.rightLim b - f.rightLim a` to `(a, b]`. When `b` covers `a`, this is the
mass of `{b}`: on `ℕ`, the mass of `{n + 1}` is `f (n + 1) - f n`, whereas the formula
`f.rightLim b - f.leftLim b` valid in a dense order would give `0`. Similarly, the variation of the
measure on `(a, b]` is the variation of `f.rightLim` on the closed interval `[a, b]`, and not on
`(a, b]`: on `ℕ`, the interval `(n, n + 1]` is a single point.

## Main definitions and results

* `BoundedVariationOn.stieltjesMeasure`: the Stieltjes vector measure of a function of bounded
  variation.
* `BoundedVariationOn.stieltjesMeasure_Ioc`: the mass of `(a, b]`.
* `BoundedVariationOn.stieltjesMeasure_singleton_of_isBot`,
  `BoundedVariationOn.stieltjesMeasure_singleton_of_covBy`,
  `BoundedVariationOn.stieltjesMeasure_singleton_of_forall_not_covBy`: the mass of a point which is
  a bottom element, which has a predecessor, or which has none.
* `BoundedVariationOn.stieltjesMeasure_Icc_of_forall_not_covBy`: the mass of `[a, b]` when `a` has
  no predecessor.
* `BoundedVariationOn.eq_stieltjesMeasure_of_apply_Ioc`: the Stieltjes vector measure is the only
  vector measure with these masses on the intervals `(a, b]` and on a bottom element.
* `BoundedVariationOn.stieltjesMeasure_add`, `BoundedVariationOn.stieltjesMeasure_neg`,
  `BoundedVariationOn.stieltjesMeasure_const_smul`, `BoundedVariationOn.stieltjesMeasure_const`:
  linearity of the measure in the function.
* `BoundedVariationOn.stieltjesMeasure_sub`: the Stieltjes vector measure of a difference is the
  difference of the measures.
* `BoundedVariationOn.stieltjesMeasure_addMonoidHom_comp`: composing `f` with a continuous additive
  map pushes forward the values of the measure.
* `BoundedVariationOn.variation_stieltjesMeasure_Ioc`: the variation of the measure on `(a, b]`.
* `BoundedVariationOn.variation_stieltjesMeasure_singleton_eq_zero`,
  `BoundedVariationOn.nullSingletonClass_variation_stieltjesMeasure`: conditions under which the
  variation of the measure has no atom at a point, or no atoms.
* `BoundedVariationOn.variation_stieltjesMeasure_restrict_compl_botSet`: away from a bottom
  element, the variation of the measure is the Stieltjes measure of the cumulative variation of
  `f.rightLim`.
* `BoundedVariationOn.stieltjesMeasure_Ioc_of_isRightContinuous`,
  `BoundedVariationOn.variation_stieltjesMeasure_Ioc_of_isRightContinuous`: for a right-continuous
  `f`, the mass of `(a, b]` is `f b - f a` and its variation is that of `f` on `[a, b]`.
* `BoundedVariationOn.restrict_Ioc_stieltjesMeasure_of_eq_comp_min`: the measure of a stopped
  right-continuous function.
* `BoundedVariationOn.stieltjesMeasure_eq_vectorMeasure`: in a dense order, the measure is
  Mathlib's `BoundedVariationOn.vectorMeasure`.
* `BoundedVariationOn.variation_stieltjesMeasure_Ioc_le_eVariationOn`: the variation of the measure
  on `(a, b]` is at most the variation of `f` on `[a, b]`, if `f` is right-continuous at `b`.
* `BoundedVariationOn.tendsto_setIntegral_stieltjesMeasure_of_tendsto_eVariationOn`: convergence of
  the integrals of a bounded function when the integrators converge in variation.

## Implementation

As in Mathlib, the additive content `(a, b] ↦ f.rightLim b - f.rightLim a` is dominated by the
Stieltjes measure of the cumulative variation of `f.rightLim`, so it extends to a vector measure,
to which a Dirac mass is added at a bottom element. The dominating measure is
`TauCeti.stieltjesMeasureOfMono`, which does not need density.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/VectorMeasure.lean` by Rémy Degenne, declarations
`exists_vectorMeasure_le_measureAux`, `stieltjesMeasure`, `stieltjesMeasure_Ioc`, the lemmas
`stieltjesMeasure_singleton_*`, `variation_stieltjesMeasure_Ioc`,
`variation_stieltjesMeasure_restrict_compl_botSet` and `stieltjesMeasure_eq_vectorMeasure`. The
construction there follows Mathlib's `Mathlib/MeasureTheory/VectorMeasure/BoundedVariation.lean`
(Copyright (c) 2026 Sébastien Gouëzel, author Sébastien Gouëzel, Apache 2.0). That this
construction does not need density is due to Rémy Degenne, who removed the assumption from Mathlib's
file in commit `e8b8be42accc1531903ec603f41f6e39dce12083` of the branch `RD_stieltjesGaps` of his
Mathlib fork (https://github.com/RemyDegenne/mathlib4), Apache 2.0, Copyright (c) 2026 Rémy Degenne.

The convergence of the integrals when the integrators converge in variation is adapted from the same
commit of brownian-motion, file `BrownianMotion/Ito/SecondOrder.lean`, declaration
`tendsto_stieltjesIntegral_of_tendsto_eVariationOn`.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace BoundedVariationOn

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  {E : Type*} [NormedAddCommGroup E] {f : α → E} {a b : α}

variable [CompleteSpace E] [SecondCountableTopology α] [mα : MeasurableSpace α] [BorelSpace α]

/-- The Stieltjes measure of the cumulative variation of `f.rightLim`, as the measure of Mathlib's
Stieltjes function `BoundedVariationOn.stieltjesFunctionRightLim`. -/
private lemma stieltjesMeasureOfMono_variationOnFromTo_eq (hf : BoundedVariationOn f univ)
    (x₀ : α) :
    stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) =
      (hf.stieltjesFunctionRightLim x₀).toMeasure := by
  rw [← hf.stieltjesFunctionRightLim_apply, StieltjesFunction.stieltjesMeasureOfMono_eq]

variable [CompactIccSpace α]

/-- The Stieltjes measure of the cumulative variation of `f.rightLim` is finite. -/
private lemma isFiniteMeasure_stieltjesMeasureOfMono_variationOnFromTo
    (hf : BoundedVariationOn f univ) (x₀ : α) :
    IsFiniteMeasure (stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀)) := by
  rw [hf.stieltjesMeasureOfMono_variationOnFromTo_eq x₀]
  exact StieltjesFunction.isFiniteMeasure_toMeasure_of_forall_abs_le _
    fun _ ↦ variationOnFromTo.abs_le_eVariationOn hf.rightLim

/-- The Stieltjes measure of the cumulative variation of `f.rightLim` gives to `(a, b]` the
variation of `f.rightLim` on `[a, b]`. -/
private lemma stieltjesMeasureOfMono_variationOnFromTo_Ioc (hf : BoundedVariationOn f univ)
    (x₀ a b : α) :
    stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) (Ioc a b) =
      eVariationOn f.rightLim (Icc a b) := by
  have hf' := hf.rightLim.locallyBoundedVariationOn
  rw [hf'.stieltjesMeasureOfMono_variationOnFromTo_Ioc
      (isRightContinuous_iff_continuousWithinAt_Ici.2 fun _ ↦ hf.continuousWithinAt_rightLim),
    hf'.ofReal_variationOnFromTo_sub (mem_univ _) (mem_univ _) (mem_univ _), univ_inter]

/-- There is a vector measure giving mass `f.rightLim b - f.rightLim a` to `(a, b]` and no mass to a
bottom element, dominated by the Stieltjes measure of the cumulative variation of `f.rightLim`. -/
private lemma exists_vectorMeasure_le_stieltjesMeasureOfMono (hf : BoundedVariationOn f univ)
    (x₀ : α) :
    ∃ m : VectorMeasure α E, (∀ a b, a ≤ b → m (Ioc a b) = f.rightLim b - f.rightLim a) ∧
      m botSet = 0 ∧
      ∀ s, ‖m s‖ₑ ≤ stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) s := by
  have : Nonempty α := ⟨x₀⟩
  have := hf.isFiniteMeasure_stieltjesMeasureOfMono_variationOnFromTo x₀
  have hle : ∀ s ∈ {s | ∃ a b, a ≤ b ∧ s = Ioc a b}, ‖AddContent.onIoc f.rightLim s‖ₑ ≤
      stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) s := by
    rintro s ⟨a, b, hab, rfl⟩
    rw [AddContent.onIoc_apply hab, hf.stieltjesMeasureOfMono_variationOnFromTo_Ioc x₀ a b,
      ← eDist_eq_eNorm_sub]
    exact eVariationOn.edist_le _ (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  have hgen : mα = MeasurableSpace.generateFrom {s | ∃ a b, a ≤ b ∧ s = Ioc a b} := by
    rw [BorelSpace.measurable_eq (X := α), borel_eq_generateFrom_Ioc_le α]
    congr! 7 with s a b
    exact and_congr_right fun _ ↦ eq_comm
  obtain ⟨m, hm, hm_le⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
      IsSetSemiring.Ioc hle hgen
  refine ⟨m, fun a b hab ↦ ?_, ?_, hm_le⟩
  · rw [hm _ ⟨a, b, hab, rfl⟩, AddContent.onIoc_apply hab]
  · exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((hm_le _).trans (by simp)))

/-- Existence of the Stieltjes vector measure of `f`, with a bound on its variation. -/
private lemma exists_stieltjesMeasure (hf : BoundedVariationOn f univ) :
    ∃ m : VectorMeasure α E, (∀ a b, a ≤ b → m (Ioc a b) = f.rightLim b - f.rightLim a) ∧
      (∀ a, IsBot a → m {a} = f.rightLim a - f a) ∧ IsFiniteMeasure m.variation ∧
      ∀ a b, m.variation (Ioc a b) ≤ eVariationOn f.rightLim (Icc a b) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun a ↦ (hα.false a).elim, fun a ↦ (hα.false a).elim,
      by rw [VectorMeasure.variation_zero]; infer_instance, fun a ↦ (hα.false a).elim⟩
  have := hf.isFiniteMeasure_stieltjesMeasureOfMono_variationOnFromTo x₀
  obtain ⟨m, hm, hm_bot, hm_le⟩ := hf.exists_vectorMeasure_le_stieltjesMeasureOfMono x₀
  have hvar : m.variation ≤ stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) :=
    VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ hm_le s
  have : IsFiniteMeasure m.variation := isFiniteMeasure_of_le _ hvar
  have hvar_Ioc (a b : α) : m.variation (Ioc a b) ≤ eVariationOn f.rightLim (Icc a b) :=
    (hvar _).trans_eq (hf.stieltjesMeasureOfMono_variationOnFromTo_Ioc x₀ a b)
  by_cases h : ∃ x : α, IsBot x
  · obtain ⟨x, hx⟩ := h
    have hx_notMem (a b : α) : x ∉ Ioc a b := fun h ↦ (hx a).not_gt h.1
    -- add the mass of the bottom element `x`
    refine ⟨m + VectorMeasure.dirac x (f.rightLim x - f x), fun a b hab ↦ ?_, fun a ha ↦ ?_,
      isFiniteMeasure_of_le _ (VectorMeasure.variation_add_le), fun a b ↦ ?_⟩
    · rw [add_apply, hm a b hab,
        VectorMeasure.dirac_apply_of_notMem (hx_notMem a b), add_zero]
    · obtain rfl : a = x := subsingleton_isBot α ha hx
      rw [add_apply, ← botSet_eq_singleton_of_isBot ha, hm_bot, zero_add,
        VectorMeasure.dirac_apply_of_mem measurableSet_botSet ha]
    · refine (VectorMeasure.variation_add_le _).trans ?_
      simpa [VectorMeasure.variation_dirac, hx_notMem a b] using hvar_Ioc a b
  · exact ⟨m, hm, fun a ha ↦ (h ⟨a, ha⟩).elim, this, hvar_Ioc⟩

/-- The Stieltjes vector measure of a function `f` of bounded variation. It gives mass
`f.rightLim b - f.rightLim a` to the interval `(a, b]` and mass `f.rightLim a - f a` to a bottom
element `a`. The order need not be dense; in a dense order this is Mathlib's
`BoundedVariationOn.vectorMeasure`, see `BoundedVariationOn.stieltjesMeasure_eq_vectorMeasure`. -/
noncomputable def stieltjesMeasure (hf : BoundedVariationOn f univ) : VectorMeasure α E :=
  hf.exists_stieltjesMeasure.choose

/-- The Stieltjes vector measure of `f` gives mass `f.rightLim b - f.rightLim a` to `(a, b]`. -/
@[simp]
theorem stieltjesMeasure_Ioc (hf : BoundedVariationOn f univ) (hab : a ≤ b) :
    hf.stieltjesMeasure (Ioc a b) = f.rightLim b - f.rightLim a :=
  hf.exists_stieltjesMeasure.choose_spec.1 a b hab

/-- The Stieltjes vector measure of `f` gives mass `f.rightLim a - f a` to a bottom element `a`. In
particular it does not charge `a` when `f` is right-continuous at `a`. -/
@[simp]
theorem stieltjesMeasure_singleton_of_isBot (hf : BoundedVariationOn f univ) (ha : IsBot a) :
    hf.stieltjesMeasure {a} = f.rightLim a - f a :=
  hf.exists_stieltjesMeasure.choose_spec.2.1 a ha

/-- The Stieltjes vector measure of `f` gives mass `f.rightLim b - f.rightLim a` to a point `b`
with a predecessor `a`. -/
theorem stieltjesMeasure_singleton_of_covBy (hf : BoundedVariationOn f univ) (hab : a ⋖ b) :
    hf.stieltjesMeasure {b} = f.rightLim b - f.rightLim a := by
  rw [← hab.Ioc_eq, hf.stieltjesMeasure_Ioc hab.le]

/-- The Stieltjes vector measure of `f` gives mass `f.rightLim a - f.leftLim a` to a point `a` which
has no predecessor. At a bottom element, `f.leftLim a` is `f a`. -/
theorem stieltjesMeasure_singleton_of_forall_not_covBy (hf : BoundedVariationOn f univ)
    (ha' : ∀ b, ¬ b ⋖ a) : hf.stieltjesMeasure {a} = f.rightLim a - f.leftLim a := by
  by_cases ha : IsBot a
  · rw [hf.stieltjesMeasure_singleton_of_isBot ha, leftLim_eq_of_isBot ha]
  have : (𝓝[<] a).NeBot := neBot_iff.2 fun h ↦
    (nhdsLT_eq_bot_iff.1 h).elim ha fun ⟨b, hb⟩ ↦ ha' b hb
  refine tendsto_nhds_unique (hf.stieltjesMeasure.tendsto_apply_Ioc_nhdsLT a) ?_
  rw [← leftLim_rightLim (hf.tendsto_leftLim a)]
  refine ((hf.rightLim.tendsto_leftLim a).const_sub (f.rightLim a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (hf.stieltjesMeasure_Ioc (le_of_lt hx)).symm

/-- The Stieltjes vector measure of `f` gives mass `f.rightLim b - f.leftLim a` to `[a, b]` when `a`
has no predecessor. -/
theorem stieltjesMeasure_Icc_of_forall_not_covBy (hf : BoundedVariationOn f univ) (hab : a ≤ b)
    (ha : ∀ y, ¬ y ⋖ a) : hf.stieltjesMeasure (Icc a b) = f.rightLim b - f.leftLim a := by
  rw [← Ioc_union_left hab,
    VectorMeasure.of_union (by simp) measurableSet_Ioc (measurableSet_singleton a),
    hf.stieltjesMeasure_Ioc hab, hf.stieltjesMeasure_singleton_of_forall_not_covBy ha,
    sub_add_sub_cancel]

/-- A vector measure which gives mass `f.rightLim b - f.rightLim a` to each interval `(a, b]` and
mass `f.rightLim a - f a` to a bottom element `a`, if any, is the Stieltjes vector measure of
`f`. -/
theorem eq_stieltjesMeasure_of_apply_Ioc (hf : BoundedVariationOn f univ) {μ : VectorMeasure α E}
    (hμ : ∀ a b, a ≤ b → μ (Ioc a b) = f.rightLim b - f.rightLim a)
    (hbot : ∀ a, IsBot a → μ {a} = f.rightLim a - f a) : μ = hf.stieltjesMeasure := by
  refine VectorMeasure.ext_of_Ioc
    (fun a b hab ↦ (hμ a b hab).trans (hf.stieltjesMeasure_Ioc hab).symm) ?_
  rcases (botSet : Set α).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  · rw [botSet_eq_singleton_of_isBot ha, hbot a ha, hf.stieltjesMeasure_singleton_of_isBot ha]

/-- The Stieltjes vector measure is additive in the function. -/
theorem stieltjesMeasure_add {g : α → E} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) :
    (hf.add hg).stieltjesMeasure = hf.stieltjesMeasure + hg.stieltjesMeasure := by
  have h (a : α) : (f + g).rightLim a = f.rightLim a + g.rightLim a :=
    rightLim_add ⟨_, hf.tendsto_rightLim a⟩ ⟨_, hg.tendsto_rightLim a⟩
  refine ((hf.add hg).eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [add_apply, hf.stieltjesMeasure_Ioc hab, hg.stieltjesMeasure_Ioc hab, h, h]
    abel
  · rw [add_apply, hf.stieltjesMeasure_singleton_of_isBot ha,
      hg.stieltjesMeasure_singleton_of_isBot ha, h, Pi.add_apply]
    abel

/-- The Stieltjes vector measure of a scalar multiple of `f` is the multiple of the Stieltjes vector
measure of `f`. -/
theorem stieltjesMeasure_const_smul {𝕜 : Type*} [Semiring 𝕜] [DistribMulAction 𝕜 E]
    [ContinuousConstSMul 𝕜 E] {c : 𝕜} (hf : BoundedVariationOn f univ)
    (hcf : BoundedVariationOn (c • f) univ) :
    hcf.stieltjesMeasure = c • hf.stieltjesMeasure := by
  have h (a : α) : (c • f).rightLim a = c • f.rightLim a :=
    (continuous_const_smul c).continuousAt.rightLim_comp ⟨_, hf.tendsto_rightLim a⟩
  refine (hcf.eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [smul_apply, hf.stieltjesMeasure_Ioc hab, h, h, smul_sub]
  · rw [smul_apply, hf.stieltjesMeasure_singleton_of_isBot ha, h, Pi.smul_apply, smul_sub]

/-- The Stieltjes vector measure of `-f` is the opposite of the Stieltjes vector measure of `f`. -/
theorem stieltjesMeasure_neg (hf : BoundedVariationOn f univ) :
    hf.neg.stieltjesMeasure = -hf.stieltjesMeasure := by
  have hcf : BoundedVariationOn ((-1 : ℤ) • f) univ := by simpa using hf.neg
  simpa using hf.stieltjesMeasure_const_smul hcf

/-- The Stieltjes vector measure of a constant function is zero. -/
@[simp]
theorem stieltjesMeasure_const {c : E} (hc : BoundedVariationOn (fun _ : α ↦ c) univ) :
    hc.stieltjesMeasure = 0 := by
  have h : (fun _ : α ↦ c).rightLim = fun _ ↦ c := IsRightContinuous.const.rightLim_eq
  exact (hc.eq_stieltjesMeasure_of_apply_Ioc (fun _ _ _ ↦ by simp [h]) fun _ _ ↦ by simp [h]).symm

/-- The Stieltjes vector measure of a difference of functions of bounded variation is the difference
of their measures. No right continuity is needed. -/
theorem stieltjesMeasure_sub {g : α → E} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) :
    (hf.sub hg).stieltjesMeasure = hf.stieltjesMeasure - hg.stieltjesMeasure := by
  have hlim (x : α) : (f - g).rightLim x = f.rightLim x - g.rightLim x :=
    rightLim_sub ⟨_, hf.tendsto_rightLim x⟩ ⟨_, hg.tendsto_rightLim x⟩
  refine ((hf.sub hg).eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [sub_apply, hf.stieltjesMeasure_Ioc hab, hg.stieltjesMeasure_Ioc hab, hlim, hlim]
    abel
  · rw [sub_apply, hf.stieltjesMeasure_singleton_of_isBot ha,
      hg.stieltjesMeasure_singleton_of_isBot ha, hlim, Pi.sub_apply]
    abel

/-- The Stieltjes vector measure of `L ∘ f`, for a continuous additive map `L`, is the image by `L`
of that of `f`. No right continuity is needed. -/
theorem stieltjesMeasure_addMonoidHom_comp {E' : Type*} [NormedAddCommGroup E'] [CompleteSpace E']
    (hf : BoundedVariationOn f univ) (L : E →+ E') (hL : Continuous L)
    (hLf : BoundedVariationOn (fun a ↦ L (f a)) univ) :
    hLf.stieltjesMeasure = VectorMeasure.mapRange hf.stieltjesMeasure L hL := by
  have h (a : α) : (fun x ↦ L (f x)).rightLim a = L (f.rightLim a) :=
    hL.continuousAt.rightLim_comp ⟨_, hf.tendsto_rightLim a⟩
  refine (hLf.eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [VectorMeasure.mapRange_apply, hf.stieltjesMeasure_Ioc hab, map_sub, h, h]
  · rw [VectorMeasure.mapRange_apply, hf.stieltjesMeasure_singleton_of_isBot ha, map_sub, h]

/-- The variation of the Stieltjes vector measure of `f` is finite. -/
instance isFiniteMeasure_variation_stieltjesMeasure (hf : BoundedVariationOn f univ) :
    IsFiniteMeasure hf.stieltjesMeasure.variation :=
  hf.exists_stieltjesMeasure.choose_spec.2.2.1

/-- The variation of the Stieltjes vector measure of `f` on `(a, b]` is the variation of
`f.rightLim` on `[a, b]`. In a dense order this is also the variation of `f.rightLim` on `(a, b]`,
but not in general: on `ℕ`, the interval `(n, n + 1]` is a single point. -/
theorem variation_stieltjesMeasure_Ioc (hf : BoundedVariationOn f univ) :
    hf.stieltjesMeasure.variation (Ioc a b) = eVariationOn f.rightLim (Icc a b) :=
  le_antisymm (hf.exists_stieltjesMeasure.choose_spec.2.2.2 a b)
    (VectorMeasure.eVariationOn_Icc_le_variation_Ioc
      fun _ _ _ _ hxy ↦ hf.stieltjesMeasure_Ioc hxy)

/-- The variation of the Stieltjes vector measure of a BV function `f` does not charge `t` if
`f.leftLim t = f.rightLim t` when `t` has no predecessor, and `f.rightLim s = f.rightLim t` when
`s ⋖ t`. Away from a bottom element, this says that `f.rightLim` does not jump at `t`. At a bottom
element `t`, the first condition says that `f t = f.rightLim t`, which does not follow from the
absence of jumps of `f.rightLim`. -/
theorem variation_stieltjesMeasure_singleton_eq_zero (hf : BoundedVariationOn f univ) {t : α}
    (hleft : (∀ s, ¬ s ⋖ t) → f.leftLim t = f.rightLim t)
    (hcov : ∀ s, s ⋖ t → f.rightLim s = f.rightLim t) :
    hf.stieltjesMeasure.variation {t} = 0 := by
  rw [VectorMeasure.variation_apply_singleton, eNorm_eq_zero]
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    rw [hf.stieltjesMeasure_singleton_of_covBy hs, hcov s hs, sub_self]
  · push Not at h
    rw [hf.stieltjesMeasure_singleton_of_forall_not_covBy h, hleft h, sub_self]

/-- The variation of the Stieltjes vector measure of a BV function `f` has no atoms if `f.rightLim`
has no jumps, including across gaps, and `f` agrees with `f.rightLim` at a bottom element. -/
theorem nullSingletonClass_variation_stieltjesMeasure (hf : BoundedVariationOn f univ)
    (hleft : ∀ t, (∀ s, ¬ s ⋖ t) → f.leftLim t = f.rightLim t)
    (hcov : ∀ s t, s ⋖ t → f.rightLim s = f.rightLim t) :
    NullSingletonClass hf.stieltjesMeasure.variation :=
  ⟨fun t ↦ hf.variation_stieltjesMeasure_singleton_eq_zero (hleft t) fun s ↦ hcov s t⟩

/-- Away from a bottom element, the variation of the Stieltjes vector measure of `f` is the
Stieltjes measure of the cumulative variation of `f.rightLim`, computed from any base point `x₀`. -/
theorem variation_stieltjesMeasure_restrict_compl_botSet (hf : BoundedVariationOn f univ) (x₀ : α) :
    hf.stieltjesMeasure.variation.restrict botSetᶜ =
      stieltjesMeasureOfMono (variationOnFromTo f.rightLim univ x₀) := by
  rw [hf.stieltjesMeasureOfMono_variationOnFromTo_eq x₀]
  refine StieltjesFunction.eq_toMeasure_of_measure_Ioc _ (fun a b _ ↦ ?_) ?_
  · rw [Measure.restrict_apply measurableSet_Ioc, ← sdiff_eq, Ioc_sdiff_botSet,
      hf.variation_stieltjesMeasure_Ioc, ← hf.stieltjesMeasureOfMono_variationOnFromTo_Ioc x₀,
      hf.stieltjesMeasureOfMono_variationOnFromTo_eq x₀, StieltjesFunction.toMeasure_Ioc]
  · rw [Measure.restrict_apply measurableSet_botSet, inter_compl_self, measure_empty]

/-- In a dense order, the Stieltjes vector measure of `f` is Mathlib's
`BoundedVariationOn.vectorMeasure`. -/
theorem stieltjesMeasure_eq_vectorMeasure [DenselyOrdered α] (hf : BoundedVariationOn f univ) :
    hf.stieltjesMeasure = hf.vectorMeasure :=
  (hf.eq_stieltjesMeasure_of_apply_Ioc (fun _ _ hab ↦ hf.vectorMeasure_Ioc hab)
    fun a ha ↦ by rw [hf.vectorMeasure_singleton, leftLim_eq_of_isBot ha]).symm

/-- The variation on `(a, b]` of the Stieltjes vector measure of a function of bounded variation
which is right-continuous at `b` is at most the variation of the function on `[a, b]`. On an order
with gaps, the variation of the function on `(a, b]` is not a bound. -/
theorem variation_stieltjesMeasure_Ioc_le_eVariationOn (hf : BoundedVariationOn f univ)
    (hb : ContinuousWithinAt f (Ici b) b) :
    hf.stieltjesMeasure.variation (Ioc a b) ≤ eVariationOn f (Icc a b) :=
  hf.variation_stieltjesMeasure_Ioc.trans_le (eVariationOn.rightLim_Icc_le hb)

/-- **Stieltjes integrals against integrators converging in variation**, on an order which may have
gaps. Let `h i` and `g` have bounded variation, with `h i - g` eventually right-continuous at `b`,
and let `v` be bounded on `(a, b]` and integrable there against `g` and eventually against `h i`. If
the variation of `h i - g` on `[a, b]` tends to `0`, then the Stieltjes integrals of `v` on `(a, b]`
against `h i` converge to its integral against `g`. In a dense order, the variation on `(a, b]`
suffices, see `BoundedVariationOn.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn`. -/
theorem tendsto_setIntegral_stieltjesMeasure_of_tendsto_eVariationOn [NormedSpace ℝ E]
    {ι H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {h : ι → α → E} {g : α → E}
    {v : α → H} {C : ℝ} (hg : BoundedVariationOn g univ)
    (hh : ∀ i, BoundedVariationOn (h i) univ)
    (hb : ∀ᶠ i in l, ContinuousWithinAt (h i - g) (Ici b) b)
    (hC : ∀ x ∈ Ioc a b, ‖v x‖ ≤ C) (hvg : hg.stieltjesMeasure.IntegrableOn v (Ioc a b))
    (hvh : ∀ᶠ i in l, (hh i).stieltjesMeasure.IntegrableOn v (Ioc a b))
    (hlim : Tendsto (fun i ↦ eVariationOn (h i - g) (Icc a b)) l (𝓝 0))
    (B : H →L[ℝ] E →L[ℝ] G) :
    Tendsto (fun i ↦ ∫ᵛ x in Ioc a b, v x ∂[B; (hh i).stieltjesMeasure]) l
      (𝓝 (∫ᵛ x in Ioc a b, v x ∂[B; hg.stieltjesMeasure])) := by
  refine VectorMeasure.tendsto_setIntegral_of_tendsto_variation_sub B hC hvg hvh
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [hb] with i hi
  rw [← stieltjesMeasure_sub]
  exact ((hh i).sub hg).variation_stieltjesMeasure_Ioc_le_eVariationOn hi

section IsRightContinuous

variable {g : α → E} {c : α}

/-- The Stieltjes vector measure of a right-continuous function `f` gives mass `f b - f a` to
`(a, b]`. -/
theorem stieltjesMeasure_Ioc_of_isRightContinuous (hf : BoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hab : a ≤ b) : hf.stieltjesMeasure (Ioc a b) = f b - f a := by
  rw [hf.stieltjesMeasure_Ioc hab, hf_rc.rightLim_eq]

/-- The variation of the Stieltjes vector measure of a right-continuous function `f` on `(a, b]` is
the variation of `f` on `[a, b]`. -/
theorem variation_stieltjesMeasure_Ioc_of_isRightContinuous (hf : BoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    hf.stieltjesMeasure.variation (Ioc a b) = eVariationOn f (Icc a b) := by
  rw [hf.variation_stieltjesMeasure_Ioc, hf_rc.rightLim_eq]

/-- Let `f` be right-continuous, and let `g x = f (min x c)` be the function `f` stopped at `c`. On
`(a, b]`, the Stieltjes vector measure of `g` is that of `f` restricted to `(a, min b c]`. -/
theorem restrict_Ioc_stieltjesMeasure_of_eq_comp_min (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) (hf_rc : IsRightContinuous f) (h : ∀ x, g x = f (min x c)) :
    hg.stieltjesMeasure.restrict (Ioc a b) = hf.stieltjesMeasure.restrict (Ioc a (min b c)) := by
  have hg_rc : IsRightContinuous g := by
    rw [funext h]
    exact hf_rc.comp_min_const c
  refine VectorMeasure.ext_of_Ioc (fun x y _ ↦ ?_) ?_
  · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc,
      Ioc_inter_Ioc]
    rcases le_total (x ⊔ a) (y ⊓ b) with hxy | hxy
    · rw [hg.stieltjesMeasure_Ioc_of_isRightContinuous hg_rc hxy, h, h, ← inf_assoc]
      rcases le_total (x ⊔ a) c with hc | hc
      · rw [hf.stieltjesMeasure_Ioc_of_isRightContinuous hf_rc (le_inf hxy hc), min_eq_left hc]
      · rw [min_eq_right hc, min_eq_right (hc.trans hxy), sub_self, Ioc_eq_empty_of_le hc,
          VectorMeasure.empty]
    · rw [Ioc_eq_empty_of_le hxy, Ioc_eq_empty_of_le
        ((inf_le_inf_left y (min_le_left b c)).trans hxy), VectorMeasure.empty,
        VectorMeasure.empty]
  · have hbot (d : α) : botSet ∩ Ioc a d = (∅ : Set α) :=
      disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx hxd ↦ (hx a).not_gt hxd.1)
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_botSet,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_botSet, hbot, hbot,
      VectorMeasure.empty, VectorMeasure.empty]

end IsRightContinuous

end BoundedVariationOn
