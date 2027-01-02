/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Continuous functions are a.e. strongly measurable for inner regular measures

Mathlib's `ContinuousOn.aestronglyMeasurable` and `Continuous.aestronglyMeasurable` read almost
everywhere strong measurability of a continuous function off second countability of its source or
target. This file gives the alternative source of separability: inner regularity of the measure.
If `μ` is inner regular with respect to compact sets on measurable sets of finite measure
(`MeasureTheory.Measure.InnerRegularCompactLTTop`), as every regular measure is (for instance the
Haar measure `MeasureTheory.Measure.addHaar` of a locally compact group), then up to a null set each
such set is a countable union of compact sets, whose images under a continuous function are
separable.

The main application is to integrands `f x • g x` with `f` integrable and `g` continuous, such as
the orbits `g ↦ f g • π g v` integrated in the integrated form of a strongly continuous group
representation. On a locally compact group that is not σ-compact a Haar measure is not σ-finite,
and a continuous function need not be a.e. strongly measurable on the whole group; but an
integrable `f` lives on a σ-finite set, and there the inner regular case applies.

## Main statements

* `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_of_restrict`: a function vanishing
  almost everywhere where an a.e. finitely strongly measurable `f` does is a.e. strongly measurable
  once it is so on the σ-finite set carrying `f`.
* `ContinuousOn.aestronglyMeasurable_of_sigmaFinite`: a function continuous on a measurable set on
  which `μ` is σ-finite is a.e. strongly measurable for the restriction of `μ` to that set.
* `ContinuousOn.aestronglyMeasurable_of_ae_mem`: a function continuous on a set of full measure is
  a.e. strongly measurable for a σ-finite inner regular measure on a space with measurable open
  sets.
* `Continuous.aestronglyMeasurable_of_sigmaFinite`: a continuous function is a.e. strongly
  measurable for a σ-finite inner regular measure.
* `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_smul`: the product `f • g` of an
  a.e. finitely strongly measurable `f` (for instance an integrable one) and a continuous `g` is
  a.e. strongly measurable.
* `MeasureTheory.Integrable.smul_bdd_of_continuous`: the product `f • g` of an integrable
  weight `f` and a continuous map `g` whose norm is bounded almost everywhere is integrable.
* `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_apply_continuous`: a family
  `g : α → γ → β` with `x ↦ g x y` continuous for each `y`, applied to an a.e. finitely strongly
  measurable `f : α → γ`, is a.e. strongly measurable when for a.e. `x` the map `g x` is continuous
  at `f x` and sends `0` to `0`. This covers point-norm continuous group actions without
  operator-norm continuity.
* `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_clm_apply`: a continuous family of
  continuous linear maps `g` applied to an a.e. finitely strongly measurable `f`, for instance an
  `Lᵖ` function with `p < ∞`, is a.e. strongly measurable.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

/-- A function `u` that vanishes almost everywhere where an a.e. finitely strongly measurable `f`
vanishes is a.e. strongly measurable as soon as it is a.e. strongly measurable on the σ-finite set
`hf.sigmaFiniteSet`, outside which `f` vanishes almost everywhere. This reduces a.e. strong
measurability of `u` to the σ-finite case. -/
theorem MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_of_restrict {α β γ : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} [TopologicalSpace β] [T2Space β] [Zero β]
    [TopologicalSpace γ] [Zero γ] {f : α → β}
    (hf : AEFinStronglyMeasurable f μ) {u : α → γ}
    (hu : AEStronglyMeasurable u (μ.restrict hf.sigmaFiniteSet)) (h0 : ∀ᵐ x ∂μ, f x = 0 → u x = 0) :
    AEStronglyMeasurable u μ := by
  have hz : u =ᵐ[μ.restrict hf.sigmaFiniteSetᶜ] 0 :=
    (hf.ae_eq_zero_compl.and (ae_restrict_of_ae h0)).mono fun x hx ↦ hx.2 hx.1
  exact ((aestronglyMeasurable_indicator_iff hf.measurableSet).2 hu).congr
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hf.measurableSet hz)

variable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
  [TopologicalSpace β] [PseudoMetrizableSpace β] {μ : Measure α} [μ.InnerRegularCompactLTTop]

/-- For a measure that is inner regular with respect to compact sets on sets of finite measure, a
function continuous on a measurable set `s` on which the measure is σ-finite (for instance a set of
finite measure) is a.e. strongly measurable for the restriction of the measure to `s`. -/
theorem ContinuousOn.aestronglyMeasurable_of_sigmaFinite [R1Space α] [BorelSpace α]
    {f : α → β} {s : Set α} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] : AEStronglyMeasurable f (μ.restrict s) := by
  -- Split `s` into countably many measurable pieces `t` of finite measure.
  have hcover : ⋃ m, spanningSets (μ.restrict s) m ∩ s = s := by
    rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
  rw [← hcover, aestronglyMeasurable_iUnion_iff]
  intro m
  set t := spanningSets (μ.restrict s) m ∩ s
  have ht : MeasurableSet t := (measurableSet_spanningSets _ m).inter hs
  have hμt : μ t ≠ ∞ := by
    rw [← Measure.restrict_apply (measurableSet_spanningSets _ m)]
    exact (measure_spanningSets_lt_top _ m).ne
  -- Exhaust each piece `t` up to a null set by countably many closed compact subsets.
  choose K hKt hKc hKcl hμK using fun n : ℕ ↦
    ht.exists_isCompact_isClosed_sdiff_lt hμt (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  have hnull : μ (t \ ⋃ n, K n) = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ ?_)
    calc μ (t \ ⋃ n, K n) ≤ μ (t \ K n) :=
        measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))
      _ ≤ (n + 1 : ℝ≥0∞)⁻¹ := (hμK n).le
      _ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
  have hae : (⋃ n, K n : Set α) =ᵐ[μ] t :=
    (iUnion_subset hKt).eventuallySubset.antisymm (ae_subset.2 hnull)
  rw [← Measure.restrict_congr_set hae, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ (hf.mono ((hKt n).trans inter_subset_right)).aestronglyMeasurable_of_isCompact
    (hKc n) (hKcl n).measurableSet

variable [OpensMeasurableSpace α]

/-- For a σ-finite measure that is inner regular with respect to compact sets on sets of finite
measure, a function continuous on a set of full measure is a.e. strongly measurable. Compared with
`ContinuousOn.aestronglyMeasurable_of_sigmaFinite`, the source need only have measurable open sets
and the given set need only have null complement. -/
theorem ContinuousOn.aestronglyMeasurable_of_ae_mem [SigmaFinite μ] {f : α → β} {s : Set α}
    (hf : ContinuousOn f s) (hs : ∀ᵐ x ∂μ, x ∈ s) : AEStronglyMeasurable f μ := by
  borelize β
  have hm := hf.aemeasurable₀ (NullMeasurableSet.of_null hs).of_compl
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets μ, aestronglyMeasurable_iUnion_iff]
  intro n
  -- Push the finite piece `ν` of `μ` forward to `β`, where the previous theorem applies to `id`.
  let ν := μ.restrict (spanningSets μ n)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
  have : (ν.map f).InnerRegular :=
    Measure.InnerRegular.map_of_continuousOn hm.restrict hf (ae_restrict_of_ae hs)
  have hi : AEStronglyMeasurable (id : β → β) (ν.map f) := by
    rw [← Measure.restrict_univ (μ := ν.map f)]
    exact continuous_id.continuousOn.aestronglyMeasurable_of_sigmaFinite .univ
  exact hi.comp_aemeasurable hm.restrict

/-- A continuous function on a space with measurable open sets is a.e. strongly measurable for a
σ-finite measure that is inner regular with respect to compact sets on sets of finite measure.
Compare `Continuous.aestronglyMeasurable`, which asks for second countability of the source or the
target instead. -/
theorem Continuous.aestronglyMeasurable_of_sigmaFinite [SigmaFinite μ] {f : α → β}
    (hf : Continuous f) : AEStronglyMeasurable f μ :=
  hf.continuousOn.aestronglyMeasurable_of_ae_mem (.of_forall mem_univ)

/-- The product of an a.e. finitely strongly measurable function `f`, for instance an integrable
one, and a continuous function `g` is a.e. strongly measurable, for a measure that is inner regular
with respect to compact sets on sets of finite measure. No σ-finiteness of the measure and no
second countability is needed: `f` vanishes outside a σ-finite set, on which `g` is a.e. strongly
measurable by `Continuous.aestronglyMeasurable_of_sigmaFinite`. -/
theorem MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_smul {𝕜 : Type*}
    [TopologicalSpace 𝕜] [T2Space 𝕜] [Zero 𝕜] [Zero β] [SMulWithZero 𝕜 β] [ContinuousSMul 𝕜 β]
    {f : α → 𝕜} (hf : AEFinStronglyMeasurable f μ) {g : α → β} (hg : Continuous g) :
    AEStronglyMeasurable (fun x ↦ f x • g x) μ :=
  hf.aestronglyMeasurable_of_restrict
    (hf.aestronglyMeasurable.restrict.smul hg.aestronglyMeasurable_of_sigmaFinite)
    (.of_forall fun x hx ↦ by simp [hx])

/-- The pointwise scalar product `x ↦ f x • g x` of an integrable weight `f` and a continuous map
`g` whose norm is bounded almost everywhere is integrable for a measure inner regular with respect
to compact sets on sets of finite measure, without assuming σ-finiteness of `μ` or second
countability. -/
theorem MeasureTheory.Integrable.smul_bdd_of_continuous {𝕜 E : Type*}
    [NormedAddCommGroup 𝕜] [NormedAddCommGroup E] [SMulWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : α → 𝕜} (hf : Integrable f μ) {g : α → E} (C : ℝ) (hg : Continuous g)
    (hC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) : Integrable (fun x ↦ f x • g x) μ :=
  (hf.norm.mul_const C).mono' (hf.aefinStronglyMeasurable.aestronglyMeasurable_smul hg)
    (hC.mono fun _ hx ↦ (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))

/-- A family `g : α → γ → β` applied to an a.e. finitely strongly measurable function `f : α → γ`
is a.e. strongly measurable, for a measure that is inner regular with respect to compact sets on
sets of finite measure, if `x ↦ g x y` is continuous for every `y`, and for almost every `x` the
map `g x` is continuous at `f x` and sends `0` to `0`. In contrast to
`MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_clm_apply`, for a family of continuous
linear maps this asks only for continuity at each vector, not for continuity in the topology of
bounded convergence (the operator norm topology for normed spaces). -/
theorem MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_apply_continuous {γ : Type*}
    [TopologicalSpace γ] [T2Space γ] [Zero γ] [Zero β] {f : α → γ}
    (hf : AEFinStronglyMeasurable f μ) {g : α → γ → β} (hg₁ : ∀ y, Continuous fun x ↦ g x y)
    (hg₂ : ∀ᵐ x ∂μ, ContinuousAt (g x) (f x)) (hg₀ : ∀ᵐ x ∂μ, g x 0 = 0) :
    AEStronglyMeasurable (fun x ↦ g x (f x)) μ :=
  hf.aestronglyMeasurable_of_restrict
    (hf.aestronglyMeasurable.restrict.apply_of_forall_of_continuousAt
      (fun y ↦ (hg₁ y).aestronglyMeasurable_of_sigmaFinite) (ae_restrict_of_ae hg₂))
    (hg₀.mono fun _ hx h ↦ by rwa [h])

/-- A continuous family `g` of continuous linear maps applied to an a.e. finitely strongly
measurable function `f`, for instance an `Lᵖ` function with `p < ∞`, is a.e. strongly measurable,
for a measure that is inner regular with respect to compact sets on sets of finite measure. Here
`E →L[𝕜] F` carries the topology of bounded convergence, the operator norm topology when `E` and
`F` are normed spaces. As in `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_smul`, no
σ-finiteness of the measure and no second countability is needed. This gives the measurability of
`x ↦ g x (f x)` for multiplication of `L²` functions by bounded continuous operator-valued
functions. -/
theorem MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_clm_apply {𝕜 E F : Type*}
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [PseudoMetrizableSpace F] {f : α → E}
    (hf : AEFinStronglyMeasurable f μ) {g : α → E →L[𝕜] F} (hg : Continuous g) :
    AEStronglyMeasurable (fun x ↦ g x (f x)) μ :=
  hf.aestronglyMeasurable_apply_continuous hg.eval_const
    (.of_forall fun x ↦ (g x).continuous.continuousAt) (.of_forall fun x ↦ map_zero (g x))
