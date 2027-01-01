/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Fubini's theorem for functions supported on an s-finite rectangle

Fubini's and Tonelli's theorems compare the two iterated integrals of a function `F` on `α × β`
when both measures are s-finite. This file proves them for arbitrary measures `μ` on `α` and `ν`
on `β`, for functions vanishing off a product `A ×ˢ B` of sets on which the measures are
s-finite: `μ.restrict A` and `ν.restrict B` are s-finite, for instance because `A` and `B` are
countable unions of sets of finite measure. The sets `A` and `B` need not be measurable.

Such a function does not see the rest of the space: every section `y ↦ F (x, y)` vanishes off
`B`, and the integral of every such section vanishes for `x ∉ A`. So the iterated integrals
against `μ` and `ν` are the iterated integrals against `μ.restrict A` and `ν.restrict B`, to
which Mathlib's `MeasureTheory.lintegral_prod` and `MeasureTheory.integral_prod` apply, or
`TauCeti.integral_integral_eq_integral_prod` when only `ν.restrict B` is s-finite. In
particular, the product measure `(μ.restrict A).prod (ν.restrict B)` plays the part of the product
measure. The same localization to a rectangle on which the measures are s-finite gives the
mixed-norm interchange `TauCeti.eLpNorm_eLpNorm_swap_le_of_support_subset`.

* **Tonelli.** For `g : α × β → ℝ≥0∞` that is almost everywhere measurable for the restricted
  product measure, the iterated lower integral is the lower integral against the restricted
  product measure (`TauCeti.lintegral_lintegral_eq_lintegral_prod_restrict`), and
  the two iterated lower integrals agree (`TauCeti.lintegral_lintegral_swap_of_support_subset`).
* **Integrability.** If `F` is almost everywhere strongly measurable for the restricted product
  measure, then `F` is integrable for it exactly when either iterated integral of `‖F‖ₑ` is
  finite (`TauCeti.integrable_prod_restrict_iff_of_support_subset` and
  `TauCeti.integrable_prod_restrict_iff_of_support_subset'`). Almost every section is then
  integrable and both partial integrals are integrable, for the original measures
  (`MeasureTheory.Integrable.prod_right_ae_of_support_subset`,
  `MeasureTheory.Integrable.prod_left_ae_of_support_subset`,
  `MeasureTheory.Integrable.integral_prod_left_of_support_subset` and
  `MeasureTheory.Integrable.integral_prod_right_of_support_subset`).
* **Fubini.** If `F` is integrable for the restricted product measure, then the iterated Bochner
  integral is the integral against the restricted product measure
  (`TauCeti.integral_integral_eq_integral_prod_restrict`), and the two iterated Bochner integrals
  agree (`TauCeti.integral_integral_swap_of_support_subset`). For a function vanishing off a
  countable union of rectangles whose sides have finite measure, and almost everywhere strongly
  measurable for the product of the measures restricted to the unions of the sides, finiteness of
  either iterated integral of `‖F‖ₑ` gives that almost every section is integrable, in either
  order, that both partial integrals are integrable, and that the two iterated Bochner integrals
  agree (`MeasureTheory.AEStronglyMeasurable.fubini_of_countable_rectangles`).
* **Parameter integrals.** An element `f` of `Lᵖ(μ)`, `p < ∞`, vanishes off a set on which `μ` is
  σ-finite. So the pairing `ω ↦ ∫ f x * g x ω dμ(x)` with a jointly measurable `g` is measurable,
  for every measure `μ` (`MeasureTheory.Lp.measurable_integral_mul`).
* **Measure-preserving families.** Let `φ t` be a jointly measurable family of maps that carry `μ`
  to `ν`, with a finite measure on the parameters `t`. If `f` is integrable for `ν`, then
  `(t, x) ↦ f (φ t x)` is integrable over `x ∈ B` for every set `B` on which `μ` is s-finite
  (`MeasureTheory.Integrable.comp_uncurry_prod_restrict`).

Without a support condition the iterated integrals of a measurable function can differ: for
Lebesgue measure and counting measure on `[0, 1]`, the indicator of the diagonal has iterated
integrals `0` and `1`.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Remark 1.2.8 (the measure assumptions in Fubini's theorem).
-/

public section

open Set Function MeasureTheory
open scoped ENNReal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} {A : Set α} {B : Set β}

namespace TauCeti

section Support

omit [MeasurableSpace α] [MeasurableSpace β]

variable {M : Type*} [Zero M] {F : α × β → M}

/-- A function supported in `A ×ˢ B` vanishes at `(x, y)` for `x ∉ A`. -/
private theorem apply_eq_zero_of_notMem_left (hFAB : support F ⊆ A ×ˢ B) {x : α} (hx : x ∉ A)
    (y : β) : F (x, y) = 0 :=
  support_subset_iff'.1 hFAB (x, y) fun h ↦ hx h.1

/-- A function supported in `A ×ˢ B` vanishes at `(x, y)` for `y ∉ B`. -/
private theorem apply_eq_zero_of_notMem_right (hFAB : support F ⊆ A ×ˢ B) {y : β} (hy : y ∉ B)
    (x : α) : F (x, y) = 0 :=
  support_subset_iff'.1 hFAB (x, y) fun h ↦ hy h.2

/-- Every section `y ↦ F (x, y)` of a function supported in `A ×ˢ B` is supported in `B`. -/
private theorem support_section_subset (hFAB : support F ⊆ A ×ˢ B) (x : α) :
    support (fun y ↦ F (x, y)) ⊆ B :=
  fun _ hy ↦ (hFAB hy).2

/-- Swapping the coordinates of a function supported in `A ×ˢ B` gives a function supported in
`B ×ˢ A`. -/
private theorem support_comp_swap_subset (hFAB : support F ⊆ A ×ˢ B) :
    support (F ∘ Prod.swap) ⊆ B ×ˢ A := by
  rw [support_comp_eq_preimage, ← preimage_swap_prod]
  exact preimage_mono hFAB

end Support

/-! ### Tonelli's theorem -/

/-- **Tonelli's theorem** for a function supported in `A ×ˢ B`, where `ν.restrict B` is
s-finite and `μ` is arbitrary: for a function almost everywhere measurable for the product of the
restricted measures, the iterated lower integral is the lower integral against that product. -/
theorem lintegral_lintegral_eq_lintegral_prod_restrict [SFinite (ν.restrict B)]
    {g : α × β → ℝ≥0∞} (hg : AEMeasurable g ((μ.restrict A).prod (ν.restrict B)))
    (hgAB : support g ⊆ A ×ˢ B) :
    ∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ = ∫⁻ z, g z ∂(μ.restrict A).prod (ν.restrict B) := by
  rw [lintegral_prod _ hg, ← setLIntegral_eq_of_support_subset (s := A) <| support_subset_iff'.2
    fun x hx ↦ by simp [apply_eq_zero_of_notMem_left hgAB hx]]
  exact lintegral_congr fun x ↦ (setLIntegral_eq_of_support_subset
    (support_section_subset hgAB x)).symm

/-- **Tonelli's theorem** for a function supported in `A ×ˢ B`, where `μ.restrict A` and
`ν.restrict B` are s-finite and `μ` and `ν` are arbitrary: for a function almost everywhere
measurable for the product of the restricted measures, the two iterated lower integrals agree. -/
theorem lintegral_lintegral_swap_of_support_subset [SFinite (μ.restrict A)]
    [SFinite (ν.restrict B)] {g : α × β → ℝ≥0∞}
    (hg : AEMeasurable g ((μ.restrict A).prod (ν.restrict B))) (hgAB : support g ⊆ A ×ˢ B) :
    ∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, g (x, y) ∂μ ∂ν := by
  rw [lintegral_lintegral_eq_lintegral_prod_restrict hg hgAB, ← lintegral_prod_swap]
  exact (lintegral_lintegral_eq_lintegral_prod_restrict (g := g ∘ Prod.swap) hg.prod_swap
    (support_comp_swap_subset hgAB)).symm

/-! ### Integrability -/

variable [NormedAddCommGroup E] {F : α × β → E}

omit [MeasurableSpace α] in
/-- The integral of a section `y ↦ F (x, y)` of a function supported in `A ×ˢ B` vanishes for
`x ∉ A`. -/
private theorem integral_section_eq_zero [NormedSpace ℝ E] (hFAB : support F ⊆ A ×ˢ B) {x : α}
    (hx : x ∉ A) : ∫ y, F (x, y) ∂ν = 0 := by
  simp [apply_eq_zero_of_notMem_left hFAB hx]

omit [MeasurableSpace α] in
/-- The integral of a section `y ↦ F (x, y)` of a function supported in `A ×ˢ B` is its integral
over `B`. -/
private theorem setIntegral_section_eq_integral [NormedSpace ℝ E] (hFAB : support F ⊆ A ×ˢ B)
    (x : α) : ∫ y in B, F (x, y) ∂ν = ∫ y, F (x, y) ∂ν :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦
    apply_eq_zero_of_notMem_right hFAB hy x

/-- A function supported in `A ×ˢ B`, where `ν.restrict B` is s-finite, and almost everywhere
strongly measurable for the product of the restricted measures, is integrable for that product
exactly when its iterated integral `∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ` is finite. -/
theorem integrable_prod_restrict_iff_of_support_subset [SFinite (ν.restrict B)]
    (hF : AEStronglyMeasurable F ((μ.restrict A).prod (ν.restrict B)))
    (hFAB : support F ⊆ A ×ˢ B) :
    Integrable F ((μ.restrict A).prod (ν.restrict B)) ↔ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂ν ∂μ < ∞ := by
  rw [lintegral_lintegral_eq_lintegral_prod_restrict hF.eNorm
    (Function.support_eNorm.subset.trans hFAB), ← hasFiniteIntegral_iff_eNorm]
  exact ⟨Integrable.hasFiniteIntegral, fun h ↦ ⟨hF, h⟩⟩

/-- A function supported in `A ×ˢ B`, where `μ.restrict A` and `ν.restrict B` are s-finite, and
almost everywhere strongly measurable for the product of the restricted measures, is integrable
for that product exactly when its iterated integral `∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ` is finite. -/
theorem integrable_prod_restrict_iff_of_support_subset' [SFinite (μ.restrict A)]
    [SFinite (ν.restrict B)] (hF : AEStronglyMeasurable F ((μ.restrict A).prod (ν.restrict B)))
    (hFAB : support F ⊆ A ×ˢ B) :
    Integrable F ((μ.restrict A).prod (ν.restrict B)) ↔ ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ∂μ ∂ν < ∞ := by
  rw [integrable_prod_restrict_iff_of_support_subset hF hFAB,
    lintegral_lintegral_swap_of_support_subset hF.eNorm (Function.support_eNorm.subset.trans hFAB)]

end TauCeti

namespace MeasureTheory.Integrable

variable [NormedAddCommGroup E] {F : α × β → E}

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `ν.restrict B` is s-finite, then the section `y ↦ F (x, y)` is `ν`-integrable for
`μ`-almost every `x`. -/
theorem prod_right_ae_of_support_subset [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ F (x, y)) ν := by
  filter_upwards [ae_imp_of_ae_restrict ((integrable_prod_iff hF.aestronglyMeasurable).1 hF).1]
    with x hx
  by_cases hxA : x ∈ A
  · exact (integrableOn_iff_integrable_of_support_subset
      (TauCeti.support_section_subset hFAB x)).1 (hx hxA)
  · simp [TauCeti.apply_eq_zero_of_notMem_left hFAB hxA]

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `μ.restrict A` and `ν.restrict B` are s-finite, then the section `x ↦ F (x, y)` is
`μ`-integrable for `ν`-almost every `y`. -/
theorem prod_left_ae_of_support_subset [SFinite (μ.restrict A)] [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ F (x, y)) μ :=
  hF.swap.prod_right_ae_of_support_subset (TauCeti.support_comp_swap_subset hFAB)

variable [NormedSpace ℝ E]

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `ν.restrict B` is s-finite, then `x ↦ ∫ y, F (x, y) ∂ν` is `μ`-integrable. -/
theorem integral_prod_left_of_support_subset [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    Integrable (fun x ↦ ∫ y, F (x, y) ∂ν) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := A) <| support_subset_iff'.2
    fun _ hx ↦ TauCeti.integral_section_eq_zero hFAB hx).1 ?_
  exact hF.integral_prod_left.congr
    (ae_of_all _ (TauCeti.setIntegral_section_eq_integral hFAB))

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `μ.restrict A` and `ν.restrict B` are s-finite, then `y ↦ ∫ x, F (x, y) ∂μ` is
`ν`-integrable. -/
theorem integral_prod_right_of_support_subset [SFinite (μ.restrict A)] [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    Integrable (fun y ↦ ∫ x, F (x, y) ∂μ) ν :=
  hF.swap.integral_prod_left_of_support_subset (TauCeti.support_comp_swap_subset hFAB)

end MeasureTheory.Integrable

namespace TauCeti

/-! ### Fubini's theorem -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : α × β → E}

/-- **Fubini's theorem** for a function supported in `A ×ˢ B`, where `ν.restrict B` is
s-finite and `μ` is arbitrary: the iterated Bochner integral of a function integrable for the
product of the restricted measures is its integral against that product. Unlike
`TauCeti.integral_integral_swap_of_support_subset`, this needs no s-finiteness of
`μ.restrict A`. -/
theorem integral_integral_eq_integral_prod_restrict [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ z, F z ∂(μ.restrict A).prod (ν.restrict B) := by
  rw [← integral_integral_eq_integral_prod hF, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx ↦ integral_section_eq_zero (ν := ν) hFAB hx]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (setIntegral_section_eq_integral hFAB x).symm)

/-- **Fubini's theorem** for a function supported in `A ×ˢ B`, where `μ.restrict A` and
`ν.restrict B` are s-finite and `μ` and `ν` are arbitrary: for a function integrable for the
product of the restricted measures, the two iterated Bochner integrals agree. Integrability can
be checked on either iterated integral of `‖F‖ₑ`, by
`TauCeti.integrable_prod_restrict_iff_of_support_subset` and its primed version. -/
theorem integral_integral_swap_of_support_subset [SFinite (μ.restrict A)]
    [SFinite (ν.restrict B)] (hF : Integrable F ((μ.restrict A).prod (ν.restrict B)))
    (hFAB : support F ⊆ A ×ˢ B) :
    ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ y, ∫ x, F (x, y) ∂μ ∂ν := by
  rw [integral_integral_eq_integral_prod_restrict hF hFAB, ← integral_prod_swap]
  exact (integral_integral_eq_integral_prod_restrict (F := F ∘ Prod.swap) hF.swap
    (support_comp_swap_subset hFAB)).symm

/-- **Fubini's theorem** for arbitrary measures `μ` and `ν` and a function vanishing off a
countable union of rectangles `A i ×ˢ B i` with `μ (A i) < ∞` and `ν (B i) < ∞`, almost
everywhere strongly measurable for the product of `μ.restrict (⋃ i, A i)` and
`ν.restrict (⋃ i, B i)`. The sets `A i` and `B i` need not be measurable. If either iterated
integral of `‖F‖ₑ` is finite, then almost every section is integrable, both partial integrals are
integrable, and the two iterated Bochner integrals agree. The extended norm integral condition
ensures that divergent sections cannot be hidden by the default value of the Bochner integral. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fubini_of_countable_rectangles {ι : Type*}
    [Countable ι] {A : ι → Set α} {B : ι → Set β}
    (hF : AEStronglyMeasurable F ((μ.restrict (⋃ i, A i)).prod (ν.restrict (⋃ i, B i))))
    (hA : ∀ i, μ (A i) < ∞) (hB : ∀ i, ν (B i) < ∞) (hFAB : support F ⊆ ⋃ i, A i ×ˢ B i)
    (hfin : ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂ν ∂μ < ∞ ∨ ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ∂μ ∂ν < ∞) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ F (x, y)) ν) ∧ (∀ᵐ y ∂ν, Integrable (fun x ↦ F (x, y)) μ) ∧
      Integrable (fun x ↦ ∫ y, F (x, y) ∂ν) μ ∧ Integrable (fun y ↦ ∫ x, F (x, y) ∂μ) ν ∧
      ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ y, ∫ x, F (x, y) ∂μ ∂ν := by
  -- The measures are σ-finite on the unions `⋃ i, A i` and `⋃ i, B i`.
  have := μ.sigmaFinite_restrict_iUnion A hA
  have := ν.sigmaFinite_restrict_iUnion B hB
  have hFAB' : support F ⊆ (⋃ i, A i) ×ˢ ⋃ i, B i :=
    hFAB.trans <| iUnion_subset fun i ↦ prod_mono (subset_iUnion A i) (subset_iUnion B i)
  have hI : Integrable F ((μ.restrict (⋃ i, A i)).prod (ν.restrict (⋃ i, B i))) := by
    rcases hfin with hfin | hfin
    · exact (integrable_prod_restrict_iff_of_support_subset hF hFAB').2 hfin
    · exact (integrable_prod_restrict_iff_of_support_subset' hF hFAB').2 hfin
  exact ⟨hI.prod_right_ae_of_support_subset hFAB', hI.prod_left_ae_of_support_subset hFAB',
    hI.integral_prod_left_of_support_subset hFAB', hI.integral_prod_right_of_support_subset hFAB',
    integral_integral_swap_of_support_subset hI hFAB'⟩

end TauCeti

/-- The integral of a jointly measurable function against a fixed function of `Lᵖ`, `p < ∞`, is a
measurable function of the parameter. The measure `μ` is arbitrary. -/
theorem MeasureTheory.Lp.measurable_integral_mul {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (f : Lp 𝕜 p μ) {g : α → β → 𝕜} (hg : Measurable (uncurry g)) :
    Measurable fun ω ↦ ∫ x, f x * g x ω ∂μ := by
  -- Only the support of `f` matters, and there `μ` is σ-finite.
  obtain ⟨t, _, hft, _⟩ := (Lp.finStronglyMeasurable f hp).exists_set_sigmaFinite
  have h (ω : β) : ∫ x, f x * g x ω ∂μ = ∫ x in t, f x * g x ω ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hft x hx]).symm
  simp only [h]
  exact (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
    hg).stronglyMeasurable.integral_prod_left'.measurable

/-- Let `φ t` be a jointly measurable family of maps from `X` to `Y`, almost all of which carry `μ`
to `ν`, with a finite measure `τ` on the parameters. If `f` is integrable for `ν`, then
`(t, x) ↦ f (φ t x)` is integrable on `T × B` for every set `B` on which `μ` is s-finite. -/
theorem MeasureTheory.Integrable.comp_uncurry_prod_restrict {T X Y E : Type*} [MeasurableSpace T]
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] {τ : Measure T}
    [IsFiniteMeasure τ] {μ : Measure X} {ν : Measure Y} {f : Y → E} (hf : Integrable f ν)
    {φ : T → X → Y} (hφ : Measurable φ.uncurry) (h_pres : ∀ᵐ t ∂τ, MeasurePreserving (φ t) μ ν)
    (B : Set X) [SFinite (μ.restrict B)] :
    Integrable (f ∘ φ.uncurry) (τ.prod (μ.restrict B)) := by
  refine ((hf.smul_measure (measure_ne_top τ univ)).mono_measure
    (Measure.le_iff.2 fun A hA ↦ ?_)).comp_measurable hφ
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  refine (lintegral_mono_ae (g := fun _ ↦ ν A) (h_pres.mono fun t ht ↦ ?_)).trans
    (by simp [mul_comm])
  exact (Measure.restrict_apply_le _ _).trans (ht.measure_preimage hA.nullMeasurableSet).le
