/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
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
which the s-finite theorems apply. In particular, the product measure
`(μ.restrict A).prod (ν.restrict B)` plays the part of the product measure.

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
* **Fubini.** The iterated Bochner integral is the integral against the restricted product measure
  (`TauCeti.integral_integral_eq_integral_prod_restrict`), and the two iterated Bochner integrals
  agree (`TauCeti.integral_integral_swap_of_support_subset`). For a strongly measurable function
  vanishing off a countable union of rectangles whose sides have finite measure, finiteness of
  either iterated integral of `‖F‖ₑ` gives all of these conclusions
  (`MeasureTheory.StronglyMeasurable.fubini_of_countable_rectangles`).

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

/-! ### Tonelli's theorem -/

/-- **Tonelli's theorem** for a function supported in `A ×ˢ B`, where `ν.restrict B` is
s-finite and `μ` is arbitrary: for a function almost everywhere measurable for the product of the
restricted measures, the iterated lower integral is the lower integral against that product. -/
theorem lintegral_lintegral_eq_lintegral_prod_restrict [SFinite (ν.restrict B)]
    {g : α × β → ℝ≥0∞} (hg : AEMeasurable g ((μ.restrict A).prod (ν.restrict B)))
    (hgAB : support g ⊆ A ×ˢ B) :
    ∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ = ∫⁻ z, g z ∂(μ.restrict A).prod (ν.restrict B) := by
  rw [lintegral_prod _ hg, ← setLIntegral_eq_of_support_subset (s := A) <| support_subset_iff'.2
    fun x hx ↦ by simp [support_subset_iff'.1 hgAB (x, _) fun h ↦ hx h.1]]
  refine lintegral_congr fun x ↦ ?_
  exact (setLIntegral_eq_of_support_subset (f := fun y ↦ g (x, y)) fun y hy ↦ (hgAB hy).2).symm

/-- **Tonelli's theorem** for a function supported in `A ×ˢ B`, where `μ.restrict A` and
`ν.restrict B` are s-finite and `μ` and `ν` are arbitrary: for a function almost everywhere
measurable for the product of the restricted measures, the two iterated lower integrals agree. -/
theorem lintegral_lintegral_swap_of_support_subset [SFinite (μ.restrict A)]
    [SFinite (ν.restrict B)] {g : α × β → ℝ≥0∞}
    (hg : AEMeasurable g ((μ.restrict A).prod (ν.restrict B))) (hgAB : support g ⊆ A ×ˢ B) :
    ∫⁻ x, ∫⁻ y, g (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, g (x, y) ∂μ ∂ν := by
  rw [lintegral_lintegral_eq_lintegral_prod_restrict hg hgAB, ← lintegral_prod_swap]
  exact (lintegral_lintegral_eq_lintegral_prod_restrict (g := g ∘ Prod.swap) hg.prod_swap
    fun _ h ↦ (hgAB h).symm).symm

/-! ### Integrability -/

variable [NormedAddCommGroup E] {F : α × β → E}

/-- A function supported in `A ×ˢ B`, where `ν.restrict B` is s-finite, and almost everywhere
strongly measurable for the product of the restricted measures, is integrable for that product
exactly when its iterated integral `∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ` is finite. -/
theorem integrable_prod_restrict_iff_of_support_subset [SFinite (ν.restrict B)]
    (hF : AEStronglyMeasurable F ((μ.restrict A).prod (ν.restrict B)))
    (hFAB : support F ⊆ A ×ˢ B) :
    Integrable F ((μ.restrict A).prod (ν.restrict B)) ↔ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂ν ∂μ < ∞ := by
  rw [lintegral_lintegral_eq_lintegral_prod_restrict hF.eNorm
    fun z hz ↦ hFAB (by simpa using hz), ← hasFiniteIntegral_iff_eNorm]
  exact ⟨Integrable.hasFiniteIntegral, fun h ↦ ⟨hF, h⟩⟩

/-- A function supported in `A ×ˢ B`, where `μ.restrict A` and `ν.restrict B` are s-finite, and
almost everywhere strongly measurable for the product of the restricted measures, is integrable
for that product exactly when its iterated integral `∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ` is finite. -/
theorem integrable_prod_restrict_iff_of_support_subset' [SFinite (μ.restrict A)]
    [SFinite (ν.restrict B)] (hF : AEStronglyMeasurable F ((μ.restrict A).prod (ν.restrict B)))
    (hFAB : support F ⊆ A ×ˢ B) :
    Integrable F ((μ.restrict A).prod (ν.restrict B)) ↔ ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ∂μ ∂ν < ∞ := by
  rw [integrable_prod_restrict_iff_of_support_subset hF hFAB,
    lintegral_lintegral_swap_of_support_subset hF.eNorm fun z hz ↦ hFAB (by simpa using hz)]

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
  · exact (integrableOn_iff_integrable_of_support_subset (f := fun y ↦ F (x, y))
      fun y hy ↦ (hFAB hy).2).1 (hx hxA)
  · simp [support_subset_iff'.1 hFAB (x, _) fun h ↦ hxA h.1]

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `μ.restrict A` and `ν.restrict B` are s-finite, then the section `x ↦ F (x, y)` is
`μ`-integrable for `ν`-almost every `y`. -/
theorem prod_left_ae_of_support_subset [SFinite (μ.restrict A)] [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ F (x, y)) μ :=
  hF.swap.prod_right_ae_of_support_subset fun _ h ↦ (hFAB h).symm

variable [NormedSpace ℝ E]

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `ν.restrict B` is s-finite, then `x ↦ ∫ y, F (x, y) ∂ν` is `μ`-integrable. -/
theorem integral_prod_left_of_support_subset [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    Integrable (fun x ↦ ∫ y, F (x, y) ∂ν) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := A) <| support_subset_iff'.2
    fun x hx ↦ by simp [support_subset_iff'.1 hFAB (x, _) fun h ↦ hx h.1]).1 ?_
  refine hF.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    support_subset_iff'.1 hFAB (x, y) fun h ↦ hy h.2

/-- If `F` is supported in `A ×ˢ B` and integrable for the product of the restricted measures,
where `μ.restrict A` and `ν.restrict B` are s-finite, then `y ↦ ∫ x, F (x, y) ∂μ` is
`ν`-integrable. -/
theorem integral_prod_right_of_support_subset [SFinite (μ.restrict A)] [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    Integrable (fun y ↦ ∫ x, F (x, y) ∂μ) ν :=
  hF.swap.integral_prod_left_of_support_subset fun _ h ↦ (hFAB h).symm

end MeasureTheory.Integrable

namespace TauCeti

/-! ### Fubini's theorem -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : α × β → E}

/-- **Fubini's theorem** for a function supported in `A ×ˢ B`, where `ν.restrict B` is
s-finite and `μ` is arbitrary: the iterated Bochner integral of a function integrable for the
product of the restricted measures is its integral against that product.

No s-finiteness of `μ.restrict A` is needed: the sections of `F` have nonzero norm integral only
on a set `t` on which `μ.restrict A` is σ-finite, and `F` vanishes almost everywhere off
`t ×ˢ univ`, so Mathlib's s-finite theorem applies to `(μ.restrict A).restrict t`. -/
theorem integral_integral_eq_integral_prod_restrict [SFinite (ν.restrict B)]
    (hF : Integrable F ((μ.restrict A).prod (ν.restrict B))) (hFAB : support F ⊆ A ×ˢ B) :
    ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ z, F z ∂(μ.restrict A).prod (ν.restrict B) := by
  obtain ⟨hsec, hnorm⟩ := (integrable_prod_iff hF.aestronglyMeasurable).1 hF
  have hg := hnorm.aefinStronglyMeasurable
  have ht : MeasurableSet hg.sigmaFiniteSet := hg.measurableSet
  have hnorm0 : ∀ᵐ x ∂μ.restrict A, x ∉ hg.sigmaFiniteSet →
      ∫ y, ‖F (x, y)‖ ∂ν.restrict B = 0 := ae_imp_of_ae_restrict hg.ae_eq_zero_compl
  have hprod : ((μ.restrict A).restrict hg.sigmaFiniteSet).prod (ν.restrict B) =
      ((μ.restrict A).prod (ν.restrict B)).restrict (hg.sigmaFiniteSet ×ˢ univ) := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.prod_apply hs,
      Measure.prod_apply (hs.inter (ht.prod .univ)), ← lintegral_indicator ht]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ hg.sigmaFiniteSet <;> simp [hx, preimage_inter]
  have hF0 : ∀ᵐ z ∂(μ.restrict A).prod (ν.restrict B), z ∉ hg.sigmaFiniteSet ×ˢ univ →
      F z = 0 := by
    have hind := hF.aestronglyMeasurable.eNorm.indicator (ht.prod .univ).compl
    have : ∫⁻ z, (hg.sigmaFiniteSet ×ˢ univ)ᶜ.indicator (‖F ·‖ₑ) z
        ∂(μ.restrict A).prod (ν.restrict B) = 0 := by
      rw [lintegral_prod _ hind]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hsec, hnorm0] with x hx hx0
      by_cases hxt : x ∈ hg.sigmaFiniteSet
      · simp [hxt]
      · simp [hxt, ← ofReal_integral_norm_eq_lintegral_eNorm hx, hx0 hxt]
    filter_upwards [(lintegral_eq_zero_iff' hind).1 this] with z hz hzt
    simpa [hzt] using hz
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hF0, ← hprod,
    integral_prod _ (hprod ▸ hF.restrict), setIntegral_eq_integral_of_ae_compl_eq_zero
      (hnorm0.mono fun x hx hxt ↦ norm_le_zero_iff.1 <|
        (norm_integral_le_integral_norm _).trans (hx hxt).le),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
    fun x hx ↦ by simp [support_subset_iff'.1 hFAB (x, _) fun h ↦ hx h.1]]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    support_subset_iff'.1 hFAB (x, y) fun h ↦ hy h.2).symm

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
    fun _ h ↦ (hFAB h).symm).symm

/-- **Fubini's theorem** for arbitrary measures `μ` and `ν` and a strongly measurable function
vanishing off a countable union of rectangles `A i ×ˢ B i` with `μ (A i) < ∞` and `ν (B i) < ∞`.
The sets `A i` and `B i` need not be measurable. If either iterated integral of `‖F‖ₑ` is finite,
then almost every section is integrable, both partial integrals are integrable, and the two
iterated Bochner integrals agree. The extended norm integral condition ensures that divergent
sections cannot be hidden by the default value of the Bochner integral.

This applies the results above to the unions `⋃ i, A i` and `⋃ i, B i`, on which the measures
are σ-finite (`MeasureTheory.Measure.sigmaFinite_restrict_iUnion`). -/
theorem _root_.MeasureTheory.StronglyMeasurable.fubini_of_countable_rectangles {ι : Type*}
    [Countable ι] (hF : StronglyMeasurable F) (A : ι → Set α) (B : ι → Set β)
    (hA : ∀ i, μ (A i) < ∞) (hB : ∀ i, ν (B i) < ∞) (hFAB : support F ⊆ ⋃ i, A i ×ˢ B i)
    (hfin : ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂ν ∂μ < ∞ ∨ ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ∂μ ∂ν < ∞) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ F (x, y)) ν) ∧ (∀ᵐ y ∂ν, Integrable (fun x ↦ F (x, y)) μ) ∧
      Integrable (fun x ↦ ∫ y, F (x, y) ∂ν) μ ∧ Integrable (fun y ↦ ∫ x, F (x, y) ∂μ) ν ∧
      ∫ x, ∫ y, F (x, y) ∂ν ∂μ = ∫ y, ∫ x, F (x, y) ∂μ ∂ν := by
  have := μ.sigmaFinite_restrict_iUnion A hA
  have := ν.sigmaFinite_restrict_iUnion B hB
  have hFAB' : support F ⊆ (⋃ i, A i) ×ˢ ⋃ i, B i :=
    hFAB.trans <| iUnion_subset fun i ↦ prod_mono (subset_iUnion A i) (subset_iUnion B i)
  have hI : Integrable F ((μ.restrict (⋃ i, A i)).prod (ν.restrict (⋃ i, B i))) := by
    rcases hfin with hfin | hfin
    · exact (integrable_prod_restrict_iff_of_support_subset hF.aestronglyMeasurable hFAB').2 hfin
    · exact (integrable_prod_restrict_iff_of_support_subset' hF.aestronglyMeasurable hFAB').2 hfin
  exact ⟨hI.prod_right_ae_of_support_subset hFAB', hI.prod_left_ae_of_support_subset hFAB',
    hI.integral_prod_left_of_support_subset hFAB', hI.integral_prod_right_of_support_subset hFAB',
    integral_integral_swap_of_support_subset hI hFAB'⟩

end TauCeti
