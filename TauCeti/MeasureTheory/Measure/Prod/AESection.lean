/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-everywhere statements on sections of product measures

For a measurable set `{p | P p.1 p.2}` in a product and an s-finite measure `ν` on the second
factor, the set of `x` such that `P x y` holds for `ν`-almost every `y` is measurable
(`TauCeti.measurableSet_setOfPred_ae`).

For an a.e. measurable kernel, `AEMeasurable.ae_eq_zero_of_ae_eq_zero_section` transfers
vanishing almost everywhere on a section to a statement holding almost everywhere on
the product.
-/

public section

open MeasureTheory

namespace TauCeti

/-- If `P x y` is jointly measurable and `ν` is s-finite, then the set of `x` such that `P x y`
holds for `ν`-almost every `y` is measurable. -/
theorem measurableSet_setOfPred_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {P : α → β → Prop}
    (hP : MeasurableSet {p : α × β | P p.1 p.2}) : MeasurableSet {x | ∀ᵐ y ∂ν, P x y} := by
  -- The set is the zero set of the measure of the sections of the complement.
  simp only [ae_iff]
  exact measurable_measure_prodMk_left hP.compl (measurableSet_singleton 0)

end TauCeti

/-- For product-almost every `(x, y)`, if `K (x, ·)` vanishes `ν`-almost everywhere,
then `K (x, y) = 0`. -/
theorem AEMeasurable.ae_eq_zero_of_ae_eq_zero_section
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Zero Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} {ν : Measure Y} {K : X × Y → Z} (hK : AEMeasurable K (μ.prod ν)) :
    ∀ᵐ p ∂μ.prod ν, Function.curry K p.1 =ᵐ[ν] 0 → K p = 0 := by
  by_cases hν : SFinite ν
  case neg => simp [Measure.prod_eq_zero_of_not_sfinite hν]
  let g := hK.mk K
  have h : ∀ᵐ p ∂μ.prod ν, Function.curry g p.1 =ᵐ[ν] 0 → g p = 0 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun x ↦ ?_)
    · have he : MeasurableSet {p | g p = 0} := hK.measurable_mk (measurableSet_singleton 0)
      have hm := TauCeti.measurableSet_setOfPred_ae (ν := ν) (P := fun x y ↦ g (x, y) = 0) he
      exact (hm.preimage measurable_fst).imp he
    · dsimp only
      exact Filter.eventually_imp_distrib_left.mpr fun hx ↦ hx
  have he := Measure.ae_ae_eq_curry_of_prod hK.ae_eq_mk
  filter_upwards [hK.ae_eq_mk, h, Measure.quasiMeasurePreserving_fst.ae he] with p hp h₀ hx hK₀
  exact hp.trans (h₀ (hx.symm.trans hK₀))
