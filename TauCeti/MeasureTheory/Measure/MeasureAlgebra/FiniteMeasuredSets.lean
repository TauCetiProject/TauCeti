/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.Measure.MeasureAlgebra.Basic
import Mathlib.Order.Heyting.Hom

/-!
# The measure algebra of a finite measure and its finite-measure sets

For an arbitrary measure `μ`, the metric space of finite-measure sets modulo null sets is the
separation quotient `SeparationQuotient (FiniteMeasuredSets μ)`, while the measure algebra
`TauCeti.MeasureAlgebra μ` consists of all measurable sets modulo null sets and carries an extended
metric. When `μ` is finite, every measurable set has finite measure and the two agree: sending the
class of `s` to the class of `s` is an isometric equivalence
`TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv μ`. It preserves and reflects the order,
preserves union, intersection, difference, complement and the bottom and top elements, and
preserves the measure of a class, which is its distance to `⊥`.

So for finite `μ` results about either space apply to the other. For instance, the two separability
criteria
`TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff_separableSpace_Lp` and
`TauCeti.MeasureAlgebra.separableSpace_iff_separableSpace_Lp`, by separability of `Lᵖ(μ; E)`, in
`TauCeti.MeasureTheory.Function.Lp.Separable`, concern the same metric space.

## Main declarations

* `TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv`: for finite `μ`, the isometric
  equivalence of the finite-measure sets modulo null sets with the measure algebra of `μ`.
* `TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv_le_iff`,
  `measureAlgebraIsometryEquiv_sup`, `measureAlgebraIsometryEquiv_inf`,
  `measureAlgebraIsometryEquiv_sdiff`, `measureAlgebraIsometryEquiv_compl`,
  `measureAlgebraIsometryEquiv_symmDiff` and `measureAlgebraIsometryEquiv_himp`: compatibility with
  the order and the Boolean operations.
* `TauCeti.FiniteMeasuredSets.measureAlgebraOrderIso`: the same equivalence as an order isomorphism.
* `TauCeti.FiniteMeasuredSets.measure_measureAlgebraIsometryEquiv`: compatibility with the measure.
* `TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv_symm_sup` and its companions: the same
  compatibilities for the inverse.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.27 and Proposition 1.2.29.
* P. R. Halmos, *Measure Theory*, Van Nostrand, 1950, §40 (the metric space of a measure ring).
-/

public section

open MeasureTheory SeparationQuotient
open scoped symmDiff

namespace TauCeti.FiniteMeasuredSets

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

variable (μ) in
/-- For a finite measure, the metric space of finite-measure sets modulo null sets is the measure
algebra: the class of `s` corresponds to the class of `s`. -/
noncomputable def measureAlgebraIsometryEquiv :
    SeparationQuotient (FiniteMeasuredSets μ) ≃ᵢ MeasureAlgebra μ where
  toFun := SeparationQuotient.lift (fun s ↦ .mk s s.measurableSet) fun _ _ h ↦
    MeasureAlgebra.mk_eq_mk.2 (inseparable_iff.1 h)
  invFun := MeasureAlgebra.lift
    (fun s hs ↦ mk (.ofMeasurableSet s hs (MeasureTheory.measure_ne_top μ s))) fun _ _ _ _ h ↦
      mk_eq_mk_iff_ae_eq.2 (by rwa [coe_ofMeasurableSet, coe_ofMeasurableSet])
  left_inv := surjective_mk.forall.2 fun s ↦ by
    rw [SeparationQuotient.lift_mk, MeasureAlgebra.lift_mk, mk_eq_mk_iff_ae_eq, coe_ofMeasurableSet]
  right_inv := MeasureAlgebra.ind fun s hs ↦ by
    rw [MeasureAlgebra.lift_mk, SeparationQuotient.lift_mk, MeasureAlgebra.mk_eq_mk,
      coe_ofMeasurableSet]
  isometry_toFun := surjective_mk.forall₂.2 fun s t ↦ by
    rw [SeparationQuotient.lift_mk, SeparationQuotient.lift_mk, MeasureAlgebra.edist_mk_mk,
      edist_mk_mk]

/-- The equivalence with the measure algebra sends the class of a set to its class. -/
@[simp]
theorem measureAlgebraIsometryEquiv_mk (s : FiniteMeasuredSets μ) :
    measureAlgebraIsometryEquiv μ (mk s) = .mk s s.measurableSet :=
  SeparationQuotient.lift_mk
    (f := fun s : FiniteMeasuredSets μ ↦ MeasureAlgebra.mk (μ := μ) s s.measurableSet)
    (fun _ _ h ↦ MeasureAlgebra.mk_eq_mk.2 (inseparable_iff.1 h)) s

/-- The inverse of the equivalence with the measure algebra sends the class of a measurable set to
its class. -/
@[simp]
theorem measureAlgebraIsometryEquiv_symm_mk (s : Set α) (hs : MeasurableSet s) :
    (measureAlgebraIsometryEquiv μ).symm (.mk s hs) =
      mk (.ofMeasurableSet s hs (MeasureTheory.measure_ne_top μ s)) :=
  MeasureAlgebra.lift_mk _ _ s hs

/-- The equivalence with the measure algebra preserves and reflects the order. As a simp lemma it
also applies before `measureAlgebraIsometryEquiv_mk` rewrites one of the two classes. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_le_iff (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ a ≤ measureAlgebraIsometryEquiv μ b ↔ a ≤ b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  rw [measureAlgebraIsometryEquiv_mk, measureAlgebraIsometryEquiv_mk, MeasureAlgebra.mk_le_mk,
    mk_le_mk_iff]

variable (μ) in
/-- The equivalence with the measure algebra
`TauCeti.FiniteMeasuredSets.measureAlgebraIsometryEquiv μ` as an order isomorphism, which therefore
preserves the Boolean operations and all existing suprema and infima. -/
noncomputable def measureAlgebraOrderIso :
    SeparationQuotient (FiniteMeasuredSets μ) ≃o MeasureAlgebra μ where
  toEquiv := (measureAlgebraIsometryEquiv μ).toEquiv
  map_rel_iff' := measureAlgebraIsometryEquiv_le_iff _ _

@[simp]
theorem measureAlgebraOrderIso_apply (a : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraOrderIso μ a = measureAlgebraIsometryEquiv μ a := (rfl)

@[simp]
theorem measureAlgebraOrderIso_symm_apply (a : MeasureAlgebra μ) :
    (measureAlgebraOrderIso μ).symm a = (measureAlgebraIsometryEquiv μ).symm a := (rfl)

/-- The equivalence with the measure algebra preserves unions. -/
@[simp]
theorem measureAlgebraIsometryEquiv_sup (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ (a ⊔ b) =
      measureAlgebraIsometryEquiv μ a ⊔ measureAlgebraIsometryEquiv μ b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_sup, measureAlgebraIsometryEquiv_mk, coe_sup, MeasureAlgebra.mk_sup_mk]

/-- The equivalence with the measure algebra preserves intersections. -/
@[simp]
theorem measureAlgebraIsometryEquiv_inf (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ (a ⊓ b) =
      measureAlgebraIsometryEquiv μ a ⊓ measureAlgebraIsometryEquiv μ b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_inf, measureAlgebraIsometryEquiv_mk, coe_inf, MeasureAlgebra.mk_inf_mk]

/-- The equivalence with the measure algebra preserves differences. -/
@[simp]
theorem measureAlgebraIsometryEquiv_sdiff (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ (a \ b) =
      measureAlgebraIsometryEquiv μ a \ measureAlgebraIsometryEquiv μ b := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  obtain ⟨t, rfl⟩ := surjective_mk b
  simp only [← mk_sdiff, measureAlgebraIsometryEquiv_mk, coe_sdiff, MeasureAlgebra.mk_sdiff_mk]

/-- The equivalence with the measure algebra preserves complements. -/
@[simp]
theorem measureAlgebraIsometryEquiv_compl (a : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ aᶜ = (measureAlgebraIsometryEquiv μ a)ᶜ := by
  obtain ⟨s, rfl⟩ := surjective_mk a
  simp only [← mk_compl, measureAlgebraIsometryEquiv_mk, coe_compl, MeasureAlgebra.compl_mk]

/-- The equivalence with the measure algebra preserves symmetric differences. -/
@[simp]
theorem measureAlgebraIsometryEquiv_symmDiff (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ (a ∆ b) =
      measureAlgebraIsometryEquiv μ a ∆ measureAlgebraIsometryEquiv μ b :=
  map_symmDiff' (measureAlgebraOrderIso μ) a b

/-- The equivalence with the measure algebra preserves implications. -/
@[simp]
theorem measureAlgebraIsometryEquiv_himp (a b : SeparationQuotient (FiniteMeasuredSets μ)) :
    measureAlgebraIsometryEquiv μ (a ⇨ b) =
      measureAlgebraIsometryEquiv μ a ⇨ measureAlgebraIsometryEquiv μ b :=
  map_himp (measureAlgebraOrderIso μ) a b

@[simp]
theorem measureAlgebraIsometryEquiv_bot :
    measureAlgebraIsometryEquiv μ (⊥ : SeparationQuotient (FiniteMeasuredSets μ)) = ⊥ := by
  simp only [← mk_bot, measureAlgebraIsometryEquiv_mk, coe_bot, MeasureAlgebra.mk_empty]

@[simp]
theorem measureAlgebraIsometryEquiv_top :
    measureAlgebraIsometryEquiv μ (⊤ : SeparationQuotient (FiniteMeasuredSets μ)) = ⊤ := by
  simp only [← mk_top, measureAlgebraIsometryEquiv_mk, coe_top, MeasureAlgebra.mk_univ]

/-- The equivalence with the measure algebra preserves the measure of a class, which for a class of
finite-measure sets is its extended distance to `⊥`. As a simp lemma it also applies before the
equivalence is moved inside a Boolean operation. -/
@[simp, simp↓]
theorem measure_measureAlgebraIsometryEquiv (a : SeparationQuotient (FiniteMeasuredSets μ)) :
    (measureAlgebraIsometryEquiv μ a).measure = edist a ⊥ := by
  rw [← MeasureAlgebra.edist_bot_right, ← measureAlgebraIsometryEquiv_bot,
    (measureAlgebraIsometryEquiv μ).edist_eq]

/-- The inverse of the equivalence with the measure algebra preserves and reflects the order. Like
the following lemmas about the inverse, it applies as a simp lemma before explicit classes are
combined. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_le_iff (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm a ≤ (measureAlgebraIsometryEquiv μ).symm b ↔ a ≤ b :=
  (measureAlgebraOrderIso μ).symm.le_iff_le

/-- The inverse of the equivalence with the measure algebra preserves unions. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_sup (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm (a ⊔ b) =
      (measureAlgebraIsometryEquiv μ).symm a ⊔ (measureAlgebraIsometryEquiv μ).symm b :=
  map_sup (measureAlgebraOrderIso μ).symm a b

/-- The inverse of the equivalence with the measure algebra preserves intersections. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_inf (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm (a ⊓ b) =
      (measureAlgebraIsometryEquiv μ).symm a ⊓ (measureAlgebraIsometryEquiv μ).symm b :=
  map_inf (measureAlgebraOrderIso μ).symm a b

/-- The inverse of the equivalence with the measure algebra preserves differences. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_sdiff (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm (a \ b) =
      (measureAlgebraIsometryEquiv μ).symm a \ (measureAlgebraIsometryEquiv μ).symm b :=
  map_sdiff' (measureAlgebraOrderIso μ).symm a b

/-- The inverse of the equivalence with the measure algebra preserves complements. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_compl (a : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm aᶜ = ((measureAlgebraIsometryEquiv μ).symm a)ᶜ :=
  map_compl' (measureAlgebraOrderIso μ).symm a

/-- The inverse of the equivalence with the measure algebra preserves symmetric differences. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_symmDiff (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm (a ∆ b) =
      (measureAlgebraIsometryEquiv μ).symm a ∆ (measureAlgebraIsometryEquiv μ).symm b :=
  map_symmDiff' (measureAlgebraOrderIso μ).symm a b

/-- The inverse of the equivalence with the measure algebra preserves implications. -/
@[simp, simp↓]
theorem measureAlgebraIsometryEquiv_symm_himp (a b : MeasureAlgebra μ) :
    (measureAlgebraIsometryEquiv μ).symm (a ⇨ b) =
      (measureAlgebraIsometryEquiv μ).symm a ⇨ (measureAlgebraIsometryEquiv μ).symm b :=
  map_himp (measureAlgebraOrderIso μ).symm a b

@[simp]
theorem measureAlgebraIsometryEquiv_symm_bot : (measureAlgebraIsometryEquiv μ).symm ⊥ = ⊥ :=
  map_bot (measureAlgebraOrderIso μ).symm

@[simp]
theorem measureAlgebraIsometryEquiv_symm_top : (measureAlgebraIsometryEquiv μ).symm ⊤ = ⊤ :=
  map_top (measureAlgebraOrderIso μ).symm

/-- The inverse of the equivalence with the measure algebra preserves the measure of a class, which
for a class of finite-measure sets is its extended distance to `⊥`. -/
@[simp, simp↓]
theorem edist_measureAlgebraIsometryEquiv_symm_bot (a : MeasureAlgebra μ) :
    edist ((measureAlgebraIsometryEquiv μ).symm a) ⊥ = a.measure := by
  rw [← measure_measureAlgebraIsometryEquiv, IsometryEquiv.apply_symm_apply]

end TauCeti.FiniteMeasuredSets
