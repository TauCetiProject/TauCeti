/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.FieldTheory.Place.Completion
import TauCeti.Analysis.Complex.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Archimedean
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic

/-!
# Infinite places and archimedean places

The absolute value of a complex embedding determines a place of the underlying field.
The classification `AbsoluteValue.isEquiv_infinitePlace` identifies the image of
`NumberField.InfinitePlace.fieldPlace` with precisely the archimedean places, even for
fields transcendental over the rationals. The comparison respects restriction.

At such a place the chosen representative can be a fractional power of the usual
absolute value. The comparison of completions is therefore a continuous algebra
equivalence. For an infinite place `w`, use `w.isEquiv_rep_fieldPlace.completionEquiv`
and its `commutes` law on the base field. This equivalence transfers the real or complex
description of the completion and
local compactness to the representative used by `TauCeti.Field.Place.Completion`.
-/

public section

open NumberField TauCeti.Field

variable {K L : Type*} [Field K] [Field L]

namespace NumberField.InfinitePlace

variable (w : InfinitePlace K)

/-- The place of the underlying field defined by an infinite place. -/
noncomputable def fieldPlace : Place K :=
  Place.mk w.val w.isNontrivial

theorem fieldPlace_def : w.fieldPlace = Place.mk w.val w.isNontrivial := (rfl)

/-- The chosen representative is equivalent to the absolute value of the embedding. -/
theorem isEquiv_rep_fieldPlace : w.fieldPlace.rep.IsEquiv w.val :=
  Place.isEquiv_rep_mk _ _

@[simp]
theorem isArchimedean_fieldPlace : w.fieldPlace.IsArchimedean :=
  Place.isArchimedean_mk_iff.mpr w.not_isNonarchimedean

/-- Distinct infinite places determine distinct places of the underlying field. -/
theorem fieldPlace_injective : Function.Injective (fieldPlace (K := K)) :=
  fun _ _ h ↦ eq_iff_isEquiv.mpr (Place.mk_eq_mk.mp h)

@[simp]
theorem fieldPlace_inj {v w : InfinitePlace K} : v.fieldPlace = w.fieldPlace ↔ v = w :=
  fieldPlace_injective.eq_iff

/-- Every archimedean place comes from an infinite place. -/
theorem range_fieldPlace :
    Set.range (fieldPlace (K := K)) = {v | v.IsArchimedean} := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact u.isArchimedean_fieldPlace
  · intro hv
    have h := Place.isArchimedean_iff.mp hv
    exact ⟨v.rep.infinitePlace h,
      Place.mk_eq_iff.mpr (AbsoluteValue.isEquiv_infinitePlace h).symm⟩

/-- An infinite place restricts nontrivially along every field embedding. -/
theorem isNontrivial_comp_rep_fieldPlace (σ : L →+* K) :
    (w.fieldPlace.rep.comp σ.injective).IsNontrivial := by
  rw [fieldPlace_def, Place.isNontrivial_comp_rep_mk_iff]
  -- The value projection of the restricted infinite place is the composite absolute value.
  exact (w.comap σ).isNontrivial

/-- The comparison commutes with restriction along any field embedding. -/
@[simp]
theorem comap_fieldPlace (σ : L →+* K) (h : (w.fieldPlace.rep.comp σ.injective).IsNontrivial) :
    w.fieldPlace.comap σ h = (w.comap σ).fieldPlace := by
  simp only [fieldPlace_def, Place.comap_mk]
  -- The value projection of InfinitePlace.comap is definitionally AbsoluteValue.comp.
  rfl

/-- For an algebraic extension, the place below `w.fieldPlace` is the field place of the
restriction of `w` to the base field. -/
@[simp]
theorem under_fieldPlace [Algebra L K] [Algebra.IsAlgebraic L K] :
    w.fieldPlace.under L = (w.comap (algebraMap L K)).fieldPlace :=
  (Place.under_eq_comap L w.fieldPlace).trans
    (w.comap_fieldPlace _ (w.isNontrivial_comp_rep_fieldPlace _))

/-- The comparison identifies the two fibers of restriction above an infinite place. -/
theorem image_fieldPlace_placesOver [Algebra K L] [Algebra.IsAlgebraic K L] :
    fieldPlace '' w.placesOver L = {u : Place L | u.under K = w.fieldPlace} := by
  have hs : {u : Place L | u.under K = w.fieldPlace} ⊆ Set.range fieldPlace := by
    rw [range_fieldPlace]
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    exact (Place.isArchimedean_under_iff K).mp (hu.symm ▸ w.isArchimedean_fieldPlace)
  simpa only [Set.preimage_ofPred_eq, under_fieldPlace, fieldPlace_inj, placesOver,
    liesOver_iff_comap_eq] using Set.image_preimage_eq_of_subset hs

/-- At a real infinite place the field-place completion is topologically isomorphic to ℝ. -/
theorem isReal_iff_exists_ringEquiv_fieldPlace_completion_real :
    w.IsReal ↔ ∃ e : w.fieldPlace.Completion ≃+* ℝ, IsHomeomorph e := by
  let e := w.isEquiv_rep_fieldPlace.completionEquiv
  constructor
  · intro hw
    refine ⟨e.toAlgEquiv.toRingEquiv.trans (Completion.ringEquivRealOfIsReal hw), ?_⟩
    -- Mathlib's isometry and ring equivalence have the same underlying embedding.
    exact (e.toHomeomorph.trans (Completion.isometryEquivRealOfIsReal hw).toHomeomorph).isHomeomorph
  · rintro ⟨f, -⟩
    apply not_isComplex_iff_isReal.mp
    intro hw
    exact IsEmpty.false (f.toRingHom.comp (e.symm.toAlgEquiv.toRingEquiv.toRingHom.comp
      (Completion.ringEquivComplexOfIsComplex hw).symm.toRingHom))

/-- At a complex infinite place the field-place completion is topologically isomorphic to ℂ. -/
theorem isComplex_iff_exists_ringEquiv_fieldPlace_completion_complex :
    w.IsComplex ↔ ∃ e : w.fieldPlace.Completion ≃+* ℂ, IsHomeomorph e := by
  let e := w.isEquiv_rep_fieldPlace.completionEquiv
  constructor
  · intro hw
    refine ⟨e.toAlgEquiv.toRingEquiv.trans (Completion.ringEquivComplexOfIsComplex hw), ?_⟩
    -- As in the real case both bundled maps use the extension of the embedding.
    exact (e.toHomeomorph.trans
      (Completion.isometryEquivComplexOfIsComplex hw).toHomeomorph).isHomeomorph
  · rintro ⟨f, -⟩
    exact not_isReal_iff_isComplex.mp fun hw ↦
      hw.not_nonempty_ringEquiv_complex ⟨e.symm.toAlgEquiv.toRingEquiv.trans f⟩

end NumberField.InfinitePlace

namespace TauCeti.Field.Place

variable {v : Place K}

/-- An archimedean place is represented by an infinite place. -/
theorem isArchimedean_iff_exists_fieldPlace_eq :
    v.IsArchimedean ↔ ∃ w : InfinitePlace K, w.fieldPlace = v :=
  Set.ext_iff.mp InfinitePlace.range_fieldPlace.symm v

/-- An archimedean completion is topologically isomorphic to exactly one of ℝ and ℂ. -/
theorem IsArchimedean.xor_exists_ringEquiv_completion (hv : v.IsArchimedean) :
    Xor (∃ e : v.Completion ≃+* ℝ, IsHomeomorph e)
      (∃ e : v.Completion ≃+* ℂ, IsHomeomorph e) := by
  obtain ⟨w, rfl⟩ := isArchimedean_iff_exists_fieldPlace_eq.mp hv
  rw [← w.isReal_iff_exists_ringEquiv_fieldPlace_completion_real,
    ← w.isComplex_iff_exists_ringEquiv_fieldPlace_completion_complex,
    xor_iff_not_iff']
  exact InfinitePlace.not_isReal_iff_isComplex

/-- The completion at every archimedean place is locally compact. -/
theorem IsArchimedean.locallyCompactSpace_completion (hv : v.IsArchimedean) :
    LocallyCompactSpace v.Completion := by
  obtain ⟨w, rfl⟩ := isArchimedean_iff_exists_fieldPlace_eq.mp hv
  exact w.isEquiv_rep_fieldPlace.completionEquiv.toHomeomorph.locallyCompactSpace_iff.mpr
    (inferInstanceAs (LocallyCompactSpace w.Completion))

variable (L) [Algebra K L]

/-- Every archimedean place extends to any algebraic extension. -/
theorem IsArchimedean.exists_under_eq [Algebra.IsAlgebraic K L] (hv : v.IsArchimedean) :
    ∃ u : Place L, u.under K = v := by
  obtain ⟨w, rfl⟩ := isArchimedean_iff_exists_fieldPlace_eq.mp hv
  obtain ⟨z, rfl⟩ := InfinitePlace.comap_surjective (K := L) w
  exact ⟨z.fieldPlace, z.under_fieldPlace⟩

/-- Only finitely many places of a finite extension lie above an archimedean place. -/
theorem IsArchimedean.finite_setOf_under_eq [FiniteDimensional K L] (hv : v.IsArchimedean) :
    {u : Place L | u.under K = v}.Finite := by
  obtain ⟨w, rfl⟩ := isArchimedean_iff_exists_fieldPlace_eq.mp hv
  rw [← w.image_fieldPlace_placesOver]
  exact w.finite_placesOver.image _

end TauCeti.Field.Place
