/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.MixedSlice

/-!
# Colimits in slices and limits in coslices

A cocone in a slice is colimiting if its projection is colimiting. Every specified
colimit of the projected diagram admits such a lift, so slices inherit colimits.
Dually, coslices inherit limits. No inner horn filling assumption is necessary.

For a map from a join, taking a coslice in a slice or a slice in a coslice describes
the same extension problem with two bracketings. Interchanging these operations reduces
the colimit assertion to lifting an initial vertex to a slice, and the limit assertion
to lifting a terminal vertex to a coslice. The argument works for arbitrary simplicial
sets, dropping the quasicategory hypothesis in the reference.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.13.8 and §1.2.12.
-/

public section

universe w u

open CategoryTheory Limits Simplicial MorphismProperty

namespace SSet

variable {K L C : SSet.{u}} {p : L ⟶ C} {r : K ⟶ C}
  {q : K ⟶ slice p} {t : L ⟶ coslice r}

namespace slice

/-- Any cone with initial cone point is an initial vertex of the slice. -/
theorem isInitialVertex_of_isInitialVertex_π {x : (slice p) _⦋0⦌}
    (hx : C.IsInitialVertex ((π p).app _ x)) : (slice p).IsInitialVertex x := by
  let q := yonedaEquiv.symm x
  let r := yonedaEquiv.symm ((π p).app _ x)
  let t := toCoslice q (show q ≫ π p = r by rw [yonedaEquiv_symm_comp])
  have h : (homEquiv q).val = (coslice.homEquiv t).val := by simp [t]
  rw [isInitialVertex_iff_rlp_monomorphisms_π, ← cosliceSliceIso_hom_map h,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
  exact rlp_map_of_rlp_monomorphisms ((isInitialVertex_iff_rlp_monomorphisms_π _).1 hx) _

/-- Every initial vertex of the target lifts to an initial vertex of the slice. -/
theorem exists_isInitialVertex_of_isInitialVertex (p : L ⟶ C) {x : C _⦋0⦌}
    (hx : C.IsInitialVertex x) :
    ∃ y : (slice p) _⦋0⦌, (π p).app _ y = x ∧ (slice p).IsInitialVertex y := by
  let r := yonedaEquiv.symm x
  have : IsSplitEpi (coslice.π r) :=
    isSplitEpi_of_rlp_monomorphisms ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
  let t := p ≫ section_ (coslice.π r)
  let q := coslice.toSlice t (show t ≫ coslice.π r = p by
    rw [Category.assoc, IsSplitEpi.id, Category.comp_id])
  have he : (π p).app _ (yonedaEquiv q) = x := by
    rw [← yonedaEquiv_comp, comp_π, coslice.homEquiv_toSlice_coe, (coslice.homEquiv t).property]
    exact yonedaEquiv.apply_symm_apply x
  exact ⟨_, he, isInitialVertex_of_isInitialVertex_π (by rw [he]; exact hx)⟩

end slice

namespace coslice

/-- Any cocone with terminal cocone point is a terminal vertex of the coslice. -/
theorem isTerminalVertex_of_isTerminalVertex_π {y : (coslice r) _⦋0⦌}
    (hy : C.IsTerminalVertex ((π r).app _ y)) : (coslice r).IsTerminalVertex y := by
  let t := yonedaEquiv.symm y
  let p := yonedaEquiv.symm ((π r).app _ y)
  let q := toSlice t (show t ≫ π r = p by rw [yonedaEquiv_symm_comp])
  have h : (slice.homEquiv q).val = (homEquiv t).val := by simp [q]
  rw [isTerminalVertex_iff_rlp_monomorphisms_π,
    ← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (cosliceSliceIso h).hom,
    cosliceSliceIso_hom_π h]
  exact rlp_map_of_rlp_monomorphisms ((isTerminalVertex_iff_rlp_monomorphisms_π _).1 hy) _

/-- Every terminal vertex of the target lifts to a terminal vertex of the coslice. -/
theorem exists_isTerminalVertex_of_isTerminalVertex (r : K ⟶ C) {y : C _⦋0⦌}
    (hy : C.IsTerminalVertex y) :
    ∃ x : (coslice r) _⦋0⦌, (π r).app _ x = y ∧ (coslice r).IsTerminalVertex x := by
  let p := yonedaEquiv.symm y
  have : IsSplitEpi (slice.π p) :=
    isSplitEpi_of_rlp_monomorphisms ((isTerminalVertex_iff_rlp_monomorphisms_π y).1 hy)
  let q := r ≫ section_ (slice.π p)
  let t := slice.toCoslice q (show q ≫ slice.π p = r by
    rw [Category.assoc, IsSplitEpi.id, Category.comp_id])
  have he : (π r).app _ (yonedaEquiv t) = y := by
    rw [← yonedaEquiv_comp, comp_π, slice.homEquiv_toCoslice_coe, (slice.homEquiv q).property]
    exact yonedaEquiv.apply_symm_apply y
  exact ⟨_, he, isTerminalVertex_of_isTerminalVertex_π (by rw [he]; exact hy)⟩

end coslice

namespace slice

/-- A cocone in a slice is colimiting if its projection is colimiting. -/
theorem isColimit_of_isColimit_map_π (hr : 𝟙 K ≫ q ≫ π p = r) {c : (coslice q) _⦋0⦌}
    (hc : coslice.IsColimit r ((coslice.map (𝟙 K) (π p) hr).app _ c)) :
    coslice.IsColimit q c := by
  have h : q ≫ π p = r := by simpa using hr
  let e := cosliceSliceIso (homEquiv_toCoslice_coe q h).symm
  rw [coslice.isColimit_iff, ← isInitialVertex_iff_of_iso e]
  apply isInitialVertex_of_isInitialVertex_π
  rw [cosliceSliceIso_hom_π_app]
  exact (coslice.isColimit_iff _).1 hc

/-- A chosen colimit cocone of the projected diagram lifts to a colimit cocone in
the slice with that exact projection. -/
theorem exists_map_π_eq_and_isColimit (hr : 𝟙 K ≫ q ≫ π p = r)
    {c : (coslice r) _⦋0⦌} (hc : coslice.IsColimit r c) :
    ∃ d : (coslice q) _⦋0⦌, (coslice.map (𝟙 K) (π p) hr).app _ d = c ∧
      coslice.IsColimit q d := by
  have h : q ≫ π p = r := by simpa using hr
  let e := cosliceSliceIso (homEquiv_toCoslice_coe q h).symm
  obtain ⟨d, hd, hd'⟩ := exists_isInitialVertex_of_isInitialVertex (toCoslice q h)
    ((coslice.isColimit_iff _).1 hc)
  refine ⟨e.inv.app _ d, ?_, (coslice.isColimit_iff _).2 (hd'.map_iso e.symm)⟩
  rw [← cosliceSliceIso_hom_π_app (homEquiv_toCoslice_coe q h).symm, Iso.inv_hom_id_app_apply]
  exact hd

/-- Slices of a simplicial set admitting colimits of a given size admit colimits
of the same size. The shape `L` of the defining diagram need not be `w`-small. -/
instance hasColimitsOfSize {L C : SSet.{max w u}} (p : L ⟶ C)
    [C.HasColimitsOfSize.{w}] : (slice p).HasColimitsOfSize.{w} where
  exists_isColimit _ q := by
    obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit (q ≫ π p)
    obtain ⟨d, -, hd⟩ := exists_map_π_eq_and_isColimit (q := q) (Category.id_comp _) hc
    exact ⟨d, hd⟩

end slice

namespace coslice

/-- A cone in a coslice is limiting if its projection is limiting. -/
theorem isLimit_of_isLimit_map_π (hp : 𝟙 L ≫ t ≫ π r = p) {c : (slice t) _⦋0⦌}
    (hc : slice.IsLimit p ((slice.map (𝟙 L) (π r) hp).app _ c)) :
    slice.IsLimit t c := by
  have h : t ≫ π r = p := by simpa using hp
  let e := cosliceSliceIso (homEquiv_toSlice_coe t h)
  rw [slice.isLimit_iff, ← isTerminalVertex_iff_of_iso e.symm]
  apply isTerminalVertex_of_isTerminalVertex_π
  rw [Iso.symm_hom, ← cosliceSliceIso_hom_map_app (homEquiv_toSlice_coe t h),
    Iso.inv_hom_id_app_apply]
  exact (slice.isLimit_iff _).1 hc

/-- A chosen limit cone of the projected diagram lifts to a limit cone in the coslice
with that exact projection. -/
theorem exists_map_π_eq_and_isLimit (hp : 𝟙 L ≫ t ≫ π r = p)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    ∃ d : (slice t) _⦋0⦌, (slice.map (𝟙 L) (π r) hp).app _ d = c ∧
      slice.IsLimit t d := by
  have h : t ≫ π r = p := by simpa using hp
  let e := cosliceSliceIso (homEquiv_toSlice_coe t h)
  obtain ⟨d, hd, hd'⟩ := exists_isTerminalVertex_of_isTerminalVertex (toSlice t h)
    ((slice.isLimit_iff _).1 hc)
  refine ⟨e.hom.app _ d, ?_, (slice.isLimit_iff _).2 (hd'.map_iso e)⟩
  rw [cosliceSliceIso_hom_map_app]
  exact hd

/-- Coslices of a simplicial set admitting limits of a given size admit limits
of the same size. The shape `K` of the defining diagram need not be `w`-small. -/
instance hasLimitsOfSize {K C : SSet.{max w u}} (r : K ⟶ C)
    [C.HasLimitsOfSize.{w}] : (coslice r).HasLimitsOfSize.{w} where
  exists_isLimit _ t := by
    obtain ⟨c, hc⟩ := HasLimitsOfSize.exists_isLimit (t ≫ π r)
    obtain ⟨d, -, hd⟩ := exists_map_π_eq_and_isLimit (t := t) (Category.id_comp _) hc
    exact ⟨d, hd⟩

end coslice

end SSet
