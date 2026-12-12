/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Colimits in slices and limits in coslices

A cocone in a slice is colimiting if its projection is colimiting. Every specified
colimit of the projected diagram admits such a lift, so slices inherit colimits.
Dually, coslices inherit limits. No inner horn filling assumption is necessary.

For a map from a join, taking a coslice in a slice or a slice in a coslice describes
the same extension problem with two bracketings. Interchanging these operations reduces
the colimit assertion to lifting an initial vertex to a slice, and the limit assertion
to lifting a terminal vertex to a coslice.
-/

public section

universe w u

open CategoryTheory Limits Simplicial MorphismProperty

namespace SSet

variable {X Y K L C : SSet.{u}} {p : L ⟶ C} {r : K ⟶ C}
  {q : K ⟶ slice p} {t : L ⟶ coslice r}

/-- Two descriptions of an extension to a triple join. On the left we map out of
`(K ⋆ X) ⋆ L`, and on the right out of `K ⋆ (X ⋆ L)`. -/
private noncomputable def cosliceSliceHomEquiv
    (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    (X ⟶ coslice q) ≃ (X ⟶ slice t) where
  toFun F := slice.homEquiv.symm ⟨coslice.homEquiv.symm
    ⟨(join.associator K X L).inv ≫ (slice.homEquiv (coslice.homEquiv F).val).val, by
      rw [join.inl_associator_inv_assoc, ← slice.comp_π, ← Category.assoc,
        (coslice.homEquiv F).property, slice.comp_π, h, (coslice.homEquiv t).property]⟩,
    coslice.hom_ext (by
      rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        ← join.map_inl_id_associator_hom_assoc, Iso.hom_inv_id_assoc,
        ← slice.homEquiv_comp_coe, (coslice.homEquiv F).property, h])⟩
  invFun G := coslice.homEquiv.symm ⟨slice.homEquiv.symm
    ⟨(join.associator K X L).hom ≫ (coslice.homEquiv (slice.homEquiv G).val).val, by
      rw [join.inr_associator_hom_assoc, ← coslice.comp_π, ← Category.assoc,
        (slice.homEquiv G).property, coslice.comp_π, ← h, (slice.homEquiv q).property]⟩,
    slice.hom_ext (by
      rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, join.map_inl_id_associator_hom_assoc,
        ← coslice.homEquiv_comp_coe, (slice.homEquiv G).property, h])⟩
  left_inv F := coslice.hom_ext (slice.hom_ext (by simp))
  right_inv G := slice.hom_ext (coslice.hom_ext (by simp))

/-- The extension correspondence is natural in the middle factor of the join. -/
private lemma cosliceSliceHomEquiv_comp
    (h : (slice.homEquiv q).val = (coslice.homEquiv t).val)
    (f : Y ⟶ X) (F : X ⟶ coslice q) :
    cosliceSliceHomEquiv h (f ≫ F) = f ≫ cosliceSliceHomEquiv h F := by
  apply slice.hom_ext
  apply coslice.hom_ext
  simp [cosliceSliceHomEquiv]

/-- A coslice of a slice and the corresponding slice of a coslice are isomorphic
when their defining diagrams present the same map on the join. -/
noncomputable def cosliceSliceIso
    (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    coslice q ≅ slice t where
  hom := cosliceSliceHomEquiv h (𝟙 _)
  inv := (cosliceSliceHomEquiv h).symm (𝟙 _)
  hom_inv_id := (cosliceSliceHomEquiv h).injective (by
    rw [cosliceSliceHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id])
  inv_hom_id := by
    rw [← cosliceSliceHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- Projection from the outer slice corresponds to mapping cocones by the inner
slice projection. -/
@[reassoc]
lemma cosliceSliceIso_hom_π (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    (cosliceSliceIso h).hom ≫ slice.π t = coslice.map (𝟙 K) (slice.π p)
      (by rw [Category.id_comp, slice.comp_π, h, (coslice.homEquiv t).property]) := by
  apply coslice.hom_ext
  rw [slice.comp_π, coslice.homEquiv_comp_coe, cosliceSliceIso]
  simp only [cosliceSliceHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  rw [← join.inl_associator_hom_assoc, Iso.hom_inv_id_assoc, ← slice.comp_π,
    ← Category.id_comp (coslice.map _ _ _), coslice.homEquiv_comp_map_coe,
    join.map_id, Category.id_comp]

/-- Mapping cones by the inner coslice projection corresponds to projection from the
outer coslice. -/
@[reassoc]
lemma cosliceSliceIso_hom_map (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    (cosliceSliceIso h).hom ≫ slice.map (𝟙 L) (coslice.π r)
      (by rw [Category.id_comp, coslice.comp_π, ← h, (slice.homEquiv q).property]) =
        coslice.π q := by
  apply slice.hom_ext
  rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, cosliceSliceIso]
  simp only [cosliceSliceHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  rw [coslice.comp_π, Equiv.apply_symm_apply, join.inr_associator_inv_assoc,
    ← Category.id_comp (coslice.π q), coslice.comp_π, slice.homEquiv_comp_coe]

namespace slice

/-- Reinterpret a diagram of cones as a diagram of cocones on its projection.
Both describe the same map from `K ⋆ L`. -/
noncomputable def toCoslice (q : K ⟶ slice p) (hr : 𝟙 K ≫ q ≫ π p = r) :
    L ⟶ coslice r :=
  coslice.homEquiv.symm ⟨(homEquiv q).val,
    by rw [← comp_π, ← hr, Category.id_comp]⟩

/-- The diagram of cocones has the original underlying join map. -/
@[simp]
lemma homEquiv_toCoslice_coe (q : K ⟶ slice p) (hr : 𝟙 K ≫ q ≫ π p = r) :
    (coslice.homEquiv (toCoslice q hr)).val = (homEquiv q).val := by
  rw [toCoslice, Equiv.apply_symm_apply]

end slice

namespace coslice

/-- Reinterpret a diagram of cocones as a diagram of cones on its projection.
Both describe the same map from `K ⋆ L`. -/
noncomputable def toSlice (t : L ⟶ coslice r) (hp : 𝟙 L ≫ t ≫ π r = p) :
    K ⟶ slice p :=
  slice.homEquiv.symm ⟨(homEquiv t).val,
    by rw [← comp_π, ← hp, Category.id_comp]⟩

/-- The diagram of cones has the original underlying join map. -/
@[simp]
lemma homEquiv_toSlice_coe (t : L ⟶ coslice r) (hp : 𝟙 L ≫ t ≫ π r = p) :
    (slice.homEquiv (toSlice t hp)).val = (homEquiv t).val := by
  rw [toSlice, Equiv.apply_symm_apply]

end coslice

namespace slice

/-- A trivial fibration sends the slice over a diagram to the slice over its image
by a trivial fibration. -/
lemma rlp_map_of_rlp_monomorphisms {f : C ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f)
    {p' : L ⟶ Y} (h : 𝟙 L ≫ p ≫ f = p') :
    (monomorphisms SSet.{u}).rlp (map (𝟙 L) f h) := by
  obtain rfl : p ≫ f = p' := by simpa using h
  intro A B j hj
  have : Mono j := hj
  exact (forall_hasLiftingProperty_map_id_iff j f).2
    (hf _ (monomorphisms.infer_property _)) p

/-- Any cone with initial cone point is an initial vertex of the slice. -/
theorem isInitialVertex_of_isInitialVertex_π {x : (slice p) _⦋0⦌}
    (hx : C.IsInitialVertex ((π p).app _ x)) : (slice p).IsInitialVertex x := by
  let q := yonedaEquiv.symm x
  let r := yonedaEquiv.symm ((π p).app _ x)
  let t := toCoslice q (show 𝟙 _ ≫ q ≫ π p = r by rw [Category.id_comp, yonedaEquiv_symm_comp])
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
  let q := coslice.toSlice t (show 𝟙 _ ≫ t ≫ coslice.π r = p by
    rw [Category.id_comp, Category.assoc, IsSplitEpi.id, Category.comp_id])
  have he : (π p).app _ (yonedaEquiv q) = x := by
    rw [← yonedaEquiv_comp, comp_π, coslice.homEquiv_toSlice_coe, (coslice.homEquiv t).property]
    exact yonedaEquiv.apply_symm_apply x
  exact ⟨_, he, isInitialVertex_of_isInitialVertex_π (by rw [he]; exact hx)⟩

end slice

namespace coslice

/-- A trivial fibration sends the coslice under a diagram to the coslice under its
image by a trivial fibration. -/
lemma rlp_map_of_rlp_monomorphisms {f : C ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f)
    {r' : K ⟶ Y} (h : 𝟙 K ≫ r ≫ f = r') :
    (monomorphisms SSet.{u}).rlp (map (𝟙 K) f h) := by
  obtain rfl : r ≫ f = r' := by simpa using h
  intro A B j hj
  have : Mono j := hj
  exact (forall_hasLiftingProperty_map_id_iff j f).2
    (hf _ (monomorphisms.infer_property _)) r

/-- Any cocone with terminal cocone point is a terminal vertex of the coslice. -/
theorem isTerminalVertex_of_isTerminalVertex_π {y : (coslice r) _⦋0⦌}
    (hy : C.IsTerminalVertex ((π r).app _ y)) : (coslice r).IsTerminalVertex y := by
  let t := yonedaEquiv.symm y
  let p := yonedaEquiv.symm ((π r).app _ y)
  let q := toSlice t (show 𝟙 _ ≫ t ≫ π r = p by rw [Category.id_comp, yonedaEquiv_symm_comp])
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
  let t := slice.toCoslice q (show 𝟙 _ ≫ q ≫ slice.π p = r by
    rw [Category.id_comp, Category.assoc, IsSplitEpi.id, Category.comp_id])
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
  let e := cosliceSliceIso (homEquiv_toCoslice_coe q hr).symm
  rw [coslice.isColimit_iff, ← isInitialVertex_iff_of_iso e]
  apply isInitialVertex_of_isInitialVertex_π
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, cosliceSliceIso_hom_π]
  exact (coslice.isColimit_iff _).1 hc

/-- A chosen colimit cocone of the projected diagram lifts to a colimit cocone in
the slice with that exact projection. -/
theorem exists_isColimit_of_isColimit_map_π (hr : 𝟙 K ≫ q ≫ π p = r)
    {c : (coslice r) _⦋0⦌} (hc : coslice.IsColimit r c) :
    ∃ d : (coslice q) _⦋0⦌, (coslice.map (𝟙 K) (π p) hr).app _ d = c ∧
      coslice.IsColimit q d := by
  let e := cosliceSliceIso (homEquiv_toCoslice_coe q hr).symm
  obtain ⟨d, hd, hd'⟩ := exists_isInitialVertex_of_isInitialVertex (toCoslice q hr)
    ((coslice.isColimit_iff _).1 hc)
  refine ⟨e.inv.app _ d, ?_, (coslice.isColimit_iff _).2 (hd'.map_iso e.symm)⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← cosliceSliceIso_hom_π (homEquiv_toCoslice_coe q hr).symm, Iso.inv_hom_id_assoc]
  exact hd

/-- Slices of a simplicial set admitting colimits of a given size admit colimits
of the same size, with no bound on the size of the sliced diagram. -/
instance hasColimitsOfSize {L C : SSet.{max w u}} (p : L ⟶ C)
    [C.HasColimitsOfSize.{w}] : (slice p).HasColimitsOfSize.{w} where
  exists_isColimit _ q := by
    obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit (q ≫ π p)
    obtain ⟨d, -, hd⟩ := exists_isColimit_of_isColimit_map_π (q := q) (Category.id_comp _) hc
    exact ⟨d, hd⟩

end slice

namespace coslice

/-- A cone in a coslice is limiting if its projection is limiting. -/
theorem isLimit_of_isLimit_map_π (hp : 𝟙 L ≫ t ≫ π r = p) {c : (slice t) _⦋0⦌}
    (hc : slice.IsLimit p ((slice.map (𝟙 L) (π r) hp).app _ c)) :
    slice.IsLimit t c := by
  let e := cosliceSliceIso (homEquiv_toSlice_coe t hp)
  rw [slice.isLimit_iff, ← isTerminalVertex_iff_of_iso e.symm]
  apply isTerminalVertex_of_isTerminalVertex_π
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← cosliceSliceIso_hom_map (homEquiv_toSlice_coe t hp), Iso.symm_hom, Iso.inv_hom_id_assoc]
  exact (slice.isLimit_iff _).1 hc

/-- A chosen limit cone of the projected diagram lifts to a limit cone in the coslice
with that exact projection. -/
theorem exists_isLimit_of_isLimit_map_π (hp : 𝟙 L ≫ t ≫ π r = p)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    ∃ d : (slice t) _⦋0⦌, (slice.map (𝟙 L) (π r) hp).app _ d = c ∧
      slice.IsLimit t d := by
  let e := cosliceSliceIso (homEquiv_toSlice_coe t hp)
  obtain ⟨d, hd, hd'⟩ := exists_isTerminalVertex_of_isTerminalVertex (toSlice t hp)
    ((slice.isLimit_iff _).1 hc)
  refine ⟨e.hom.app _ d, ?_, (slice.isLimit_iff _).2 (hd'.map_iso e)⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, cosliceSliceIso_hom_map]
  exact hd

/-- Coslices of a simplicial set admitting limits of a given size admit limits
of the same size, with no bound on the size of the diagram under consideration. -/
instance hasLimitsOfSize {K C : SSet.{max w u}} (r : K ⟶ C)
    [C.HasLimitsOfSize.{w}] : (coslice r).HasLimitsOfSize.{w} where
  exists_isLimit _ t := by
    obtain ⟨c, hc⟩ := HasLimitsOfSize.exists_isLimit (t ≫ π r)
    obtain ⟨d, -, hd⟩ := exists_isLimit_of_isLimit_map_π (t := t) (Category.id_comp _) hc
    exact ⟨d, hd⟩

end coslice

end SSet
