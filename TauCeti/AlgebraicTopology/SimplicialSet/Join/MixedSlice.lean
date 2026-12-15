/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Interchanging slices and coslices of simplicial sets

A map from a join determines both a diagram of cones and a diagram of cocones.
The coslice under the first and the slice over the second are isomorphic by the
associator of the join. The two projections are identified with maps on slices
or coslices induced by the projections of the inner diagrams.

The cone and cocone conversions identify the two presentations of the same join map.
The slice and coslice lifting lemmas give trivial fibrations on diagrams, used to lift
limits and colimits along the projections.

## References

* J. Lurie, *Higher Topos Theory*, proof of Proposition 1.2.13.8.
-/

public section

universe u

open CategoryTheory Simplicial MorphismProperty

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
      have hF := congrArg (· ≫ slice.π p) (coslice.homEquiv F).property
      simpa only [Category.assoc, slice.comp_π, h, (coslice.homEquiv t).property,
        join.inl_associator_inv_assoc] using hF⟩,
    coslice.hom_ext (by
      simp only [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        ← join.map_inl_id_associator_hom_assoc, Iso.hom_inv_id_assoc,
        ← slice.homEquiv_comp_coe, (coslice.homEquiv F).property, h])⟩
  invFun G := coslice.homEquiv.symm ⟨slice.homEquiv.symm
    ⟨(join.associator K X L).hom ≫ (coslice.homEquiv (slice.homEquiv G).val).val, by
      have hG := congrArg (· ≫ coslice.π r) (slice.homEquiv G).property
      simpa only [Category.assoc, coslice.comp_π, ← h, (slice.homEquiv q).property,
        join.inr_associator_hom_assoc] using hG⟩,
    slice.hom_ext (by
      simp only [slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        join.map_inl_id_associator_hom_assoc,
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

/-- On join maps the forward comparison is precomposition with the inverse associator. -/
@[simp high]
lemma homEquiv_comp_cosliceSliceIso_hom_coe
    (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) (F : X ⟶ coslice q) :
    (coslice.homEquiv (slice.homEquiv (F ≫ (cosliceSliceIso h).hom)).val).val =
      (join.associator K X L).inv ≫ (slice.homEquiv (coslice.homEquiv F).val).val := by
  have he : F ≫ (cosliceSliceIso h).hom = cosliceSliceHomEquiv h F := by
    rw [cosliceSliceIso, ← cosliceSliceHomEquiv_comp, Category.comp_id]
  simp only [he, cosliceSliceHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]

/-- On join maps the inverse comparison is precomposition with the associator. -/
@[simp high]
lemma homEquiv_comp_cosliceSliceIso_inv_coe
    (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) (G : X ⟶ slice t) :
    (slice.homEquiv (coslice.homEquiv (G ≫ (cosliceSliceIso h).inv)).val).val =
      (join.associator K X L).hom ≫ (coslice.homEquiv (slice.homEquiv G).val).val := by
  have he := homEquiv_comp_cosliceSliceIso_hom_coe h (G ≫ (cosliceSliceIso h).inv)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
  rw [he, Iso.hom_inv_id_assoc]

/-- Projection from the outer slice corresponds to mapping cocones by the inner
slice projection. -/
@[reassoc]
lemma cosliceSliceIso_hom_π (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    (cosliceSliceIso h).hom ≫ slice.π t = coslice.map (𝟙 K) (slice.π p)
      (by rw [Category.id_comp, slice.comp_π, h, (coslice.homEquiv t).property]) := by
  apply coslice.hom_ext
  have he := homEquiv_comp_cosliceSliceIso_hom_coe h (𝟙 _)
  rw [Category.id_comp] at he
  rw [slice.comp_π, coslice.homEquiv_comp_coe, he, ← join.inl_associator_hom_assoc]
  rw [← Category.id_comp (coslice.map _ _ _), coslice.homEquiv_comp_map_coe]
  simp

/-- Mapping cones by the inner coslice projection corresponds to projection from the
outer coslice. -/
@[reassoc]
lemma cosliceSliceIso_hom_map (h : (slice.homEquiv q).val = (coslice.homEquiv t).val) :
    (cosliceSliceIso h).hom ≫ slice.map (𝟙 L) (coslice.π r)
      (by rw [Category.id_comp, coslice.comp_π, ← h, (slice.homEquiv q).property]) =
        coslice.π q := by
  apply slice.hom_ext
  have he := homEquiv_comp_cosliceSliceIso_hom_coe h (𝟙 _)
  rw [Category.id_comp] at he
  rw [slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, coslice.comp_π, he]
  rw [← Category.id_comp (coslice.π q), coslice.comp_π]
  simp [join.inr_associator_inv_assoc]

/-- The outer slice projection on a simplex of the mixed slice. -/
lemma cosliceSliceIso_hom_π_app (h : (slice.homEquiv q).val = (coslice.homEquiv t).val)
    {n : ℕ} (x : (coslice q) _⦋n⦌) :
    (slice.π t).app _ ((cosliceSliceIso h).hom.app _ x) =
      (coslice.map (𝟙 K) (slice.π p)
        (by rw [Category.id_comp, slice.comp_π, h, (coslice.homEquiv t).property])).app _ x :=
  congr($(cosliceSliceIso_hom_π h).app _ x)

/-- The inner coslice projection on a simplex of the mixed slice. -/
lemma cosliceSliceIso_hom_map_app (h : (slice.homEquiv q).val = (coslice.homEquiv t).val)
    {n : ℕ} (x : (coslice q) _⦋n⦌) :
    (slice.map (𝟙 L) (coslice.π r)
        (by rw [Category.id_comp, coslice.comp_π, ← h, (slice.homEquiv q).property])).app _
      ((cosliceSliceIso h).hom.app _ x) = (coslice.π q).app _ x :=
  congr($(cosliceSliceIso_hom_map h).app _ x)

namespace slice

/-- Reinterpret a diagram of cones as a diagram of cocones on its projection.
Both describe the same map from `K ⋆ L`. -/
noncomputable def toCoslice (q : K ⟶ slice p) (hr : q ≫ π p = r) :
    L ⟶ coslice r :=
  coslice.homEquiv.symm ⟨(homEquiv q).val,
    by rw [← comp_π, hr]⟩

/-- The diagram of cocones has the original underlying join map. -/
@[simp]
lemma homEquiv_toCoslice_coe (q : K ⟶ slice p) (hr : q ≫ π p = r) :
    (coslice.homEquiv (toCoslice q hr)).val = (homEquiv q).val := by
  rw [toCoslice, Equiv.apply_symm_apply]

end slice

namespace coslice

/-- Reinterpret a diagram of cocones as a diagram of cones on its projection.
Both describe the same map from `K ⋆ L`. -/
noncomputable def toSlice (t : L ⟶ coslice r) (hp : t ≫ π r = p) :
    K ⟶ slice p :=
  slice.homEquiv.symm ⟨(homEquiv t).val,
    by rw [← comp_π, hp]⟩

/-- The diagram of cones has the original underlying join map. -/
@[simp]
lemma homEquiv_toSlice_coe (t : L ⟶ coslice r) (hp : t ≫ π r = p) :
    (slice.homEquiv (toSlice t hp)).val = (homEquiv t).val := by
  rw [toSlice, Equiv.apply_symm_apply]

end coslice

/-- Reinterpreting a diagram of cones twice recovers it. -/
@[simp]
lemma coslice.toSlice_toCoslice (q : K ⟶ slice p) (hr : q ≫ slice.π p = r) :
    coslice.toSlice (slice.toCoslice q hr)
      (by rw [coslice.comp_π, slice.homEquiv_toCoslice_coe, (slice.homEquiv q).property]) = q :=
  slice.hom_ext (by simp)

/-- Reinterpreting a diagram of cocones twice recovers it. -/
@[simp]
lemma slice.toCoslice_toSlice (t : L ⟶ coslice r) (hp : t ≫ coslice.π r = p) :
    slice.toCoslice (coslice.toSlice t hp)
      (by rw [slice.comp_π, coslice.homEquiv_toSlice_coe, (coslice.homEquiv t).property]) = t :=
  coslice.hom_ext (by simp)

/-- If `f` is a trivial fibration, so is the induced map
`slice p ⟶ slice (p ≫ f)`. -/
lemma slice.rlp_map_of_rlp_monomorphisms {f : C ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f)
    {p' : L ⟶ Y} (h : 𝟙 L ≫ p ≫ f = p') :
    (monomorphisms SSet.{u}).rlp (map (𝟙 L) f h) := by
  obtain rfl : p ≫ f = p' := by simpa using h
  intro A B j hj
  have : Mono j := hj
  exact (forall_hasLiftingProperty_map_id_iff j f).2
    (hf _ (monomorphisms.infer_property _)) p

/-- If `f` is a trivial fibration, so is the induced map
`coslice r ⟶ coslice (r ≫ f)`. -/
lemma coslice.rlp_map_of_rlp_monomorphisms {f : C ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f)
    {r' : K ⟶ Y} (h : 𝟙 K ≫ r ≫ f = r') :
    (monomorphisms SSet.{u}).rlp (map (𝟙 K) f h) := by
  obtain rfl : r ≫ f = r' := by simpa using h
  intro A B j hj
  have : Mono j := hj
  exact (forall_hasLiftingProperty_map_id_iff j f).2
    (hf _ (monomorphisms.infer_property _)) r

end SSet
