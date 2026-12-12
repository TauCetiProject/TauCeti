/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Iterated slices and coslices

Let `p : K ⟶ C` be a diagram. A diagram `q : L ⟶ C_{p/}` in its coslice corresponds to a map
`r : K ⋆ L ⟶ C` extending `p`, and the coslice of `C_{p/}` under `q` is the coslice of `C` under
`r`: maps from `X` to either are maps from the triple join of `K`, `L` and `X` to `C` that extend
`r`, with the two bracketings identified by `SSet.join.associator`. Dually, a diagram
`q : L ⟶ C_{/p}` corresponds to a map `r : L ⋆ K ⟶ C`, and the slice of `C_{/p}` over `q` is the
slice of `C` over `r`.

Under these identifications the projection `(C_{p/})_{q/} ⟶ C_{p/}` is the restriction of cocones
along `K ⟶ K ⋆ L`, and the maps induced by maps of `K`, `L` and `C` agree. This allows one to
replace lifting problems for iterated slices by lifting problems for slices over a join.

## Main definitions

* `SSet.coslice.iteratedIso q`: the isomorphism `(C_{p/})_{q/} ≅ C_{r/}`.
* `SSet.slice.iteratedIso q`: the isomorphism `(C_{/p})_{/q} ≅ C_{/r}`.

## Main results

* `SSet.coslice.homEquiv_comp_iteratedIso_hom_coe`, `SSet.slice.homEquiv_comp_iteratedIso_hom_coe`:
  the isomorphisms under the universal properties of slices and joins.
* `SSet.coslice.iteratedIso_hom_map_inl`, `SSet.slice.iteratedIso_hom_map_inr`: the projection of
  the iterated (co)slice to the (co)slice is restriction along the inclusion of `K` into the join.
* `SSet.coslice.iteratedIso_hom_map_inr`: pushing a cocone of the iterated coslice forward to `C`
  is restriction along the inclusion of `L` into the join.
* `SSet.coslice.iteratedIso_hom_π`, `SSet.slice.iteratedIso_hom_π`: the isomorphisms are compatible
  with the projections to `C`.
* `SSet.coslice.map_map_comp_iteratedIso_hom`, `SSet.slice.map_map_comp_iteratedIso_hom`: they are
  natural in `K`, `L` and `C`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and the proof of Proposition 4.2.3.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X Y K L C K' L' C' : SSet.{u}} {p : K ⟶ C} {p' : K' ⟶ C'}

namespace coslice

/-- Maps `X ⟶ (C_{p/})_{q/}` correspond to maps `K ⋆ (L ⋆ X) ⟶ C` extending the map `r : K ⋆ L ⟶ C`
given by `q`, and hence, through the associator, to maps `(K ⋆ L) ⋆ X ⟶ C` extending `r`. -/
private noncomputable def iteratedHomEquiv (q : L ⟶ coslice p) :
    (X ⟶ coslice q) ≃
      {τ : join (join K L) X ⟶ C // join.inl (join K L) X ≫ τ = (homEquiv q).val} where
  toFun F := ⟨(join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val, by
    rw [join.inl_associator_hom_assoc, ← homEquiv_comp_coe, (homEquiv F).property]⟩
  invFun τ := homEquiv.symm ⟨homEquiv.symm ⟨(join.associator K L X).inv ≫ τ.val, by
    rw [join.inl_associator_inv_assoc, τ.property, (homEquiv q).property]⟩, hom_ext (by
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.inl_associator_hom_assoc,
        Iso.hom_inv_id_assoc, τ.property])⟩
  left_inv F := hom_ext (hom_ext (by simp))
  right_inv τ := Subtype.ext (by simp)

/-- The map `(K ⋆ L) ⋆ X ⟶ C` corresponding to `F : X ⟶ (C_{p/})_{q/}` is the rebracketed map
given by two applications of `homEquiv`. -/
private lemma iteratedHomEquiv_apply_coe (q : L ⟶ coslice p) (F : X ⟶ coslice q) :
    (iteratedHomEquiv q F).val = (join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val :=
  (rfl)

/-- The map `(K ⋆ L) ⋆ X ⟶ C` corresponding to a map `X ⟶ (C_{p/})_{q/}` is natural in `X`. -/
private lemma iteratedHomEquiv_comp_coe {q : L ⟶ coslice p} (f : Y ⟶ X) (F : X ⟶ coslice q) :
    (iteratedHomEquiv q (f ≫ F)).val =
      join.map (𝟙 (join K L)) f ≫ (iteratedHomEquiv q F).val := by
  simp [iteratedHomEquiv, ← join.map_id]

/-- **Iterated coslices**: for a diagram `q : L ⟶ C_{p/}` corresponding to `r : K ⋆ L ⟶ C`, the
coslice of `C_{p/}` under `q` is the coslice `C_{r/}`. -/
noncomputable def iteratedIso (q : L ⟶ coslice p) : coslice q ≅ coslice (homEquiv q).val where
  hom := homEquiv.symm (iteratedHomEquiv q (𝟙 _))
  inv := (iteratedHomEquiv q).symm (homEquiv (𝟙 _))
  hom_inv_id := (iteratedHomEquiv q).injective (Subtype.ext (by
    rw [iteratedHomEquiv_comp_coe, Equiv.apply_symm_apply, ← homEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply]))
  inv_hom_id := hom_ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply])

/-- The map `(K ⋆ L) ⋆ X ⟶ C` corresponding to the image of `F : X ⟶ (C_{p/})_{q/}` in `C_{r/}` is
the map `K ⋆ (L ⋆ X) ⟶ C` corresponding to `F`, rebracketed. -/
@[simp high]
lemma homEquiv_comp_iteratedIso_hom_coe (q : L ⟶ coslice p) (F : X ⟶ coslice q) :
    (homEquiv (F ≫ (iteratedIso q).hom)).val =
      (join.associator K L X).hom ≫ (homEquiv (homEquiv F).val).val := by
  rw [homEquiv_comp_coe, iteratedIso, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe,
    Category.comp_id, iteratedHomEquiv_apply_coe]

-- Not `@[simp]`: the naturality of the universal property rewrites the left-hand side.
/-- The map `K ⋆ (L ⋆ X) ⟶ C` corresponding to the image of `F : X ⟶ C_{r/}` in `(C_{p/})_{q/}` is
the map `(K ⋆ L) ⋆ X ⟶ C` corresponding to `F`, rebracketed. -/
lemma homEquiv_homEquiv_comp_iteratedIso_inv_coe (q : L ⟶ coslice p)
    (F : X ⟶ coslice (homEquiv q).val) :
    (homEquiv (homEquiv (F ≫ (iteratedIso q).inv)).val).val =
      (join.associator K L X).inv ≫ (homEquiv F).val := by
  rw [Iso.eq_inv_comp, ← homEquiv_comp_iteratedIso_hom_coe, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The projection of the iterated coslice `(C_{p/})_{q/}` to `C_{p/}` is the restriction of cocones
along the inclusion of `K` into `K ⋆ L`. -/
@[reassoc]
lemma iteratedIso_hom_map_inl (q : L ⟶ coslice p) :
    (iteratedIso q).hom ≫ map (join.inl K L) (𝟙 C) (by simp [(homEquiv q).property]) = π q := by
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc]
  refine hom_ext ?_
  rw [homEquiv_comp_map_coe, homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (π q), comp_π]
  simp [join.map_inl_id_associator_hom_assoc]

/-- Under the identification of iterated coslices, pushing a cocone under `q : L ⟶ C_{p/}`
forward to `C` is restricting the corresponding cocone along the inclusion of `L` into
`K ⋆ L`. -/
@[reassoc]
lemma iteratedIso_hom_map_inr (q : L ⟶ coslice p) :
    (iteratedIso q).hom ≫ map (q := q ≫ π p) (join.inr K L) (𝟙 C) (by simp) =
      map (𝟙 L) (π p) (by simp) := by
  refine hom_ext ?_
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc, homEquiv_comp_map_coe,
    homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (map (𝟙 L) (π p) _),
    homEquiv_comp_map_coe, join.map_id, Category.id_comp, Category.comp_id, comp_π,
    ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc]

/-- The iterated coslice `(C_{p/})_{q/}` and the coslice `C_{r/}` have the same projection to
`C`. -/
@[reassoc]
lemma iteratedIso_hom_π (q : L ⟶ coslice p) : (iteratedIso q).hom ≫ π (homEquiv q).val =
    π q ≫ π p := by
  rw [← iteratedIso_hom_map_inl, Category.assoc, map_π, Category.comp_id]

/-- Let `i : K' ⟶ K`, `j : L' ⟶ L` and `g : C ⟶ C'`, and let `p'` and `q'` be the diagrams obtained
from `p` and `q`. The diagram `K' ⋆ L' ⟶ C'` corresponding to `q'` is obtained from the diagram
`K ⋆ L ⟶ C` corresponding to `q` by restriction along `i ⋆ j` and composition with `g`. -/
lemma map_comp_homEquiv_coe_comp {q : L ⟶ coslice p} {q' : L' ⟶ coslice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    join.map i j ≫ (homEquiv q).val ≫ g = (homEquiv q').val := by
  rw [← h', homEquiv_comp_coe, homEquiv_comp_map_coe, ← join.map_comp_assoc, Category.comp_id,
    Category.id_comp]

/-- The identification of iterated coslices is natural: the map `(C_{p/})_{q/} ⟶ (C'_{p'/})_{q'/}`
induced by maps `i : K' ⟶ K`, `j : L' ⟶ L` and `g : C ⟶ C'` is the map
`C_{r/} ⟶ C'_{r'/}` induced by `i ⋆ j` and `g`. For `g = 𝟙 C` these are the restriction maps. -/
@[reassoc]
lemma map_map_comp_iteratedIso_hom {q : L ⟶ coslice p} {q' : L' ⟶ coslice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    map j (map i g h) h' ≫ (iteratedIso q').hom =
      (iteratedIso q).hom ≫ map (join.map i j) g (map_comp_homEquiv_coe_comp i j g h h') := by
  rw [← Category.id_comp (map j _ _ ≫ _), ← Category.id_comp ((iteratedIso q).hom ≫ _),
    ← Category.assoc, ← Category.assoc]
  refine hom_ext ?_
  simp only [homEquiv_comp_iteratedIso_hom_coe, homEquiv_comp_map_coe]
  simp [← join.map_comp_assoc]

end coslice

namespace slice

/-- Maps `X ⟶ (C_{/p})_{/q}` correspond to maps `(X ⋆ L) ⋆ K ⟶ C` extending the map `r : L ⋆ K ⟶ C`
given by `q`, and hence, through the associator, to maps `X ⋆ (L ⋆ K) ⟶ C` extending `r`. -/
private noncomputable def iteratedHomEquiv (q : L ⟶ slice p) :
    (X ⟶ slice q) ≃
      {τ : join X (join L K) ⟶ C // join.inr X (join L K) ≫ τ = (homEquiv q).val} where
  toFun F := ⟨(join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val, by
    rw [join.inr_associator_inv_assoc, ← homEquiv_comp_coe, (homEquiv F).property]⟩
  invFun τ := homEquiv.symm ⟨homEquiv.symm ⟨(join.associator X L K).hom ≫ τ.val, by
    rw [join.inr_associator_hom_assoc, τ.property, (homEquiv q).property]⟩, hom_ext (by
      rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.inr_associator_inv_assoc,
        Iso.inv_hom_id_assoc, τ.property])⟩
  left_inv F := hom_ext (hom_ext (by simp))
  right_inv τ := Subtype.ext (by simp)

/-- The map `X ⋆ (L ⋆ K) ⟶ C` corresponding to `F : X ⟶ (C_{/p})_{/q}` is the rebracketed map
given by two applications of `homEquiv`. -/
private lemma iteratedHomEquiv_apply_coe (q : L ⟶ slice p) (F : X ⟶ slice q) :
    (iteratedHomEquiv q F).val = (join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val :=
  (rfl)

/-- The map `X ⋆ (L ⋆ K) ⟶ C` corresponding to a map `X ⟶ (C_{/p})_{/q}` is natural in `X`. -/
private lemma iteratedHomEquiv_comp_coe {q : L ⟶ slice p} (f : Y ⟶ X) (F : X ⟶ slice q) :
    (iteratedHomEquiv q (f ≫ F)).val =
      join.map f (𝟙 (join L K)) ≫ (iteratedHomEquiv q F).val := by
  simp [iteratedHomEquiv, ← join.map_id]

/-- **Iterated slices**: for a diagram `q : L ⟶ C_{/p}` corresponding to `r : L ⋆ K ⟶ C`, the slice
of `C_{/p}` over `q` is the slice `C_{/r}`. -/
noncomputable def iteratedIso (q : L ⟶ slice p) : slice q ≅ slice (homEquiv q).val where
  hom := homEquiv.symm (iteratedHomEquiv q (𝟙 _))
  inv := (iteratedHomEquiv q).symm (homEquiv (𝟙 _))
  hom_inv_id := (iteratedHomEquiv q).injective (Subtype.ext (by
    rw [iteratedHomEquiv_comp_coe, Equiv.apply_symm_apply, ← homEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply]))
  inv_hom_id := hom_ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe, Category.comp_id,
      Equiv.apply_symm_apply])

/-- The map `X ⋆ (L ⋆ K) ⟶ C` corresponding to the image of `F : X ⟶ (C_{/p})_{/q}` in `C_{/r}` is
the map `(X ⋆ L) ⋆ K ⟶ C` corresponding to `F`, rebracketed. -/
@[simp high]
lemma homEquiv_comp_iteratedIso_hom_coe (q : L ⟶ slice p) (F : X ⟶ slice q) :
    (homEquiv (F ≫ (iteratedIso q).hom)).val =
      (join.associator X L K).inv ≫ (homEquiv (homEquiv F).val).val := by
  rw [homEquiv_comp_coe, iteratedIso, Equiv.apply_symm_apply, ← iteratedHomEquiv_comp_coe,
    Category.comp_id, iteratedHomEquiv_apply_coe]

-- Not `@[simp]`: the naturality of the universal property rewrites the left-hand side.
/-- The map `(X ⋆ L) ⋆ K ⟶ C` corresponding to the image of `F : X ⟶ C_{/r}` in `(C_{/p})_{/q}` is
the map `X ⋆ (L ⋆ K) ⟶ C` corresponding to `F`, rebracketed. -/
lemma homEquiv_homEquiv_comp_iteratedIso_inv_coe (q : L ⟶ slice p)
    (F : X ⟶ slice (homEquiv q).val) :
    (homEquiv (homEquiv (F ≫ (iteratedIso q).inv)).val).val =
      (join.associator X L K).hom ≫ (homEquiv F).val := by
  rw [← Iso.inv_comp_eq, ← homEquiv_comp_iteratedIso_hom_coe, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The projection of the iterated slice `(C_{/p})_{/q}` to `C_{/p}` is the restriction of cones
along the inclusion of `K` into `L ⋆ K`. -/
@[reassoc]
lemma iteratedIso_hom_map_inr (q : L ⟶ slice p) :
    (iteratedIso q).hom ≫ map (join.inr L K) (𝟙 C) (by simp [(homEquiv q).property]) = π q := by
  rw [← Category.id_comp ((iteratedIso q).hom ≫ _), ← Category.assoc]
  refine hom_ext ?_
  rw [homEquiv_comp_map_coe, homEquiv_comp_iteratedIso_hom_coe, ← Category.id_comp (π q), comp_π]
  simp [← join.map_inl_id_associator_hom_assoc]

/-- The iterated slice `(C_{/p})_{/q}` and the slice `C_{/r}` have the same projection to `C`. -/
@[reassoc]
lemma iteratedIso_hom_π (q : L ⟶ slice p) : (iteratedIso q).hom ≫ π (homEquiv q).val =
    π q ≫ π p := by
  rw [← iteratedIso_hom_map_inr, Category.assoc, map_π, Category.comp_id]

/-- Let `i : K' ⟶ K`, `j : L' ⟶ L` and `g : C ⟶ C'`, and let `p'` and `q'` be the diagrams obtained
from `p` and `q`. The diagram `L' ⋆ K' ⟶ C'` corresponding to `q'` is obtained from the diagram
`L ⋆ K ⟶ C` corresponding to `q` by restriction along `j ⋆ i` and composition with `g`. -/
lemma map_comp_homEquiv_coe_comp {q : L ⟶ slice p} {q' : L' ⟶ slice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    join.map j i ≫ (homEquiv q).val ≫ g = (homEquiv q').val := by
  rw [← h', homEquiv_comp_coe, homEquiv_comp_map_coe, ← join.map_comp_assoc, Category.comp_id,
    Category.id_comp]

/-- The identification of iterated slices is natural: the map `(C_{/p})_{/q} ⟶ (C'_{/p'})_{/q'}`
induced by maps `i : K' ⟶ K`, `j : L' ⟶ L` and `g : C ⟶ C'` is the map
`C_{/r} ⟶ C'_{/r'}` induced by `j ⋆ i` and `g`. For `g = 𝟙 C` these are the restriction maps. -/
@[reassoc]
lemma map_map_comp_iteratedIso_hom {q : L ⟶ slice p} {q' : L' ⟶ slice p'} (i : K' ⟶ K)
    (j : L' ⟶ L) (g : C ⟶ C') (h : i ≫ p ≫ g = p') (h' : j ≫ q ≫ map i g h = q') :
    map j (map i g h) h' ≫ (iteratedIso q').hom =
      (iteratedIso q).hom ≫ map (join.map j i) g (map_comp_homEquiv_coe_comp i j g h h') := by
  rw [← Category.id_comp (map j _ _ ≫ _), ← Category.id_comp ((iteratedIso q).hom ≫ _),
    ← Category.assoc, ← Category.assoc]
  refine hom_ext ?_
  simp only [homEquiv_comp_iteratedIso_hom_coe, homEquiv_comp_map_coe]
  simp [← join.map_comp_assoc]

end slice

end SSet
