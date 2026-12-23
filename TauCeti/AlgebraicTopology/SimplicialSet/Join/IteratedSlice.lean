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

A family `F : A ⟶ C_{/p}` of cones over `p` is itself a diagram `A ⋆ K ⟶ C`, with cocones
`SSet.slice.under F`, and dually a family `G : B ⟶ C_{p/}` of cocones has cones
`SSet.coslice.over G`. Cocones under `F` lying over `G` and cones over `G` lying over `F` are both
maps `A ⋆ K ⋆ B ⟶ C` (`SSet.slice.under.exchange`).

## Main definitions

* `SSet.coslice.iteratedIso q`: the isomorphism `(C_{p/})_{q/} ≅ C_{r/}`.
* `SSet.slice.iteratedIso q`: the isomorphism `(C_{/p})_{/q} ≅ C_{/r}`.
* `SSet.slice.under F`, `SSet.coslice.over G`: cocones under a family of cones and cones over a
  family of cocones, with restriction maps `under.map` and `over.map` and projections `under.π` to
  `C_{p/}` and `over.π` to `C_{/p}`.
* `SSet.slice.under.exchange`: the exchange bijection, and `SSet.slice.under.toOver` its effect on
  vertices.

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

* `SSet.slice.under.objEquiv_map_app_coe`, `SSet.slice.under.objEquiv_π_app_coe`: the cocones given
  by the simplices of a restriction and of the projection `SSet.slice.under.π`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9, §2.1.2 and the proof of Proposition 4.2.3.4.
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

/-! ### Cocones under families of cones and cones over families of cocones -/

variable {A A' A'' B B' B'' : SSet.{u}}

namespace slice

/-- For a family `f : A ⟶ C_{/p}` of cones over `p : K ⟶ C`, corresponding to a map `A ⋆ K ⟶ C`,
the simplicial set of cocones under that map. Its vertices are maps `(A ⋆ K) ⋆ Δ[0] ⟶ C`. -/
noncomputable abbrev under (f : A ⟶ slice p) : SSet.{u} :=
  coslice (slice.homEquiv f).val

/-- Restriction of cocones under a family of cones along a map `θ : A' ⟶ A` of the parameters. -/
noncomputable def under.map (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under f ⟶ under f' :=
  coslice.map (join.map θ (𝟙 K)) (𝟙 C) (by rw [← h, slice.homEquiv_comp_coe, Category.comp_id])

/-- Restriction of cocones is the map of coslices induced by `θ ⋆ K`. -/
lemma under.map_def (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under.map θ h = coslice.map (join.map θ (𝟙 K)) (𝟙 C)
      (by rw [← h, slice.homEquiv_comp_coe, Category.comp_id]) :=
  (rfl)

/-- The cocone under `p` underlying a cocone under a family of cones over `p`. -/
noncomputable def under.π (f : A ⟶ slice p) : under f ⟶ coslice p :=
  coslice.map (join.inr A K) (𝟙 C) (by rw [Category.comp_id, (slice.homEquiv f).property])

/-- Restriction along `θ` depends only on `θ`, not on the proof identifying the restricted family.
-/
lemma under.map_congr {θ θ' : A' ⟶ A} (w : θ = θ') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    (h : θ ≫ f = f') : under.map θ h = under.map θ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma under.map_id (f : A ⟶ slice p) (h : 𝟙 A ≫ f = f) : under.map (𝟙 A) h = 𝟙 (under f) := by
  simp [under.map]

/-- Restrictions of cocones compose. -/
@[reassoc]
lemma under.map_comp (θ : A' ⟶ A) (θ' : A'' ⟶ A') {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    {f'' : A'' ⟶ slice p} (h : θ ≫ f = f') (h' : θ' ≫ f' = f'') :
    under.map θ h ≫ under.map θ' h' = under.map (θ' ≫ θ) (by rw [Category.assoc, h, h']) := by
  simp only [under.map, coslice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cones does not change the underlying cocone under `p`. -/
@[reassoc (attr := simp)]
lemma under.map_π (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') :
    under.map θ h ≫ under.π f' = under.π f := by
  simp only [under.map, under.π, coslice.map_comp, join.inr_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of `SSet.slice.under.map_π`. -/
lemma under.π_app_map_app (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f') {n}
    (s : (under f).obj n) : (under.π f').app _ ((under.map θ h).app _ s) = (under.π f).app _ s := by
  rw [← NatTrans.comp_app_apply, under.map_π]

/-- Restriction of cocones under an `(n + 1)`-simplex of cones to its `i`-th face. -/
noncomputable abbrev under.δ {n : ℕ} (i : Fin (n + 2)) (f : (slice p) _⦋n + 1⦌)
    {f' : (slice p) _⦋n⦌}
    (h : (slice p).δ i f = f') : under (yonedaEquiv.symm f) ⟶ under (yonedaEquiv.symm f') :=
  under.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cocone agree when the corresponding faces of the simplex do. -/
lemma under.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (slice p) _⦋n + 2⦌} {f f' : (slice p) _⦋n + 1⦌} {x : (slice p) _⦋n⦌}
    (h : (slice p).δ i F = f) (h' : (slice p).δ i' F = f') (hx : (slice p).δ j f = x)
    (hx' : (slice p).δ j' f' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (under (yonedaEquiv.symm F)).obj m) :
    (under.δ j f hx).app _ ((under.δ i F h).app _ M) =
      (under.δ j' f' hx').app _ ((under.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, under.map_comp, under.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [under.map_congr this]

end slice

namespace coslice

/-- For a family `g : B ⟶ C_{p/}` of cocones under `p : K ⟶ C`, corresponding to a map
`K ⋆ B ⟶ C`, the simplicial set of cones over that map. Its vertices are maps
`Δ[0] ⋆ (K ⋆ B) ⟶ C`. -/
noncomputable abbrev over (g : B ⟶ coslice p) : SSet.{u} :=
  slice (coslice.homEquiv g).val

/-- Restriction of cones over a family of cocones along a map `κ : B' ⟶ B` of the parameters. -/
noncomputable def over.map (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over g ⟶ over g' :=
  slice.map (join.map (𝟙 K) κ) (𝟙 C) (by rw [← h, coslice.homEquiv_comp_coe, Category.comp_id])

/-- Restriction of cones is the map of slices induced by `K ⋆ κ`. -/
lemma over.map_def (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over.map κ h = slice.map (join.map (𝟙 K) κ) (𝟙 C)
      (by rw [← h, coslice.homEquiv_comp_coe, Category.comp_id]) :=
  (rfl)

/-- The cone over `p` underlying a cone over a family of cocones under `p`. -/
noncomputable def over.π (g : B ⟶ coslice p) : over g ⟶ slice p :=
  slice.map (join.inl K B) (𝟙 C) (by rw [Category.comp_id, (coslice.homEquiv g).property])

/-- Restriction along `κ` depends only on `κ`, not on the proof identifying the restricted family.
-/
lemma over.map_congr {κ κ' : B' ⟶ B} (w : κ = κ') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    (h : κ ≫ g = g') : over.map κ h = over.map κ' (w ▸ h) := by
  subst w
  rfl

/-- Restriction along the identity is the identity. -/
@[simp]
lemma over.map_id (g : B ⟶ coslice p) (h : 𝟙 B ≫ g = g) : over.map (𝟙 B) h = 𝟙 (over g) := by
  simp [over.map]

/-- Restrictions of cones compose. -/
@[reassoc]
lemma over.map_comp (κ : B' ⟶ B) (κ' : B'' ⟶ B') {g : B ⟶ coslice p} {g' : B' ⟶ coslice p}
    {g'' : B'' ⟶ coslice p} (h : κ ≫ g = g') (h' : κ' ≫ g' = g'') :
    over.map κ h ≫ over.map κ' h' = over.map (κ' ≫ κ) (by rw [Category.assoc, h, h']) := by
  simp only [over.map, slice.map_comp, ← join.map_comp, Category.comp_id]

/-- Restriction of the family of cocones does not change the underlying cone over `p`. -/
@[reassoc (attr := simp)]
lemma over.map_π (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') :
    over.map κ h ≫ over.π g' = over.π g := by
  simp only [over.map, over.π, slice.map_comp, join.inl_map, Category.comp_id, Category.id_comp]

/-- Elementwise form of `SSet.coslice.over.map_π`. -/
lemma over.π_app_map_app (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g') {n}
    (s : (over g).obj n) : (over.π g').app _ ((over.map κ h).app _ s) = (over.π g).app _ s := by
  rw [← NatTrans.comp_app_apply, over.map_π]

/-- Restriction of cones over an `(n + 1)`-simplex of cocones to its `i`-th face. -/
noncomputable abbrev over.δ {n : ℕ} (i : Fin (n + 2)) (g : (coslice p) _⦋n + 1⦌)
    {g' : (coslice p) _⦋n⦌} (h : (coslice p).δ i g = g') :
    over (yonedaEquiv.symm g) ⟶ over (yonedaEquiv.symm g') :=
  over.map (stdSimplex.δ i) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h])

/-- Two iterated faces of a cone agree when the corresponding faces of the simplex do. -/
lemma over.δ_app_δ_app {n : ℕ} {i i' : Fin (n + 3)} {j j' : Fin (n + 2)}
    {F : (coslice p) _⦋n + 2⦌} {g g' : (coslice p) _⦋n + 1⦌} {x : (coslice p) _⦋n⦌}
    (h : (coslice p).δ i F = g) (h' : (coslice p).δ i' F = g') (hx : (coslice p).δ j g = x)
    (hx' : (coslice p).δ j' g' = x)
    (w : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ j' ≫ SimplexCategory.δ i')
    {m} (M : (over (yonedaEquiv.symm F)).obj m) :
    (over.δ j g hx).app _ ((over.δ i F h).app _ M) =
      (over.δ j' g' hx').app _ ((over.δ i' F h').app _ M) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, over.map_comp, over.map_comp]
  have : (stdSimplex.δ j ≫ stdSimplex.δ i : Δ[n] ⟶ Δ[n + 2]) =
      stdSimplex.δ j' ≫ stdSimplex.δ i' :=
    (stdSimplex.map_comp _ _).symm.trans ((congrArg _ w).trans (stdSimplex.map_comp _ _))
  rw [over.map_congr this]

/-- The family of cones over `p` underlying `v : A ⟶ over G` is the restriction of the map
`A ⋆ (K ⋆ B) ⟶ C` to `A ⋆ K`. -/
lemma over.homEquiv_comp_π_coe {G : B ⟶ coslice p} (v : A ⟶ over G) :
    (slice.homEquiv (v ≫ over.π G)).val =
      join.map (𝟙 A) (join.inl K B) ≫ (slice.homEquiv v).val := by
  rw [over.π, slice.homEquiv_comp_map_coe, Category.comp_id]

end coslice

namespace slice

open coslice

/-- The family of cocones under `p` underlying `u : B ⟶ under F` is the restriction of the map
`(A ⋆ K) ⋆ B ⟶ C` to `K ⋆ B`. -/
lemma under.homEquiv_comp_π_coe {F : A ⟶ slice p} (u : B ⟶ under F) :
    (coslice.homEquiv (u ≫ under.π F)).val =
      join.map (join.inr A K) (𝟙 B) ≫ (coslice.homEquiv u).val := by
  rw [under.π, coslice.homEquiv_comp_map_coe, Category.comp_id]

/-- The cocone given by a simplex of the restriction of `under f` along `θ` is the restriction along
`θ ⋆ K` of the cocone given by the simplex. -/
lemma under.objEquiv_map_app_coe (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p}
    (h : θ ≫ f = f') {n : SimplexCategory} (s : (under f).obj (Opposite.op n)) :
    (coslice.objEquiv ((under.map θ h).app _ s)).val =
      join.map (join.map θ (𝟙 K)) (𝟙 _) ≫ (coslice.objEquiv s).val := by
  rw [under.map_def, coslice.objEquiv_map_app_coe, Category.comp_id]

/-- The cocone under `p` underlying a simplex of `under f` is the restriction to `K` of the cocone
given by the simplex. -/
lemma under.objEquiv_π_app_coe (f : A ⟶ slice p) {n : SimplexCategory}
    (s : (under f).obj (Opposite.op n)) :
    (coslice.objEquiv ((under.π f).app _ s)).val =
      join.map (join.inr _ _) (𝟙 _) ≫ (coslice.objEquiv s).val := by
  rw [under.π, coslice.objEquiv_map_app_coe, Category.comp_id]

/-- **Cocones under cones are cones over cocones.** For `F : A ⟶ C_{/p}` and `G : B ⟶ C_{p/}`,
maps `B ⟶ under F` over `G` and maps `A ⟶ over G` over `F` are both maps `A ⋆ K ⋆ B ⟶ C`
restricting to `F` and `G`, through the associator of the join. -/
noncomputable def under.exchange {F : A ⟶ slice p} {G : B ⟶ coslice p} :
    {u : B ⟶ under F // u ≫ under.π F = G} ≃ {v : A ⟶ over G // v ≫ over.π G = F} where
  toFun u := ⟨slice.homEquiv.symm ⟨(join.associator A K B).inv ≫ (coslice.homEquiv u.val).val, by
      rw [join.inr_associator_inv_assoc, ← under.homEquiv_comp_π_coe, u.property]⟩,
    slice.hom_ext (by
      refine Eq.trans ?_ (coslice.homEquiv u.val).property
      rw [over.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inl_associator_hom_assoc, Iso.hom_inv_id_assoc])⟩
  invFun v := ⟨coslice.homEquiv.symm ⟨(join.associator A K B).hom ≫ (slice.homEquiv v.val).val, by
      rw [join.inl_associator_hom_assoc, ← over.homEquiv_comp_π_coe, v.property]⟩,
    coslice.hom_ext (by
      refine Eq.trans ?_ (slice.homEquiv v.val).property
      rw [under.homEquiv_comp_π_coe, Equiv.apply_symm_apply,
        ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc])⟩
  left_inv u := Subtype.ext (coslice.hom_ext (by simp))
  right_inv v := Subtype.ext (slice.hom_ext (by simp))

/-- Under the universal properties, `SSet.slice.under.exchange` is the associator of the join. -/
lemma under.homEquiv_exchange_coe {F : A ⟶ slice p} {G : B ⟶ coslice p}
    (u : {u : B ⟶ under F // u ≫ under.π F = G}) :
    (slice.homEquiv (under.exchange u).val).val =
      (join.associator A K B).inv ≫ (coslice.homEquiv u.val).val :=
  congrArg Subtype.val (slice.homEquiv.apply_symm_apply _)

/-- The exchange of cocones and cones is natural in both families of parameters. -/
lemma under.exchange_comp {F : A ⟶ slice p} {G : B ⟶ coslice p}
    {F' : A' ⟶ slice p}
    {G' : B' ⟶ coslice p} (θ : A' ⟶ A) (κ : B' ⟶ B) (hF : θ ≫ F = F') (hG : κ ≫ G = G')
    (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F' // u ≫ under.π F' = G'}) (h : u'.val = κ ≫ u.val ≫ under.map θ hF) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ≫ over.map κ hG := by
  refine slice.hom_ext ?_
  rw [under.homEquiv_exchange_coe, h, ← Category.assoc θ, over.map, slice.homEquiv_comp_map_coe,
    slice.homEquiv_comp_coe, under.homEquiv_exchange_coe, under.map, ← Category.assoc κ,
    coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe]
  simp only [Category.comp_id, ← join.map_associator_inv_assoc, ← join.map_comp_assoc,
    Category.id_comp]

/-- Naturality of the exchange in the family of cocones. -/
lemma under.exchange_eq_comp_map_iff {F : A ⟶ slice p} {G : B ⟶ coslice p} {G' : B' ⟶ coslice p}
    (κ : B' ⟶ B) (hG : κ ≫ G = G') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B' ⟶ under F // u ≫ under.π F = G'}) :
    (under.exchange u').val = (under.exchange u).val ≫ over.map κ hG ↔ u'.val = κ ≫ u.val := by
  have h := under.exchange_comp (𝟙 A) κ (Category.id_comp F) hG u ⟨κ ≫ u.val, by
    rw [Category.assoc, u.property, hG]⟩ (by rw [under.map_id, Category.comp_id])
  rw [Category.id_comp] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- Naturality of the exchange in the family of cones. -/
lemma under.exchange_eq_comp_iff {F : A ⟶ slice p} {F' : A' ⟶ slice p} {G : B ⟶ coslice p}
    (θ : A' ⟶ A) (hF : θ ≫ F = F') (u : {u : B ⟶ under F // u ≫ under.π F = G})
    (u' : {u : B ⟶ under F' // u ≫ under.π F' = G}) :
    (under.exchange u').val = θ ≫ (under.exchange u).val ↔ u'.val = u.val ≫ under.map θ hF := by
  have h := under.exchange_comp θ (𝟙 B) hF (Category.id_comp G) u ⟨u.val ≫ under.map θ hF, by
    rw [Category.assoc, under.map_π, u.property]⟩ (by rw [Category.id_comp])
  rw [over.map_id, Category.comp_id] at h
  rw [← h, ← Subtype.ext_iff, under.exchange.apply_eq_iff_eq, Subtype.ext_iff]

/-- A cocone `e` under a cone `x`, read as a cone over the cocone under `p` underlying `e`. -/
noncomputable def under.toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over (yonedaEquiv.symm ((under.π _).app _ e))) _⦋0⦌ :=
  yonedaEquiv (under.exchange ⟨yonedaEquiv.symm e, (yonedaEquiv_symm_comp _ _)⟩).val

/-- The map `Δ[0] ⟶ over _` given by `SSet.slice.under.toOver` is the exchange of the one given by
`e`. -/
lemma under.yonedaEquiv_symm_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    yonedaEquiv.symm (under.toOver e) =
      (under.exchange ⟨yonedaEquiv.symm e, yonedaEquiv_symm_comp _ _⟩).val :=
  yonedaEquiv.symm_apply_apply _

/-- The cone over `p` underlying `SSet.slice.under.toOver e` is the cone `x` that `e` lies under.
-/
@[simp]
lemma under.π_app_toOver {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    (over.π _).app _ (under.toOver e) = x := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, under.yonedaEquiv_symm_toOver, (under.exchange _).property]

end slice

end SSet
