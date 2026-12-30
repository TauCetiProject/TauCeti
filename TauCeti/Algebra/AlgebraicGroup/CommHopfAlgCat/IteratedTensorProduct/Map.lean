/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Reindex
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Functoriality of finite products of affine groups in the factors

A family of homomorphisms `G' i ⟶ G i` of affine groups over `R`, for `i` in a finite type, gives
the homomorphism `∏ i, G' i ⟶ ∏ i, G i`. This file defines its map of coordinate Hopf algebras,
with the laws for identities, composites and reindexing.

## Main definitions

* `CommHopfAlgCat.iteratedTensorProductMap`: the map `⨂ i, H i ⟶ ⨂ i, H' i` of a family of maps
  `H i ⟶ H' i`.

## Main results

* `CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_map`: on points, the homomorphism acts in each
  factor by its component.
* `CommHopfAlgCat.iteratedTensorProductMap_projectFactor`: naturality of the embeddings of the
  factors.
* `CommHopfAlgCat.iteratedTensorProductReindex_map`: the map of a family commutes with reindexing.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u w v

variable (R : Type u) [CommRing R] {ι κ : Type*} [Finite ι] [Finite κ]

/-- The morphism of finite tensor products of commutative Hopf algebras that a family of morphisms
of the factors gives. -/
noncomputable def iteratedTensorProductMap {H H' : ι → CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ H' i) : iteratedTensorProduct R H ⟶ iteratedTensorProduct R H' :=
  iteratedTensorProductDesc R H fun i ↦ f i ≫ includeFactor R H' i

/-- The restriction of `iteratedTensorProductMap` to the factor `i` is the morphism `f i`, followed
by the inclusion of the factor `i`. -/
@[reassoc (attr := simp)]
theorem includeFactor_iteratedTensorProductMap {H H' : ι → CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ H' i) (i : ι) :
    includeFactor R H i ≫ iteratedTensorProductMap R f = f i ≫ includeFactor R H' i :=
  includeFactor_iteratedTensorProductDesc R H _ i

/-- The map of a family of identities is the identity. -/
@[simp]
theorem iteratedTensorProductMap_id (H : ι → CommHopfAlgCat.{max u w} R) :
    iteratedTensorProductMap R (fun i ↦ 𝟙 (H i)) = 𝟙 (iteratedTensorProduct R H) :=
  iteratedTensorProduct_hom_ext R H fun i ↦ by
    rw [includeFactor_iteratedTensorProductMap, Category.id_comp, Category.comp_id]

/-- The map of a family of composites is the composite of the two maps. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductMap_comp {H H' H'' : ι → CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ H' i) (g : ∀ i, H' i ⟶ H'' i) :
    iteratedTensorProductMap R f ≫ iteratedTensorProductMap R g =
      iteratedTensorProductMap R fun i ↦ f i ≫ g i :=
  iteratedTensorProduct_hom_ext R H fun i ↦ by
    rw [includeFactor_iteratedTensorProductMap_assoc, includeFactor_iteratedTensorProductMap,
      includeFactor_iteratedTensorProductMap, Category.assoc]

/-- The embeddings of the factors are natural: on coordinate rings, `iteratedTensorProductMap`
followed by the projection to the factor `i` is this projection followed by `f i`. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductMap_projectFactor {H H' : ι → CommHopfAlgCat.{max u w} R}
    (f : ∀ i, H i ⟶ H' i) (i : ι) :
    iteratedTensorProductMap R f ≫ projectFactor R H' i = projectFactor R H i ≫ f i := by
  refine iteratedTensorProduct_hom_ext R H fun j ↦ ?_
  rw [includeFactor_iteratedTensorProductMap_assoc]
  rcases eq_or_ne j i with rfl | hj
  · rw [includeFactor_projectFactor_self, includeFactor_projectFactor_self_assoc, Category.comp_id]
  · rw [includeFactor_projectFactor_of_ne R H' hj, includeFactor_projectFactor_of_ne_assoc R H hj]
    refine hom_ext ?_
    rw [hom_comp, hom_comp, hom_ofHom, hom_ofHom, BialgHom.unitBialgHom_comp_counitBialgHom_comp,
      BialgHom.comp_unitBialgHom_comp_counitBialgHom]

/-- **The map of a family on points.** The homomorphism `∏ i, G' i ⟶ ∏ i, G i` sends a tuple `(g i)`
of points to the tuple of the images of `g i`. The rule fires before the evaluation of the tuple
at `i`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_map (A : CommAlgCat.{v} R)
    {H H' : ι → CommHopfAlgCat.{max u w} R} (f : ∀ i, H i ⟶ H' i)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H') A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H (((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map
          (iteratedTensorProductMap R f).op).app A p) i =
      ((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map (f i).op).app A
        (iteratedTensorProductPointsMulEquiv R A H' p i) := by
  refine (iteratedTensorProductPointsMulEquiv_apply R A H _ i).trans ?_
  refine (TauCeti.CommHopfAlgCat.pointsFunctor_map_comp_app_apply _ _ A p).symm.trans ?_
  rw [includeFactor_iteratedTensorProductMap]
  refine (TauCeti.CommHopfAlgCat.pointsFunctor_map_comp_app_apply _ _ A p).trans ?_
  exact congrArg _ (iteratedTensorProductPointsMulEquiv_apply R A H' p i).symm

/-- Reindexing along `f : ι → κ`, followed by the map of a family over `κ`, is the map of the
reindexed family, followed by reindexing. -/
@[reassoc]
theorem iteratedTensorProductReindex_map {H H' : κ → CommHopfAlgCat.{max u w} R}
    (g : ∀ k, H k ⟶ H' k) (f : ι → κ) :
    iteratedTensorProductReindex R H f ≫ iteratedTensorProductMap R g =
      iteratedTensorProductMap R (fun i ↦ g (f i)) ≫ iteratedTensorProductReindex R H' f :=
  iteratedTensorProduct_hom_ext R (fun i ↦ H (f i)) fun i ↦ by
    rw [includeFactor_iteratedTensorProductReindex_assoc R H f i,
      includeFactor_iteratedTensorProductMap,
      includeFactor_iteratedTensorProductMap_assoc R (fun i ↦ g (f i)) i,
      includeFactor_iteratedTensorProductReindex R H' f i]

end CommHopfAlgCat
