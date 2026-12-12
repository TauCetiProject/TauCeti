/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod

/-!
# The classifying space of a product of categories

The two projections of `C × D` induce a continuous map
`TauCeti.CategoryTheory.classifyingSpace.prodMap C D : B(C × D) → BC × BD` into the ordinary
product, for categories in arbitrary universes. It is a bijection
(`TauCeti.CategoryTheory.classifyingSpace.prodMap_bijective`), and a homeomorphism when `BC` or
`BD` is locally compact (`TauCeti.CategoryTheory.classifyingSpace.isHomeomorph_prodMap`), in
particular when the nerve of `C` or of `D` has finitely many nondegenerate simplices
(`TauCeti.CategoryTheory.classifyingSpace.isHomeomorph_prodMap_of_finite`). For the arrow category
`[1] = Fin 2` this gives the cylinder `B(C × [1]) ≃ₜ BC × I`
(`TauCeti.CategoryTheory.classifyingSpace.prodFinTwoHomeomorph`).

For small categories `C` and `D` in a common universe, `prodMap C D` is the realization of the
comparison map `N(C × D) ⟶ N C ⊗ N D` of the nerve functor, an isomorphism because the nerve
functor is a right adjoint (`nerveAdjunction`), followed by the comparison map
`|N C ⊗ N D| → |N C| × |N D|`, which is bijective (`SSet.prodComparison_toTop_bijective`) and a
homeomorphism when one of the factors is locally compact (`SSet.isHomeomorph_prodComparison_toTop`).
The general case reduces to this one by lifting both categories to a common universe with
`AsSmall`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, formula (4).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Topology

universe u₁ v₁ u₂ v₂ u

namespace TauCeti.CategoryTheory.classifyingSpace

section

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- The map `B(C × D) → BC × BD` induced by the two projections of `C × D`. -/
noncomputable def prodMap :
    C(classifyingSpace (C × D), classifyingSpace C × classifyingSpace D) :=
  (mapOfFunctor (CategoryTheory.Prod.fst C D)).prodMk
    (mapOfFunctor (CategoryTheory.Prod.snd C D))

/-- The two coordinates of `prodMap C D p` are the images of `p` under the two projections. -/
@[simp] lemma prodMap_apply (p : classifyingSpace (C × D)) :
    prodMap C D p =
      (mapOfFunctor (CategoryTheory.Prod.fst C D) p,
        mapOfFunctor (CategoryTheory.Prod.snd C D) p) :=
  (rfl)

end

/-- The nerve of `C × D` is the product of the nerves of `C` and `D`, because the nerve functor is
a right adjoint (`nerveAdjunction`). -/
private noncomputable def nerveProdIso (C D : Type u) [Category.{u} C] [Category.{u} D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D :=
  prodComparisonIso nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- The first projection of `N C ⊗ N D` pulls back along `nerveProdIso C D` to the nerve of the
first projection functor: the comparison map of the nerve functor is `nerveProdIso`, and the nerve
functor sends the projections of `Cat.of C ⊗ Cat.of D` to the nerves of those of `C × D`. -/
private lemma nerveProdIso_hom_fst (C D : Type u) [Category.{u} C] [Category.{u} D] :
    (nerveProdIso C D).hom ≫ fst _ _ = nerveMap (CategoryTheory.Prod.fst C D) :=
  prodComparison_fst nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- The second projection of `N C ⊗ N D` pulls back along `nerveProdIso C D` to the nerve of the
second projection functor. -/
private lemma nerveProdIso_hom_snd (C D : Type u) [Category.{u} C] [Category.{u} D] :
    (nerveProdIso C D).hom ≫ snd _ _ = nerveMap (CategoryTheory.Prod.snd C D) :=
  prodComparison_snd nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- For small categories in a common universe, `prodMap C D` is the realization of the isomorphism
`N(C × D) ≅ N C ⊗ N D` followed by the comparison map `|N C ⊗ N D| → |N C| × |N D|`. -/
private lemma prodMap_eq_prodComparison_comp (C D : Type u) [Category.{u} C] [Category.{u} D] :
    ⇑(prodMap C D) = ⇑(prodComparison SSet.toTop (nerve C) (nerve D)) ∘
      ⇑(SSet.toTop.map (nerveProdIso C D).hom) := by
  funext p
  rw [Function.comp_apply, SSet.prodComparison_toTop_apply, prodMap_apply,
    mapOfFunctor_eq_classifyingSpaceMap, mapOfFunctor_eq_classifyingSpaceMap,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, nerveProdIso_hom_fst,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, nerveProdIso_hom_snd]

/-- `prodMap_bijective` for small categories in a common universe. -/
private lemma prodMap_bijective_of_univ (C D : Type u) [Category.{u} C] [Category.{u} D] :
    Function.Bijective (prodMap C D) := by
  rw [prodMap_eq_prodComparison_comp]
  exact (SSet.prodComparison_toTop_bijective _ _).comp
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveProdIso C D))).bijective

/-- `isHomeomorph_prodMap` for small categories in a common universe. -/
private lemma isHomeomorph_prodMap_of_univ (C D : Type u) [Category.{u} C] [Category.{u} D]
    (h : LocallyCompactSpace (classifyingSpace C) ∨ LocallyCompactSpace (classifyingSpace D)) :
    IsHomeomorph (prodMap C D) := by
  rw [prodMap_eq_prodComparison_comp]
  exact (SSet.isHomeomorph_prodComparison_toTop _ _ h).comp
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveProdIso C D))).isHomeomorph

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Lifting both factors with `AsSmall.up` and lowering them again is the identity of `C × D`. -/
private lemma prod_up_comp_prod_down :
    (AsSmall.up : C ⥤ AsSmall.{max u₂ v₂} C).prod
        (AsSmall.up : D ⥤ AsSmall.{max u₁ v₁} D) ⋙
      AsSmall.down.prod AsSmall.down = 𝟭 (C × D) :=
  rfl

/-- Lowering both factors with `AsSmall.down` and lifting them again is the identity. -/
private lemma prod_down_comp_prod_up :
    (AsSmall.down : AsSmall.{max u₂ v₂} C ⥤ C).prod
        (AsSmall.down : AsSmall.{max u₁ v₁} D ⥤ D) ⋙
      AsSmall.up.prod AsSmall.up = 𝟭 (AsSmall.{max u₂ v₂} C × AsSmall.{max u₁ v₁} D) :=
  rfl

/-- Lifting both factors to the common universe `max u₁ v₁ u₂ v₂` with `AsSmall` turns
`prodMap C D` into `prodMap` of the lifted categories. -/
private lemma prodMap_eq_comp :
    ⇑(prodMap C D) =
      ((asSmallHomeomorph.{max u₂ v₂} C).prodCongr
          (asSmallHomeomorph.{max u₁ v₁} D)).symm ∘
        prodMap (AsSmall.{max u₂ v₂} C) (AsSmall.{max u₁ v₁} D) ∘
          homeomorphOfStrictIso _ _ (prod_up_comp_prod_down C D) (prod_down_comp_prod_up C D) := by
  funext p
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.eq_symm_apply]
  obtain ⟨n, s, w, rfl⟩ := SSet.exists_toTopObjMk p
  simp only [prodMap_apply, homeomorphOfStrictIso_apply, mapOfFunctor_toTopObjMk,
    Homeomorph.coe_prodCongr, Prod.map_apply, asSmallHomeomorph_toTopObjMk, Equiv.apply_symm_apply]
  -- Both sides apply a projection and `AsSmall.up` to the same string of arrows, in either order,
  -- and the two composite functors agree definitionally.
  rfl

/-- The map `B(C × D) → BC × BD` induced by the two projections is a bijection. -/
theorem prodMap_bijective : Function.Bijective (prodMap C D) := by
  rw [prodMap_eq_comp]
  exact (Homeomorph.bijective _).comp
    ((prodMap_bijective_of_univ _ _).comp (Homeomorph.bijective _))

/-- The map `B(C × D) → BC × BD` induced by the two projections is a homeomorphism onto the
product when `BC` or `BD` is locally compact. -/
theorem isHomeomorph_prodMap
    (h : LocallyCompactSpace (classifyingSpace C) ∨ LocallyCompactSpace (classifyingSpace D)) :
    IsHomeomorph (prodMap C D) := by
  rw [prodMap_eq_comp]
  refine (Homeomorph.isHomeomorph _).comp
    ((isHomeomorph_prodMap_of_univ _ _ ?_).comp (Homeomorph.isHomeomorph _))
  exact h.imp (asSmallHomeomorph.{max u₂ v₂} C).locallyCompactSpace_iff.1
    (asSmallHomeomorph.{max u₁ v₁} D).locallyCompactSpace_iff.1

/-- The map `B(C × D) → BC × BD` induced by the two projections is a homeomorphism onto the
product when the nerve of `C` or of `D` has finitely many nondegenerate simplices. -/
theorem isHomeomorph_prodMap_of_finite (h : (nerve C).Finite ∨ (nerve D).Finite) :
    IsHomeomorph (prodMap C D) := by
  refine isHomeomorph_prodMap C D ?_
  -- A finite simplicial set has a compact Hausdorff realization.
  rcases h with h | h
  · exact .inl WeaklyLocallyCompactSpace.locallyCompactSpace
  · exact .inr WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The homeomorphism `B(C × D) ≃ₜ BC × BD` given by the two projections, when `BC` or `BD` is
locally compact. -/
noncomputable def prodHomeomorph
    (h : LocallyCompactSpace (classifyingSpace C) ∨ LocallyCompactSpace (classifyingSpace D)) :
    classifyingSpace (C × D) ≃ₜ classifyingSpace C × classifyingSpace D :=
  (isHomeomorph_prodMap C D h).homeomorph

/-- The homeomorphism `prodHomeomorph C D h` is the map `prodMap C D`. -/
@[simp] lemma prodHomeomorph_apply
    (h : LocallyCompactSpace (classifyingSpace C) ∨ LocallyCompactSpace (classifyingSpace D))
    (p : classifyingSpace (C × D)) :
    prodHomeomorph C D h p = prodMap C D p :=
  (rfl)

/-- The classifying space of `C × [1]`, for the arrow category `[1] = Fin 2`, is the cylinder
`BC × I` on `BC`. -/
noncomputable def prodFinTwoHomeomorph :
    classifyingSpace (C × Fin 2) ≃ₜ classifyingSpace C × unitInterval :=
  (prodHomeomorph C (Fin 2) (.inr WeaklyLocallyCompactSpace.locallyCompactSpace)).trans
    ((Homeomorph.refl _).prodCongr finTwoHomeomorphI)

/-- The coordinates of `prodFinTwoHomeomorph C p` are the images of `p` in `BC` and in `B[1]`,
the latter read in `I` through `finTwoHomeomorphI`. -/
@[simp] lemma prodFinTwoHomeomorph_apply (p : classifyingSpace (C × Fin 2)) :
    prodFinTwoHomeomorph C p =
      (mapOfFunctor (CategoryTheory.Prod.fst C (Fin 2)) p,
        finTwoHomeomorphI (mapOfFunctor (CategoryTheory.Prod.snd C (Fin 2)) p)) :=
  (rfl)

end TauCeti.CategoryTheory.classifyingSpace
