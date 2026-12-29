/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod
public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CompactlyGenerated
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod
import TauCeti.CategoryTheory.Category.ULift
import TauCeti.Topology.Category.TopCat.Monoidal

/-!
# The classifying space of a product of categories

The two projections of `C × D` induce a continuous map
`TauCeti.CategoryTheory.classifyingSpace.prodMap C D : B(C × D) → BC × BD` into the ordinary
product, for categories in arbitrary universes. It is a bijection
(`TauCeti.CategoryTheory.classifyingSpace.prodMap_bijective`), and a homeomorphism when `BC` or
`BD` is locally compact (`TauCeti.CategoryTheory.classifyingSpace.isHomeomorph_prodMap`), in
particular when the nerve of `C` or of `D` has finitely many nondegenerate simplices
(`TauCeti.CategoryTheory.classifyingSpace.isHomeomorph_prodMap_of_nerve_finite`). For the arrow
category `[1] = Fin 2` this gives the cylinder `B(C × [1]) ≃ₜ BC × I`
(`TauCeti.CategoryTheory.classifyingSpace.prodFinTwoHomeomorph`). It sends the objects `(X, 0)` and
`(X, 1)` to the two ends of the segment over the vertex of `X`, and its inverse restricts on the
two ends to the maps induced by the inclusions `X ↦ (X, 0)` and `X ↦ (X, 1)` of `C` into `C × [1]`.

Without any finiteness hypothesis, `prodMap C D` is a weak homotopy equivalence
(`TauCeti.CategoryTheory.classifyingSpace.isWeakHomotopyEquivalence_prodMap`), so the homotopy
groups of `B(C × D)` are the products of those of `BC` and of `BD`.

For small categories `C` and `D` in a common universe, `prodMap C D` is the realization of the
isomorphism `CategoryTheory.nerve.prodIso C D : N(C × D) ≅ N C ⊗ N D` followed by the comparison
map `|N C ⊗ N D| → |N C| × |N D|`
(`TauCeti.CategoryTheory.classifyingSpace.prodMap_eq_prodComparison_comp`). The comparison map is
bijective (`SSet.prodComparison_toTop_bijective`) and a homeomorphism when one of the factors is
locally compact (`SSet.isHomeomorph_prodComparison_toTop`). The general case reduces to this one by
lifting both categories to a common universe with `AsSmall`: lifting the two factors of a product
and lowering them again is strictly the identity (`CategoryTheory.AsSmall.prod_up_comp_prod_down`,
`CategoryTheory.AsSmall.prod_down_comp_prod_up`).

As an application, the homotopies of classifying spaces induced by natural transformations respect
vertical composition: the homotopy induced by `η` followed by the one induced by `θ` is homotopic,
relative to the ends, to the one induced by `η ≫ θ`
(`CategoryTheory.NatTrans.classifyingSpaceHomotopy_trans_homotopic`). The composable pair is a
functor `[2] × C ⥤ D`, and `B([2] × C)` is the product of a contractible space with `BC`. The
homotopy induced by a pair of natural transformations into a product projects to the homotopies
induced by its two components
(`TauCeti.CategoryTheory.classifyingSpace.mapOfFunctor_fst_classifyingSpaceHomotopy_prod'`,
`TauCeti.CategoryTheory.classifyingSpace.mapOfFunctor_snd_classifyingSpaceHomotopy_prod'`).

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

/-- For small categories in a common universe, `prodMap C D` is the realization of the isomorphism
`nerve.prodIso C D : N(C × D) ≅ N C ⊗ N D` followed by the comparison map
`|N C ⊗ N D| → |N C| × |N D|`. -/
theorem prodMap_eq_prodComparison_comp (C D : Type u) [Category.{u} C] [Category.{u} D] :
    ⇑(prodMap C D) = ⇑(prodComparison SSet.toTop (nerve C) (nerve D)) ∘
      ⇑(SSet.toTop.map (nerve.prodIso C D).hom) := by
  funext p
  -- Each coordinate is a projection equation of `nerve.prodIso C D`, realized and evaluated at `p`.
  have hfst := ConcreteCategory.congr_hom (SSet.toTop.congr_map (nerve.prodIso_hom_fst C D)) p
  have hsnd := ConcreteCategory.congr_hom (SSet.toTop.congr_map (nerve.prodIso_hom_snd C D)) p
  rw [Functor.map_comp, ConcreteCategory.comp_apply] at hfst hsnd
  rw [Function.comp_apply, TopCat.prodComparison_apply, prodMap_apply,
    mapOfFunctor_eq_classifyingSpaceMap, mapOfFunctor_eq_classifyingSpaceMap, hfst, hsnd]

/-- `prodMap_bijective` for small categories in a common universe. -/
private lemma prodMap_bijective_of_univ (C D : Type u) [Category.{u} C] [Category.{u} D] :
    Function.Bijective (prodMap C D) := by
  rw [prodMap_eq_prodComparison_comp]
  exact (SSet.prodComparison_toTop_bijective _ _).comp
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerve.prodIso C D))).bijective

/-- `isHomeomorph_prodMap` for small categories in a common universe. -/
private lemma isHomeomorph_prodMap_of_univ (C D : Type u) [Category.{u} C] [Category.{u} D]
    (h : LocallyCompactSpace (classifyingSpace C) ∨ LocallyCompactSpace (classifyingSpace D)) :
    IsHomeomorph (prodMap C D) := by
  rw [prodMap_eq_prodComparison_comp]
  exact (SSet.isHomeomorph_prodComparison_toTop _ _ h).comp
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerve.prodIso C D))).isHomeomorph

/-- `isWeakHomotopyEquivalence_prodMap` for small categories in a common universe. -/
private lemma isWeakHomotopyEquivalence_prodMap_of_univ (C D : Type u) [Category.{u} C]
    [Category.{u} D] : (prodMap C D).IsWeakHomotopyEquivalence := by
  have h : prodMap C D = (prodComparison SSet.toTop (nerve C) (nerve D)).hom.comp
      (TopCat.homeoOfIso (SSet.toTop.mapIso (nerve.prodIso C D))).toContinuousMap :=
    DFunLike.coe_injective (prodMap_eq_prodComparison_comp C D)
  rw [h]
  exact (SSet.isWeakHomotopyEquivalence_prodComparison_toTop _ _).comp
    (Homeomorph.isWeakHomotopyEquivalence _)

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Lifting both factors to the common universe `max u₁ v₁ u₂ v₂` with `AsSmall` turns
`prodMap C D` into `prodMap` of the lifted categories. -/
private lemma prodMap_eq_comp :
    ⇑(prodMap C D) =
      ((asSmallHomeomorph.{max u₂ v₂} C).prodCongr
          (asSmallHomeomorph.{max u₁ v₁} D)).symm ∘
        prodMap (AsSmall.{max u₂ v₂} C) (AsSmall.{max u₁ v₁} D) ∘
          homeomorphOfStrictIso _ _ (AsSmall.prod_up_comp_prod_down C D)
            (AsSmall.prod_down_comp_prod_up C D) := by
  -- Lifting a coordinate of `C × D` with `AsSmall.up` commutes strictly with the projections: both
  -- composites send `(X, Y)` to the lift of `X` (resp. `Y`), and act on morphisms likewise.
  have hfst : CategoryTheory.Prod.fst C D ⋙ (AsSmall.up : C ⥤ AsSmall.{max u₂ v₂} C) =
      (AsSmall.up : C ⥤ AsSmall.{max u₂ v₂} C).prod (AsSmall.up : D ⥤ AsSmall.{max u₁ v₁} D) ⋙
        CategoryTheory.Prod.fst _ _ :=
    rfl
  have hsnd : CategoryTheory.Prod.snd C D ⋙ (AsSmall.up : D ⥤ AsSmall.{max u₁ v₁} D) =
      (AsSmall.up : C ⥤ AsSmall.{max u₂ v₂} C).prod (AsSmall.up : D ⥤ AsSmall.{max u₁ v₁} D) ⋙
        CategoryTheory.Prod.snd _ _ :=
    rfl
  funext p
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.eq_symm_apply,
    homeomorphOfStrictIso_apply, prodMap_apply, prodMap_apply]
  simp only [Homeomorph.coe_prodCongr, Prod.map_apply, asSmallHomeomorph_apply_eq_mapOfFunctor,
    ← ContinuousMap.comp_apply, ← mapOfFunctor_comp, hfst, hsnd]

/-- The map `B(C × D) → BC × BD` induced by the two projections is a bijection. -/
theorem prodMap_bijective : Function.Bijective (prodMap C D) := by
  rw [prodMap_eq_comp]
  exact (Homeomorph.bijective _).comp
    ((prodMap_bijective_of_univ _ _).comp (Homeomorph.bijective _))

/-- **The classifying space of a product is weakly equivalent to the product.** The map
`B(C × D) → BC × BD` induced by the two projections is a weak homotopy equivalence, for all
categories `C` and `D`. -/
theorem isWeakHomotopyEquivalence_prodMap : (prodMap C D).IsWeakHomotopyEquivalence := by
  have h : prodMap C D =
      ((asSmallHomeomorph.{max u₂ v₂} C).prodCongr
          (asSmallHomeomorph.{max u₁ v₁} D)).symm.toContinuousMap.comp
        ((prodMap (AsSmall.{max u₂ v₂} C) (AsSmall.{max u₁ v₁} D)).comp
          (homeomorphOfStrictIso _ _ (AsSmall.prod_up_comp_prod_down C D)
            (AsSmall.prod_down_comp_prod_up C D)).toContinuousMap) :=
    DFunLike.coe_injective (prodMap_eq_comp C D)
  rw [h, Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff]
  exact isWeakHomotopyEquivalence_prodMap_of_univ _ _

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
theorem isHomeomorph_prodMap_of_nerve_finite (h : (nerve C).Finite ∨ (nerve D).Finite) :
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

/-- The cylinder `B(C × [1]) ≃ₜ BC × I` sends the object `(X, 0)` to the bottom end of the segment
over the vertex of `X`. -/
theorem prodFinTwoHomeomorph_vertex_zero (X : C) :
    prodFinTwoHomeomorph C (vertex (X, (0 : Fin 2))) = (vertex X, 0) := by
  simp

/-- The cylinder `B(C × [1]) ≃ₜ BC × I` sends the object `(X, 1)` to the top end of the segment
over the vertex of `X`. -/
theorem prodFinTwoHomeomorph_vertex_one (X : C) :
    prodFinTwoHomeomorph C (vertex (X, (1 : Fin 2))) = (vertex X, 1) := by
  simp

/-- The inverse of the cylinder `B(C × [1]) ≃ₜ BC × I` sends the point `(p, 0)` of the bottom end
to the image of `p` under the map induced by the inclusion `X ↦ (X, 0)` of `C` into `C × [1]`. -/
@[simp] lemma prodFinTwoHomeomorph_symm_apply_zero (p : classifyingSpace C) :
    (prodFinTwoHomeomorph C).symm (p, 0) =
      mapOfFunctor (CategoryTheory.Prod.sectL C (0 : Fin 2)) p := by
  -- The inclusion at `0` followed by the two projections is the identity functor of `C` and the
  -- constant functor at `0`, on objects and on morphisms.
  have hfst : CategoryTheory.Prod.sectL C (0 : Fin 2) ⋙ CategoryTheory.Prod.fst C (Fin 2) = 𝟭 C :=
    rfl
  have hsnd : CategoryTheory.Prod.sectL C (0 : Fin 2) ⋙ CategoryTheory.Prod.snd C (Fin 2) =
      (Functor.const C).obj 0 :=
    rfl
  rw [Homeomorph.symm_apply_eq]
  simp only [prodFinTwoHomeomorph_apply, ← ContinuousMap.comp_apply, ← mapOfFunctor_comp, hfst,
    hsnd, mapOfFunctor_id, mapOfFunctor_const, ContinuousMap.id_apply, ContinuousMap.const_apply,
    finTwoHomeomorphI_vertex_zero]

/-- The inverse of the cylinder `B(C × [1]) ≃ₜ BC × I` sends the point `(p, 1)` of the top end to
the image of `p` under the map induced by the inclusion `X ↦ (X, 1)` of `C` into `C × [1]`. -/
@[simp] lemma prodFinTwoHomeomorph_symm_apply_one (p : classifyingSpace C) :
    (prodFinTwoHomeomorph C).symm (p, 1) =
      mapOfFunctor (CategoryTheory.Prod.sectL C (1 : Fin 2)) p := by
  -- The inclusion at `1` followed by the two projections is the identity functor of `C` and the
  -- constant functor at `1`, on objects and on morphisms.
  have hfst : CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ CategoryTheory.Prod.fst C (Fin 2) = 𝟭 C :=
    rfl
  have hsnd : CategoryTheory.Prod.sectL C (1 : Fin 2) ⋙ CategoryTheory.Prod.snd C (Fin 2) =
      (Functor.const C).obj 1 :=
    rfl
  rw [Homeomorph.symm_apply_eq]
  simp only [prodFinTwoHomeomorph_apply, ← ContinuousMap.comp_apply, ← mapOfFunctor_comp, hfst,
    hsnd, mapOfFunctor_id, mapOfFunctor_const, ContinuousMap.id_apply, ContinuousMap.const_apply,
    finTwoHomeomorphI_vertex_one]

end TauCeti.CategoryTheory.classifyingSpace

/-! ### Homotopies of maps into a product -/

namespace TauCeti.CategoryTheory.classifyingSpace

/-- The homotopy induced by a pair `NatTrans.prod' α β` of natural transformations lies over the
homotopy induced by its first component `α`. Here the universes of the target of `α` are at least
those of the target of `β`, so that it and the product have the same universes. -/
lemma mapOfFunctor_fst_classifyingSpaceHomotopy_prod'
    {A B : Type (max u₁ u₂)} [Category.{max v₁ v₂} A] [Category.{max v₁ v₂} B]
    {E : Type u₂} [Category.{v₂} E] {F G : A ⥤ B} {H K : A ⥤ E} (α : F ⟶ G) (β : H ⟶ K)
    (t : unitInterval) (p : classifyingSpace A) :
    mapOfFunctor (CategoryTheory.Prod.fst B E)
      ((NatTrans.prod' α β).classifyingSpaceHomotopy (t, p)) =
      α.classifyingSpaceHomotopy (t, p) := by
  -- By definition, `Functor.prod'` followed by the projection is its first component.
  have h : Functor.whiskerRight (NatTrans.prod' α β) (CategoryTheory.Prod.fst B E) = α := by
    ext; simp
  rw [mapOfFunctor_eq_classifyingSpaceMap]
  exact (NatTrans.classifyingSpaceHomotopy_whiskerRight_apply _ _ t p).symm.trans (by rw [h])

/-- The homotopy induced by a pair `NatTrans.prod' α β` of natural transformations lies over the
homotopy induced by its second component `β`. Here the universes of the target of `β` are at least
those of the target of `α`, so that it and the product have the same universes. -/
lemma mapOfFunctor_snd_classifyingSpaceHomotopy_prod'
    {A B : Type (max u₁ u₂)} [Category.{max v₁ v₂} A] [Category.{max v₁ v₂} B]
    {W : Type u₁} [Category.{v₁} W] {F G : A ⥤ W} {H K : A ⥤ B} (α : F ⟶ G) (β : H ⟶ K)
    (t : unitInterval) (p : classifyingSpace A) :
    mapOfFunctor (CategoryTheory.Prod.snd W B)
      ((NatTrans.prod' α β).classifyingSpaceHomotopy (t, p)) =
      β.classifyingSpaceHomotopy (t, p) := by
  -- By definition, `Functor.prod'` followed by the projection is its second component.
  have h : Functor.whiskerRight (NatTrans.prod' α β) (CategoryTheory.Prod.snd W B) = β := by
    ext; simp
  rw [mapOfFunctor_eq_classifyingSpaceMap]
  exact (NatTrans.classifyingSpaceHomotopy_whiskerRight_apply _ _ t p).symm.trans (by rw [h])

end TauCeti.CategoryTheory.classifyingSpace

/-! ### Vertical composition of natural transformations -/

namespace CategoryTheory.NatTrans

open TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace unitInterval

universe v

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The composition law for transformations into `[2] × C` that are the identity in the second
factor. In `B([2] × C) ≃ₜ B[2] × BC` their homotopies are constant in the second factor, and the
first factor is contractible. -/
private lemma classifyingSpaceHomotopy_prod'_trans_homotopic {F G H : C ⥤ Fin 3} (α : F ⟶ G)
    (β : G ⟶ H) :
    ((prod' α (𝟙 (𝟭 C))).classifyingSpaceHomotopy.trans
      (prod' β (𝟙 (𝟭 C))).classifyingSpaceHomotopy).Homotopic
      (prod' (α ≫ β) (𝟙 (𝟭 C))).classifyingSpaceHomotopy := by
  let e := prodHomeomorph (Fin 3) C (.inl WeaklyLocallyCompactSpace.locallyCompactSpace)
  let q : C(classifyingSpace (Fin 3 × C), classifyingSpace (Fin 3)) :=
    mapOfFunctor (CategoryTheory.Prod.fst (Fin 3) C)
  obtain ⟨K, h₀, h₁⟩ := ContinuousMap.Homotopy.homotopic_iff_exists.1 <|
    ContinuousMap.Homotopy.homotopic_of_contractibleSpace
      ((ContinuousMap.Homotopy.refl q).comp
        ((prod' α (𝟙 (𝟭 C))).classifyingSpaceHomotopy.trans
          (prod' β (𝟙 (𝟭 C))).classifyingSpaceHomotopy))
      ((ContinuousMap.Homotopy.refl q).comp
        (prod' (α ≫ β) (𝟙 (𝟭 C))).classifyingSpaceHomotopy)
  have he (z : classifyingSpace (Fin 3 × C)) (p : classifyingSpace C)
      (hz : mapOfFunctor (CategoryTheory.Prod.snd (Fin 3) C) z = p) : e.symm (q z, p) = z := by
    rw [Homeomorph.symm_apply_eq, prodHomeomorph_apply, prodMap_apply, hz]
  have hsnd {F' G' : C ⥤ Fin 3} (γ : F' ⟶ G') (t : I) (p : classifyingSpace C) :
      mapOfFunctor (CategoryTheory.Prod.snd (Fin 3) C)
        ((prod' γ (𝟙 (𝟭 C))).classifyingSpaceHomotopy (t, p)) = p := by
    simp [mapOfFunctor_snd_classifyingSpaceHomotopy_prod'.{0, 0, u, v}]
  refine .of_continuous (fun x ↦ e.symm (K (x.1, x.2.1, x.2.2), x.2.2))
    (e.symm.continuous.comp ((K.continuous.comp (by fun_prop)).prodMk (by fun_prop)))
    (fun s p ↦ ?_) (fun s p ↦ ?_) (fun t p ↦ ?_) (fun t p ↦ ?_)
  · simpa using he _ p (hsnd α 0 p)
  · simpa using he _ p (hsnd β 1 p)
  · simp only [h₀]
    refine he _ p ?_
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> exact hsnd _ _ _
  · simp only [h₁]
    exact he _ p (hsnd _ _ _)

/-- **Vertical composition.** For natural transformations `η : F ⟶ G` and `θ : G ⟶ H`, the homotopy
of classifying spaces induced by `η` followed by the one induced by `θ` is homotopic, relative to
the ends, to the homotopy induced by `η ≫ θ`. -/
theorem classifyingSpaceHomotopy_trans_homotopic {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) :
    (η.classifyingSpaceHomotopy.trans θ.classifyingSpaceHomotopy).Homotopic
      (η ≫ θ).classifyingSpaceHomotopy := by
  -- The pair `(η, θ)` is the image under this functor `Φ` of the transformations `σ₀₁` and `σ₁₂`
  -- between the inclusions of `C` in `[2] × C` as the slices at `0`, `1` and `2`.
  let Φ : Fin 3 × C ⥤ D := Functor.uncurry.obj (ComposableArrows.mk₂ η θ)
  let σ₀₁ := (Functor.const C).map (homOfLE (by simp) : (0 : Fin 3) ⟶ 1)
  let σ₁₂ := (Functor.const C).map (homOfLE (by simp) : (1 : Fin 3) ⟶ 2)
  have hs (b : Fin 3) :
      ((Functor.const C).obj b).prod' (𝟭 C) ⋙ Φ = (ComposableArrows.mk₂ η θ).obj b :=
    -- Composition with `𝟭 C` does not change a functor, by definition.
    Functor.const_obj_prod'_comp_uncurry_obj _ b (𝟭 C)
  have hσ {S T : C ⥤ Fin 3} (α : S ⟶ T) {F' G' : C ⥤ D} (η' : F' ⟶ G')
      (hF : S.prod' (𝟭 C) ⋙ Φ = F') (hG : T.prod' (𝟭 C) ⋙ Φ = G')
      (h' : Functor.whiskerRight (prod' α (𝟙 (𝟭 C))) Φ = eqToHom hF ≫ η' ≫ eqToHom hG.symm)
      (t : I) (p : classifyingSpace C) :
      Φ.classifyingSpaceMap ((prod' α (𝟙 (𝟭 C))).classifyingSpaceHomotopy (t, p)) =
        η'.classifyingSpaceHomotopy (t, p) := by
    rw [← classifyingSpaceHomotopy_whiskerRight_apply]
    subst hF hG
    simp [h']
  have h₀₁ := hσ σ₀₁ η (hs 0) (hs 1) (by ext; simp [Φ, σ₀₁])
  have h₁₂ := hσ σ₁₂ θ (hs 1) (hs 2) (by ext; simp [Φ, σ₁₂])
  have h₀₂ := hσ (σ₀₁ ≫ σ₁₂) (η ≫ θ) (hs 0) (hs 2)
    (by ext; simp [Φ, σ₀₁, σ₁₂, ComposableArrows.Precomp.map])
  obtain ⟨K, hK₀, hK₁⟩ := ContinuousMap.Homotopy.homotopic_iff_exists.1
    (classifyingSpaceHomotopy_prod'_trans_homotopic σ₀₁ σ₁₂)
  refine .of_continuous (fun x ↦ Φ.classifyingSpaceMap (K x)) (by fun_prop)
    (fun s p ↦ ?_) (fun s p ↦ ?_) (fun t p ↦ ?_) (fun t p ↦ ?_)
  · simpa using h₀₁ 0 p
  · simpa using h₀₂ 1 p
  · rw [hK₀, ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [h₀₁ _ _, h₁₂ _ _]
  · rw [hK₁, h₀₂]

end CategoryTheory.NatTrans
