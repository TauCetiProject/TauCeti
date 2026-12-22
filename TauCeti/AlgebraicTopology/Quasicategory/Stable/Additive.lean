/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.BinaryProduct
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.MorphismLifting
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.HomotopyCategory
public import TauCeti.CategoryTheory.Preadditive.NaturalAddition

/-!
# The homotopy category of a stable quasicategory is additive

Let `C` be a stable quasicategory. Its homotopy category has a zero object, and binary products
given by limit cones over pairs of vertices (`SSet.slice.IsLimit.isLimitBinaryFan`). We show that
it is preadditive (`SSet.HomotopyCategory.preadditive`), hence has finite biproducts
(`SSet.HomotopyCategory.hasFiniteBiproducts`), and that its suspension, loop and shift functors are
additive (`SSet.HomotopyCategory.suspension_additive`, `SSet.HomotopyCategory.loop_additive`,
`SSet.HomotopyCategory.shiftFunctor_additive`).

The addition comes from loop objects. Let `o` be a zero vertex and `z` a vertex. An edge `o ⟶ z` is
a vertex `e` of the slice `C_{/z}`, and the product of `e` with itself in `C_{/z}` is a limit cone
over the cospan `o ⟶ z ⟵ o`, that is, the loop object of `z`. The projection `C_{/z} ⟶ C` is a right
fibration which sends `e` to a terminal vertex. Hence morphisms into the image of an object of
`C_{/z}` lift, uniquely over `e`, and the loop object has an addition, natural in the source and
with inverses (`CategoryTheory.NaturalAddition.nonempty_obj_prod_self`): it corresponds to the
concatenation of loops. Dually, a suspension has an addition in the opposite category. Since every
object is both a loop object and a suspension, products are coproducts and the homotopy category is
preadditive (`CategoryTheory.NaturalAddition.preadditive`). The addition of the preadditive
structure agrees with every such addition on an object
(`CategoryTheory.NaturalAddition.add_eq_add`), in particular with the one on loop objects.

## References

* J. Lurie, *Higher Algebra*, Lemma 1.1.2.9.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

namespace HomotopyCategory

variable {C : SSet.{u}} [Quasicategory C] [IsStable C]

section Loop

attribute [local instance] HasZeroObject.zeroMorphismsOfZeroObject

/-- The cone point of a limit cone over two points is their product in the homotopy category. -/
private lemma nonempty_prod_iso {D : SSet.{u}} [Quasicategory D]
    [HasBinaryProducts D.HomotopyCategory] {x y : D _⦋0⦌}
    {c : (slice (boundary.descOne x y)) _⦋0⦌} (hc : slice.IsLimit _ c) :
    Nonempty (mk x ⨯ mk y ≅ mk ((slice.π _).app _ c)) := by
  have h : Nonempty ((mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 1))) ⨯
      mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 0)))) ≅
        mk ((slice.π _).app _ c)) :=
    ⟨(prodIsProd _ _).conePointUniqueUpToIso hc.isLimitBinaryFan⟩
  rwa [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at h

/-- In the slice of a stable quasicategory over a vertex, every pair of vertices has a limit
cone: such a cone is a limit cone over a cospan of the quasicategory. -/
private lemma exists_isLimit_slice (p : Δ[0] ⟶ C) (q : (∂Δ[1] : SSet.{u}) ⟶ slice p) :
    ∃ c, slice.IsLimit q c := by
  have : (join (∂Δ[1] : SSet.{u}) Δ[0]).Finite := finite_of_iso square.cospanIso.symm
  obtain ⟨c, hc⟩ := IsStable.exists_isLimit (slice.homEquiv q).val
  refine ⟨(slice.iteratedIso q).inv.app _ c, (slice.isLimit_iff _).2 ?_⟩
  exact (isTerminalVertex_iff_of_iso (slice.iteratedIso q).symm c).2 ((slice.isLimit_iff _).1 hc)

variable {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- The cone point of a limit cone over a cospan `o ⟶ z ⟵ o`, written as a map
`∂Δ[1] ⋆ Δ[0] ⟶ C`, is the loop object of `z`. -/
private lemma nonempty_loop_iso {r : join (∂Δ[1] : SSet.{u}) Δ[0] ⟶ C}
    (hr : join.inl _ _ ≫ r = boundary.descOne o o) {c : (slice r) _⦋0⦌} (hc : slice.IsLimit r c) :
    Nonempty ((loop ho).obj (mk (yonedaEquiv (join.inr _ _ ≫ r))) ≅
      mk ((slice.π r).app _ c)) := by
  let z : (coslice (boundary.descOne o o)) _⦋0⦌ := coslice.objEquiv.symm ⟨r, hr⟩
  have hz : (coslice.homEquiv (yonedaEquiv.symm z)).val = r := by
    rw [← coslice.objEquiv_apply, Equiv.apply_symm_apply]
  have hz' : yonedaEquiv (join.inr _ _ ≫ r) = (coslice.π _).app _ z := by
    rw [coslice.π_app, Equiv.apply_symm_apply]
  let m : slice r ⟶ coslice.over (yonedaEquiv.symm z) := slice.map (𝟙 _) (𝟙 C)
    (by rw [Category.comp_id, Category.id_comp, hz])
  have he : IsTerminalVertex (m.app _ c) :=
    (isTerminalVertex_iff_of_iso (asIso m) c).2 ((slice.isLimit_iff c).1 hc)
  have hm : m ≫ coslice.over.π _ ≫ slice.π _ = slice.π r := by
    rw [← Category.assoc, slice.comp_π, coslice.over.homEquiv_comp_π_coe,
      join.inl_map_assoc, Category.id_comp, ← slice.comp_π, slice.map_π, Category.comp_id]
  rw [hz']
  refine ⟨loopObjIso ho he ≪≫ eqToIso (congrArg mk ?_)⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm _) c

/-- Every loop object has an addition: the loop object of `z` is the product of a lift of the zero
vertex with itself in the slice over `z`. -/
private lemma nonempty_naturalAddition_loop (z : C _⦋0⦌) :
    Nonempty (NaturalAddition ((loop ho).obj (mk z))) := by
  let p : Δ[0] ⟶ C := const z
  -- A vertex `e` of the slice over `z` with cone point `o`.
  obtain ⟨g⟩ := ho.isInitialVertex.nonempty_edge (p.app _ (yonedaEquiv (𝟙 _)))
  obtain ⟨e, he, -⟩ := slice.exists_leg_edge_eq_of_vertex g
  have he' : C.IsZeroVertex ((slice.π p).app _ e) := he ▸ ho
  have := hasBinaryProducts_of_forall_exists_isLimit fun x y ↦
    exists_isLimit_slice p (boundary.descOne x y)
  have := RightFibration.full_overForget_comp_mapHomotopyCategory (q := slice.π p)
    he'.isTerminalVertex
  have := RightFibration.faithful_overForget_comp_mapHomotopyCategory (q := slice.π p)
    he'.isTerminalVertex
  obtain ⟨A⟩ := NaturalAddition.nonempty_obj_prod_self (mapHomotopyCategory (slice.π p)) (mk e)
  -- The product of `e` with itself is a limit cone over the cospan `o ⟶ z ⟵ o` of `C`.
  obtain ⟨c, hc⟩ := exists_isLimit_slice p (boundary.descOne e e)
  have hc' : slice.IsLimit _ ((slice.iteratedIso _).hom.app _ c) := (slice.isLimit_iff _).2
    ((isTerminalVertex_iff_of_iso (slice.iteratedIso _) c).2 ((slice.isLimit_iff _).1 hc))
  obtain ⟨i⟩ := nonempty_loop_iso ho (by rw [← slice.comp_π, boundary.descOne_comp, he]) hc'
  rw [(slice.homEquiv (boundary.descOne e e)).property, yonedaEquiv_const] at i
  obtain ⟨j⟩ := nonempty_prod_iso hc
  have h : (slice.π p).app _ ((slice.π _).app _ c) =
      (slice.π _).app _ ((slice.iteratedIso (boundary.descOne e e)).hom.app _ c) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, slice.iteratedIso_hom_π]
  exact ⟨A.ofIso
    ((mapHomotopyCategory (slice.π p)).mapIso j ≪≫ eqToIso (congrArg mk h) ≪≫ i.symm)⟩

end Loop

section Suspension

attribute [local instance] HasZeroObject.zeroMorphismsOfZeroObject

/-- The cone point of a colimit cocone under two points is their coproduct in the homotopy
category. -/
private lemma nonempty_coprod_iso {D : SSet.{u}} [Quasicategory D]
    [HasBinaryCoproducts D.HomotopyCategory] {x y : D _⦋0⦌}
    {c : (coslice (boundary.descOne x y)) _⦋0⦌} (hc : coslice.IsColimit _ c) :
    Nonempty (mk x ⨿ mk y ≅ mk ((coslice.π _).app _ c)) := by
  have h : Nonempty ((mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 1))) ⨿
      mk ((boundary.descOne x y).app _ (yonedaEquiv (boundary.ι 0)))) ≅
        mk ((coslice.π _).app _ c)) :=
    ⟨(coprodIsCoprod _ _).coconePointUniqueUpToIso hc.isColimitBinaryCofan⟩
  rwa [boundary.descOne_app_yonedaEquiv_ι_one, boundary.descOne_app_yonedaEquiv_ι_zero] at h

/-- In the coslice of a stable quasicategory under a vertex, every pair of vertices has a colimit
cocone: such a cocone is a colimit cocone under a span of the quasicategory. -/
private lemma exists_isColimit_coslice (p : Δ[0] ⟶ C) (q : (∂Δ[1] : SSet.{u}) ⟶ coslice p) :
    ∃ c, coslice.IsColimit q c := by
  have : (join Δ[0] (∂Δ[1] : SSet.{u})).Finite := finite_of_iso square.spanIso.symm
  obtain ⟨c, hc⟩ := IsStable.exists_isColimit (coslice.homEquiv q).val
  refine ⟨(coslice.iteratedIso q).inv.app _ c, (coslice.isColimit_iff _).2 ?_⟩
  exact (isInitialVertex_iff_of_iso (coslice.iteratedIso q).symm c).2
    ((coslice.isColimit_iff _).1 hc)

variable {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- The cone point of a colimit cocone under a span `o ⟵ x ⟶ o`, written as a map
`Δ[0] ⋆ ∂Δ[1] ⟶ C`, is the suspension of `x`. -/
private lemma nonempty_suspension_iso {r : join Δ[0] (∂Δ[1] : SSet.{u}) ⟶ C}
    (hr : join.inr _ _ ≫ r = boundary.descOne o o) {c : (coslice r) _⦋0⦌}
    (hc : coslice.IsColimit r c) :
    Nonempty ((suspension ho).obj (mk (yonedaEquiv (join.inl _ _ ≫ r))) ≅
      mk ((coslice.π r).app _ c)) := by
  let x : (slice (boundary.descOne o o)) _⦋0⦌ := slice.objEquiv.symm ⟨r, hr⟩
  have hx : (slice.homEquiv (yonedaEquiv.symm x)).val = r := by
    rw [← slice.objEquiv_apply, Equiv.apply_symm_apply]
  have hx' : yonedaEquiv (join.inl _ _ ≫ r) = (slice.π _).app _ x := by
    rw [slice.π_app, Equiv.apply_symm_apply]
  let m : coslice r ⟶ slice.under (yonedaEquiv.symm x) := coslice.map (𝟙 _) (𝟙 C)
    (by rw [Category.comp_id, Category.id_comp, hx])
  have he : IsInitialVertex (m.app _ c) :=
    (isInitialVertex_iff_of_iso (asIso m) c).2 ((coslice.isColimit_iff c).1 hc)
  have hm : m ≫ slice.under.π _ ≫ coslice.π _ = coslice.π r := by
    rw [← Category.assoc, coslice.comp_π, slice.under.homEquiv_comp_π_coe,
      join.inr_map_assoc, Category.id_comp, ← coslice.comp_π, coslice.map_π, Category.comp_id]
  rw [hx']
  refine ⟨suspensionObjIso ho he ≪≫ eqToIso (congrArg mk ?_)⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm _) c

/-- Every suspension has an addition in the opposite category: the suspension of `x` is the
coproduct of a lift of the zero vertex with itself in the coslice under `x`. -/
private lemma nonempty_naturalAddition_op_suspension (x : C _⦋0⦌) :
    Nonempty (NaturalAddition (op ((suspension ho).obj (mk x)))) := by
  let p : Δ[0] ⟶ C := const x
  -- A vertex `e` of the coslice under `x` with cone point `o`.
  obtain ⟨g⟩ := ho.isTerminalVertex.nonempty_edge (p.app _ (yonedaEquiv (𝟙 _)))
  obtain ⟨e, he, -⟩ := coslice.exists_leg_edge_eq_of_vertex g
  have he' : C.IsZeroVertex ((coslice.π p).app _ e) := he ▸ ho
  have := hasBinaryCoproducts_of_forall_exists_isColimit fun x y ↦
    exists_isColimit_coslice p (boundary.descOne x y)
  have := LeftFibration.full_underForget_comp_mapHomotopyCategory (q := coslice.π p)
    he'.isInitialVertex
  have := LeftFibration.faithful_underForget_comp_mapHomotopyCategory (q := coslice.π p)
    he'.isInitialVertex
  obtain ⟨A⟩ := NaturalAddition.nonempty_op_obj_coprod_self
    (mapHomotopyCategory (coslice.π p)) (mk e)
  -- The coproduct of `e` with itself is a colimit cocone under the span `o ⟵ x ⟶ o` of `C`.
  obtain ⟨c, hc⟩ := exists_isColimit_coslice p (boundary.descOne e e)
  have hc' : coslice.IsColimit _ ((coslice.iteratedIso _).hom.app _ c) :=
    (coslice.isColimit_iff _).2
      ((isInitialVertex_iff_of_iso (coslice.iteratedIso _) c).2 ((coslice.isColimit_iff _).1 hc))
  obtain ⟨i⟩ := nonempty_suspension_iso ho
    (by rw [← coslice.comp_π, boundary.descOne_comp, he]) hc'
  rw [(coslice.homEquiv (boundary.descOne e e)).property, yonedaEquiv_const] at i
  obtain ⟨j⟩ := nonempty_coprod_iso hc
  have h : (coslice.π p).app _ ((coslice.π _).app _ c) =
      (coslice.π _).app _ ((coslice.iteratedIso (boundary.descOne e e)).hom.app _ c) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coslice.iteratedIso_hom_π]
  exact ⟨A.ofIso
    ((mapHomotopyCategory (coslice.π p)).mapIso j ≪≫ eqToIso (congrArg mk h) ≪≫ i.symm).symm.op⟩

end Suspension

variable (C)

/-- The homotopy category of a stable quasicategory has binary products: limit cones over pairs of
vertices are products. -/
private lemma hasBinaryProducts : HasBinaryProducts C.HomotopyCategory :=
  hasBinaryProducts_of_forall_exists_isLimit fun _ _ ↦ IsStable.exists_isLimit _

/-- **The homotopy category of a stable quasicategory is preadditive.** The sum of two morphisms
is given by any addition on their target, see `CategoryTheory.NaturalAddition.add_eq_add`. -/
@[no_expose]
noncomputable instance preadditive : Preadditive C.HomotopyCategory :=
  letI : HasZeroMorphisms C.HomotopyCategory := HasZeroObject.zeroMorphismsOfZeroObject
  have ho := IsStable.isZeroVertex_zeroVertex C
  have := hasBinaryProducts C
  -- Every object is a loop object and a suspension.
  NaturalAddition.preadditive
    (fun Y ↦ (nonempty_naturalAddition_loop ho _).map fun A ↦
      A.ofIso ((loop ho).objObjPreimageIso Y))
    (fun Y ↦ (nonempty_naturalAddition_op_suspension ho _).map fun A ↦
      A.ofIso ((suspension ho).objObjPreimageIso Y).symm.op)

/-- The homotopy category of a stable quasicategory has finite biproducts, and so finite products
and finite coproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts C.HomotopyCategory :=
  have := hasBinaryProducts C
  have := hasFiniteProducts_of_has_binary_and_terminal (C := C.HomotopyCategory)
  HasFiniteBiproducts.of_hasFiniteProducts

variable {C} {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- The suspension functor of a stable quasicategory is additive. -/
instance suspension_additive : (suspension ho).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The loop functor of a stable quasicategory is additive. -/
instance loop_additive : (loop ho).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (C) in
/-- The shift functors of the homotopy category of a stable quasicategory are additive. -/
instance shiftFunctor_additive (n : ℤ) : (shiftFunctor C.HomotopyCategory n).Additive :=
  have : (suspensionEquivalence (IsStable.isZeroVertex_zeroVertex C)).functor.Additive := by
    rw [suspensionEquivalence_functor]
    infer_instance
  (suspensionEquivalence (IsStable.isZeroVertex_zeroVertex C)).shiftFunctor_additive n

end HomotopyCategory

end SSet
