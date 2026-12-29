/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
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
with inverses (`CategoryTheory.Functor.exists_naturalAddition_obj_prod_self`): it corresponds to
the concatenation of loops. Dually, a suspension has an addition in the opposite category. Since
every object is both a loop object and a suspension, products are coproducts and the homotopy
category is preadditive (`CategoryTheory.NaturalAddition.preadditive`). The addition of the
preadditive structure agrees with every such addition on an object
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

/-- In the slice of a stable quasicategory over a vertex, every pair of vertices has a limit
cone: such a cone is a limit cone over a cospan of the quasicategory. -/
private lemma exists_isLimit_slice (p : Δ[0] ⟶ C) (q : (∂Δ[1] : SSet.{u}) ⟶ slice p) :
    ∃ c, slice.IsLimit q c := by
  have : (join (∂Δ[1] : SSet.{u}) Δ[0]).Finite := finite_of_iso square.cospanIso.symm
  obtain ⟨c, hc⟩ := IsStable.exists_isLimit (slice.homEquiv q).val
  refine ⟨(slice.iteratedIso q).inv.app _ c, (slice.isLimit_iff _).2 ?_⟩
  exact (isTerminalVertex_iff_of_iso (slice.iteratedIso q).symm c).2 ((slice.isLimit_iff _).1 hc)

variable {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- Every loop object has an addition: the loop object of `z` is the product of a lift of the zero
vertex with itself in the slice over `z`. -/
private lemma nonempty_naturalAddition_loop (z : C _⦋0⦌) :
    Nonempty (NaturalAddition ((loop ho).obj (mk z))) := by
  let p : Δ[0] ⟶ C := const z
  -- A vertex `e` of the slice over `z` with cone point `o`.
  obtain ⟨e, he⟩ := ho.isInitialVertex.exists_slice_π_app_eq p
  have he' : C.IsZeroVertex ((slice.π p).app _ e) := he ▸ ho
  have := hasBinaryProducts_of_forall_exists_isLimit fun x y ↦
    exists_isLimit_slice p (boundary.descOne x y)
  have := RightFibration.full_overForget_comp_mapHomotopyCategory (q := slice.π p)
    he'.isTerminalVertex
  have := RightFibration.faithful_overForget_comp_mapHomotopyCategory (q := slice.π p)
    he'.isTerminalVertex
  obtain ⟨A, -⟩ := (mapHomotopyCategory (slice.π p)).exists_naturalAddition_obj_prod_self (mk e)
  -- The product of `e` with itself is a limit cone over the cospan `o ⟶ z ⟵ o` of `C`.
  obtain ⟨c, hc⟩ := exists_isLimit_slice p (boundary.descOne e e)
  have hc' : slice.IsLimit _ ((slice.iteratedIso _).hom.app _ c) := (slice.isLimit_iff _).2
    ((isTerminalVertex_iff_of_iso (slice.iteratedIso _) c).2 ((slice.isLimit_iff _).1 hc))
  obtain ⟨i⟩ := nonempty_loop_iso ho (by rw [← slice.comp_π, boundary.descOne_comp, he]) hc'
  rw [(slice.homEquiv (boundary.descOne e e)).property, yonedaEquiv_const] at i
  obtain ⟨j⟩ := hc.nonempty_prod_iso
  have h : (slice.π p).app _ ((slice.π _).app _ c) =
      (slice.π _).app _ ((slice.iteratedIso (boundary.descOne e e)).hom.app _ c) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, slice.iteratedIso_hom_π]
  exact ⟨A.ofIso
    ((mapHomotopyCategory (slice.π p)).mapIso j ≪≫ eqToIso (congrArg mk h) ≪≫ i.symm)⟩

end Loop

section Suspension

attribute [local instance] HasZeroObject.zeroMorphismsOfZeroObject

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

/-- Every suspension has an addition in the opposite category: the suspension of `x` is the
coproduct of a lift of the zero vertex with itself in the coslice under `x`. -/
private lemma nonempty_naturalAddition_op_suspension (x : C _⦋0⦌) :
    Nonempty (NaturalAddition (op ((suspension ho).obj (mk x)))) := by
  let p : Δ[0] ⟶ C := const x
  -- A vertex `e` of the coslice under `x` with cone point `o`.
  obtain ⟨e, he⟩ := ho.isTerminalVertex.exists_coslice_π_app_eq p
  have he' : C.IsZeroVertex ((coslice.π p).app _ e) := he ▸ ho
  have := hasBinaryCoproducts_of_forall_exists_isColimit fun x y ↦
    exists_isColimit_coslice p (boundary.descOne x y)
  have := LeftFibration.full_underForget_comp_mapHomotopyCategory (q := coslice.π p)
    he'.isInitialVertex
  have := LeftFibration.faithful_underForget_comp_mapHomotopyCategory (q := coslice.π p)
    he'.isInitialVertex
  obtain ⟨A, -⟩ := (mapHomotopyCategory (coslice.π p)).exists_naturalAddition_op_obj_coprod_self
    (mk e)
  -- The coproduct of `e` with itself is a colimit cocone under the span `o ⟵ x ⟶ o` of `C`.
  obtain ⟨c, hc⟩ := exists_isColimit_coslice p (boundary.descOne e e)
  have hc' : coslice.IsColimit _ ((coslice.iteratedIso _).hom.app _ c) :=
    (coslice.isColimit_iff _).2
      ((isInitialVertex_iff_of_iso (coslice.iteratedIso _) c).2 ((coslice.isColimit_iff _).1 hc))
  obtain ⟨i⟩ := nonempty_suspension_iso ho
    (by rw [← coslice.comp_π, boundary.descOne_comp, he]) hc'
  rw [(coslice.homEquiv (boundary.descOne e e)).property, yonedaEquiv_const] at i
  obtain ⟨j⟩ := hc.nonempty_coprod_iso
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
