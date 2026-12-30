/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Biproduct
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.Data.ZMod.Two

/-!
# The even and the odd part of a representation of `SL₂`

The central subgroup `μ₂` of `SL₂` gives every representation an even and an odd part, over every
commutative ring `R`. The point `-1` acts on the part of degree `d` by `(-1) ^ d`. If the
representation has no `2`-torsion, then this describes the two parts: they are the eigenspaces of
the point `-1`.

A finitely generated representation is the biproduct of its even and its odd part. This is the case
`n = 2` of the biproduct of `TauCeti.SpecialLinear.isoBiproductCentralCharacter` for `SLₙ`.

## Main declarations

* `TauCeti.SpecialLinear.basePointsRepresentation_negOnePoint_of_mem_weightSpace`: the action of the
  point `-1` on the part of degree `d`.
* `TauCeti.SpecialLinear.mem_weightSpace_iff_basePointsRepresentation_negOnePoint`: the two parts as
  eigenspaces, if the representation has no `2`-torsion.
* `TauCeti.SpecialLinear.isCompl_centralCharacterSubcomodule`: a representation of `SL₂` is the
  direct sum of its even and its odd part.
* `TauCeti.SpecialLinear.isoBiprodEvenOdd`: a finitely generated representation of `SL₂` is the
  biproduct of its even and its odd part.
-/

public section

open CategoryTheory Limits WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u w

variable {R : Type u} [CommRing R]

/-- The point `-1` of `SL₂` acts on the vectors of degree `d` by `(-1) ^ d`. -/
theorem basePointsRepresentation_negOnePoint_of_mem_weightSpace {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R (coordinateHopfAlgebra R 2) V] {d : ℕ} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R 2).toCoalgHom
      (RootsOfUnityGroup.generator 2 ^ d)) :
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R 2) V (negOnePoint R) v =
      (-1 : R) ^ d • v := by
  rw [Comodule.basePointsRepresentation_apply, negOnePoint_def,
    endOfPoint_rootsOfUnityScalarPoints_tmul_of_mem_weightSpace _ _ hv,
    MulEquiv.apply_symm_apply, TensorProduct.lid_tmul]
  simp

variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R (coordinateHopfAlgebra R 2) V]

variable (R V) in
/-- **A representation of `SL₂` is the direct sum of its even and its odd part**, over every
commutative ring. -/
theorem isCompl_centralCharacterSubcomodule :
    IsCompl (centralCharacterSubcomodule R V (1 : Multiplicative (ZMod 2))).toSubmodule
      (centralCharacterSubcomodule R V (RootsOfUnityGroup.generator 2)).toSubmodule :=
  (isInternal_centralCharacterSubcomodule (R := R) (n := 2) V).isCompl
    (i := 1) (j := RootsOfUnityGroup.generator 2) one_ne_ofAdd_one (by
      ext x
      simpa using x.eq_one_or_eq_ofAdd_one)

/-- **If a representation of `SL₂` has no `2`-torsion, its vectors of degree `d` are those on which
the point `-1` acts by `(-1) ^ d`.** So the even and the odd part are the two eigenspaces of the
point `-1`. If `2` is invertible in `R`, the hypothesis holds by `IsUnit.isSMulRegular`. -/
theorem mem_weightSpace_iff_basePointsRepresentation_negOnePoint (h2 : IsSMulRegular V (2 : R))
    {d : ℕ} {v : V} :
    v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R 2).toCoalgHom
        (RootsOfUnityGroup.generator 2 ^ d) ↔
      Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R 2) V (negOnePoint R) v =
        (-1 : R) ^ d • v := by
  refine ⟨basePointsRepresentation_negOnePoint_of_mem_weightSpace, fun h ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp <|
    (isCompl_centralCharacterSubcomodule R V).sup_eq_top.symm ▸ Submodule.mem_top (x := v)
  rw [centralCharacterSubcomodule_toSubmodule] at ha hb
  have ha' := basePointsRepresentation_negOnePoint_of_mem_weightSpace (d := 0) (by simpa using ha)
  have hb' := basePointsRepresentation_negOnePoint_of_mem_weightSpace (d := 1) (by simpa using hb)
  have hg : RootsOfUnityGroup.generator 2 ^ 2 = 1 := (pow_two _).trans ofAdd_one_mul_ofAdd_one
  rw [pow_eq_pow_mod d hg]
  rcases Nat.even_or_odd d with hd | hd
  · -- The odd component vanishes.
    have hb0 : b = 0 := h2.right_eq_zero_of_smul <| by
      simpa [ha', hb', hd.neg_one_pow, neg_eq_iff_add_eq_zero, two_smul] using h
    simpa [hb0, Nat.even_iff.mp hd] using ha
  · -- The even component vanishes.
    have ha0 : a = 0 := h2.right_eq_zero_of_smul <| by
      simpa [ha', hb', hd.neg_one_pow, eq_neg_iff_add_eq_zero, two_smul, add_comm] using h
    simpa [ha0, Nat.odd_iff.mp hd] using hb

section Biproduct

variable {U : Type w} [AddCommGroup U] [Module R U] [Comodule R (coordinateHopfAlgebra R 2) U]
  [Module.Finite R U]

variable (R U) in
/-- The parts of a representation of `SL₂` for the characters of the centre, as objects. -/
private noncomputable abbrev parityPart (x : Multiplicative (ZMod 2)) :
    FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R 2) :=
  FGComoduleCat.of (centralCharacterSubcomodule R U x)

variable (R U) in
/-- **A finitely generated representation of `SL₂` is the biproduct of its even and its odd part**,
over every commutative ring. -/
noncomputable def isoBiprodEvenOdd :
    (FGComoduleCat.of U : FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R 2)) ≅
      FGComoduleCat.of (centralCharacterSubcomodule R U (1 : Multiplicative (ZMod 2))) ⊞
        FGComoduleCat.of (centralCharacterSubcomodule R U (RootsOfUnityGroup.generator 2)) :=
  isoBiprodOfRetracts
    (biproduct.ι (parityPart R U) 1 ≫ (isoBiproductCentralCharacter R 2 U).inv)
    ((isoBiproductCentralCharacter R 2 U).hom ≫ biproduct.π (parityPart R U) 1)
    (biproduct.ι (parityPart R U) (RootsOfUnityGroup.generator 2) ≫
      (isoBiproductCentralCharacter R 2 U).inv)
    ((isoBiproductCentralCharacter R 2 U).hom ≫
      biproduct.π (parityPart R U) (RootsOfUnityGroup.generator 2))
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self])
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self])
    (by
      have h := biproduct.total (f := parityPart R U)
      rw [sum_cyclicTwo] at h
      simpa using congrArg (fun f ↦ (isoBiproductCentralCharacter R 2 U).hom ≫ f ≫
        (isoBiproductCentralCharacter R 2 U).inv) h)

/-- The projection of `isoBiprodEvenOdd` to the first summand is the projection to the part of the
trivial character. -/
@[reassoc (attr := simp)]
theorem isoBiprodEvenOdd_hom_fst : (isoBiprodEvenOdd R U).hom ≫ biprod.fst =
    (isoBiproductCentralCharacter R 2 U).hom ≫ biproduct.π (fun x : Multiplicative (ZMod 2) ↦
      FGComoduleCat.of (centralCharacterSubcomodule R U x)) 1 := by
  rw [isoBiprodEvenOdd, isoBiprodOfRetracts_hom, biprod.lift_fst]

/-- The projection of `isoBiprodEvenOdd` to the second summand is the projection to the part of the
nontrivial character. -/
@[reassoc (attr := simp)]
theorem isoBiprodEvenOdd_hom_snd : (isoBiprodEvenOdd R U).hom ≫ biprod.snd =
    (isoBiproductCentralCharacter R 2 U).hom ≫ biproduct.π (fun x : Multiplicative (ZMod 2) ↦
      FGComoduleCat.of (centralCharacterSubcomodule R U x)) (RootsOfUnityGroup.generator 2) := by
  rw [isoBiprodEvenOdd, isoBiprodOfRetracts_hom, biprod.lift_snd]

/-- The first summand of `isoBiprodEvenOdd` is the inclusion of the even part. -/
@[reassoc (attr := simp)]
theorem inl_isoBiprodEvenOdd_inv : biprod.inl ≫ (isoBiprodEvenOdd R U).inv =
    FGComoduleCat.ofHom (centralCharacterSubcomodule R U 1).subtype := by
  rw [isoBiprodEvenOdd, isoBiprodOfRetracts_inv, biprod.inl_desc]
  exact ι_isoBiproductCentralCharacter_inv 1

/-- The second summand of `isoBiprodEvenOdd` is the inclusion of the odd part. -/
@[reassoc (attr := simp)]
theorem inr_isoBiprodEvenOdd_inv : biprod.inr ≫ (isoBiprodEvenOdd R U).inv =
    FGComoduleCat.ofHom
      (centralCharacterSubcomodule R U (RootsOfUnityGroup.generator 2)).subtype := by
  rw [isoBiprodEvenOdd, isoBiprodOfRetracts_inv, biprod.inr_desc]
  exact ι_isoBiproductCentralCharacter_inv (RootsOfUnityGroup.generator 2)

end Biproduct

end TauCeti.SpecialLinear
