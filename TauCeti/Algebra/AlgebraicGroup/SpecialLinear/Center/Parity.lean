/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Grading
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.InternalDirectSum
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# The even and the odd part of a representation of `SL₂`

The central subgroup `μ₂` of `SL₂` gives every representation an even and an odd part, over every
commutative ring `R`. The point `-1` acts on the part of degree `d` by `(-1) ^ d`. If `2` is
invertible in `R`, then this describes the two parts: they are the eigenspaces of the point `-1`.

For finitely generated representations the decomposition is a biproduct of representations. This
part is stated for `SLₙ` and its central subgroup `μₙ`, for every `0 < n`.

## Main declarations

* `TauCeti.SpecialLinear.basePointsRepresentation_negOnePoint_of_mem_weightSpace`: the action of the
  point `-1` on the part of degree `d`.
* `TauCeti.SpecialLinear.mem_weightSpace_iff_basePointsRepresentation_negOnePoint`: the two parts as
  eigenspaces, if `2` is invertible.
* `TauCeti.SpecialLinear.isCompl_centralCharacterSubcomodule`: a representation of `SL₂` is the
  direct sum of its even and its odd part.
* `TauCeti.SpecialLinear.isoBiproductCentralCharacter`: for `0 < n`, a finitely generated
  representation of `SLₙ` is the biproduct of its parts for the characters of the centre.
* `TauCeti.SpecialLinear.isoBiprodEvenOdd`: the case of `SL₂`, as a biproduct of two summands.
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
    (i := 1) (j := RootsOfUnityGroup.generator 2) (by decide) (by
      ext x
      revert x
      decide)

/-- **If `2` is invertible, the vectors of degree `d` are those on which the point `-1` of `SL₂`
acts by `(-1) ^ d`.** So the even and the odd part are the two eigenspaces of the point `-1`. -/
theorem mem_weightSpace_iff_basePointsRepresentation_negOnePoint (h2 : IsUnit (2 : R)) {d : ℕ}
    {v : V} :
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
  rw [map_add, ha', hb', pow_zero, one_smul, pow_one, neg_one_smul] at h
  have hg : RootsOfUnityGroup.generator 2 * RootsOfUnityGroup.generator 2 = 1 := by decide
  rcases Nat.even_or_odd d with hd | hd
  · -- The odd component vanishes.
    rw [hd.neg_one_pow, one_smul, add_right_inj, neg_eq_iff_add_eq_zero, ← two_smul R b,
      h2.smul_eq_zero] at h
    obtain ⟨m, rfl⟩ := hd
    rwa [h, add_zero, pow_add, ← mul_pow, hg, one_pow]
  · -- The even component vanishes.
    rw [hd.neg_one_pow, neg_one_smul, neg_add, add_left_inj, eq_neg_iff_add_eq_zero,
      ← two_smul R a, h2.smul_eq_zero] at h
    obtain ⟨m, rfl⟩ := hd
    rwa [h, zero_add, pow_succ, pow_mul, pow_two, hg, one_pow, one_mul]

section Biproduct

variable {n : ℕ} [NeZero n] {W : Type w} [AddCommGroup W] [Module R W]
  [Comodule R (coordinateHopfAlgebra R n) W] [Module.Finite R W]

omit [NeZero n] in
/-- The part of a finitely generated representation on which the centre acts by a given character is
finitely generated. -/
instance instFiniteCentralCharacterSubcomodule (x : Multiplicative (ZMod n)) :
    Module.Finite R (centralCharacterSubcomodule R W x) :=
  Subcomodule.finite_of_isInternal (isInternal_centralCharacterSubcomodule W) x

variable (R n W) in
/-- **A finitely generated representation of `SLₙ`, for `0 < n`, is the biproduct of the
subrepresentations on which the central subgroup `μₙ` acts by a character.** -/
noncomputable def isoBiproductCentralCharacter :
    (FGComoduleCat.of W : FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R n)) ≅
      ⨁ fun x : Multiplicative (ZMod n) ↦ FGComoduleCat.of (centralCharacterSubcomodule R W x) :=
  FGComoduleCat.isoBiproductOfIsInternal (isInternal_centralCharacterSubcomodule W)

/-- The inclusion of a summand of the biproduct is the inclusion of the subrepresentation. -/
@[reassoc (attr := simp)]
theorem ι_isoBiproductCentralCharacter_inv (x : Multiplicative (ZMod n)) :
    biproduct.ι (fun x : Multiplicative (ZMod n) ↦ (FGComoduleCat.of
        (centralCharacterSubcomodule R W x) :
          FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R n))) x ≫
      (isoBiproductCentralCharacter R n W).inv =
        FGComoduleCat.ofHom (centralCharacterSubcomodule R W x).subtype :=
  FGComoduleCat.ι_isoBiproductOfIsInternal_inv _ x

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
      rw [Fintype.sum_eq_add 1 (RootsOfUnityGroup.generator 2) (by decide)
        (fun x hx ↦ absurd hx (by revert x; decide))] at h
      simp only [Category.assoc]
      rw [← Preadditive.comp_add, ← Category.assoc (biproduct.π (parityPart R U) 1),
        ← Category.assoc (biproduct.π (parityPart R U) (RootsOfUnityGroup.generator 2)),
        ← Preadditive.add_comp, h, Category.id_comp, Iso.hom_inv_id])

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
