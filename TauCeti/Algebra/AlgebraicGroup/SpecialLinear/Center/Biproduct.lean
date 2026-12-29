/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Grading
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.InternalDirectSum

/-!
# A representation of `SLₙ` as the biproduct of its parts for the characters of the centre

The central subgroup `μₙ` of `SLₙ` decomposes every representation over a commutative ring into
the subrepresentations on which it acts by a character
(`TauCeti.SpecialLinear.isInternal_centralCharacterSubcomodule`). For `0 < n` there are finitely
many characters, and for a finitely generated representation this file states the decomposition as
a biproduct in the category `TauCeti.FGComoduleCat`.

## Main declarations

* `TauCeti.SpecialLinear.instFiniteCentralCharacterSubcomodule`: the parts of a finitely generated
  representation are finitely generated.
* `TauCeti.SpecialLinear.isoBiproductCentralCharacter`: for `0 < n`, a finitely generated
  representation of `SLₙ` is the biproduct of its parts for the characters of the centre.
-/

public section

open CategoryTheory Limits

namespace TauCeti.SpecialLinear

universe u w

variable {R : Type u} [CommRing R]

variable {n : ℕ} [NeZero n] {W : Type w} [AddCommGroup W] [Module R W]
  [Comodule R (coordinateHopfAlgebra R n) W] [Module.Finite R W]

omit [NeZero n] in
/-- The part of a finitely generated representation on which the centre acts by a given character is
finitely generated. -/
instance instFiniteCentralCharacterSubcomodule (x : Multiplicative (ZMod n)) :
    Module.Finite R (centralCharacterSubcomodule R W x) :=
  (Module.Finite.equiv_iff (centralCharacterSubcomodule R W x).toSubmoduleEquiv).mpr <|
    (isInternal_centralCharacterSubcomodule W).finite_submodule x

variable (R n W) in
/-- **A finitely generated representation of `SLₙ`, for `0 < n`, is the biproduct of the
subrepresentations on which the central subgroup `μₙ` acts by a character.** -/
noncomputable def isoBiproductCentralCharacter :
    (FGComoduleCat.of W : FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R n)) ≅
      ⨁ fun x : Multiplicative (ZMod n) ↦ FGComoduleCat.of (centralCharacterSubcomodule R W x) :=
  (isInternal_centralCharacterSubcomodule W).isoBiproductFGComoduleCat

/-- The inclusion of a summand of the biproduct is the inclusion of the subrepresentation. -/
@[reassoc (attr := simp)]
theorem ι_isoBiproductCentralCharacter_inv (x : Multiplicative (ZMod n)) :
    biproduct.ι (fun x : Multiplicative (ZMod n) ↦ (FGComoduleCat.of
        (centralCharacterSubcomodule R W x) :
          FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R n))) x ≫
      (isoBiproductCentralCharacter R n W).inv =
        FGComoduleCat.ofHom (centralCharacterSubcomodule R W x).subtype :=
  (isInternal_centralCharacterSubcomodule W).ι_isoBiproductFGComoduleCat_inv x

/-- The projection to a summand of the biproduct takes the component of a vector in the internal
direct sum decomposition. -/
theorem isoBiproductCentralCharacter_hom_π_apply (x : Multiplicative (ZMod n)) (v : W) :
    ((isoBiproductCentralCharacter R n W).hom ≫
      biproduct.π (fun x : Multiplicative (ZMod n) ↦ (FGComoduleCat.of
        (centralCharacterSubcomodule R W x) :
          FGComoduleCat.{u, u, w} R (coordinateHopfAlgebra R n))) x) v =
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun x : Multiplicative (ZMod n) ↦
        (centralCharacterSubcomodule R W x).toSubmodule)
          (isInternal_centralCharacterSubcomodule W)).symm v x :=
  (isInternal_centralCharacterSubcomodule W).isoBiproductFGComoduleCat_hom_π_apply x v

end TauCeti.SpecialLinear
