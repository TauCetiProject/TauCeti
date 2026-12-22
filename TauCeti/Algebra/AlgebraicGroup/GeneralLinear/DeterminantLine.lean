/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine

/-!
# The determinant of the standard representation of `GLₙ` and its restriction to `SLₙ`

The coefficient matrix of the standard representation of `GLₙ` has as determinant the group-like
element `TauCeti.GeneralLinear.determinantGroupLike`. For `n = 2` this is the hypothesis of
`TauCeti.FGComoduleCat.detLineCup` and `TauCeti.FGComoduleCat.detLineCap`. The restriction to `SLₙ`
of the line on which `GLₙ` acts by a power of the determinant is isomorphic to the trivial
representation.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

section Standard

attribute [local instance] standardComodule

/-- The determinant of the coefficient matrix of the standard representation of `GLₙ` is the
determinant group-like element. -/
theorem det_coefficientMatrix_basisFun :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).det =
      (determinantGroupLike R n : coordinateHopfAlgebra R n) := by
  rw [coefficientMatrix_basisFun, det_genericMatrix]

end Standard

/-- Restriction to `SLₙ` sends every power of the determinant to `1`. -/
theorem mapGroupLike_specialLinear_determinantGroupLike_zpow (a : ℤ) :
    (SpecialLinear.coordinateMap R n).hom.mapGroupLike (determinantGroupLike R n ^ a) = 1 := by
  have h : (SpecialLinear.coordinateMap R n).hom.mapGroupLike (determinantGroupLike R n) = 1 :=
    GroupLike.val_injective <| by
      rw [BialgHom.val_mapGroupLike, SpecialLinear.coordinateMap_determinantGroupLike,
        GroupLike.val_one]
  rw [map_zpow, h, one_zpow]

private theorem coordinateMap_determinantGroupLike_zpow (a : ℤ) :
    (SpecialLinear.coordinateMap R n).hom.toCoalgHom
        (determinantGroupLike R n ^ a : GroupLike R (coordinateHopfAlgebra R n)) =
      (1 : GroupLike R (SpecialLinear.coordinateHopfAlgebra R n)) :=
  (BialgHom.val_mapGroupLike _ _).symm.trans <|
    congrArg GroupLike.val (mapGroupLike_specialLinear_determinantGroupLike_zpow R n a)

/-- The restriction to `SLₙ` of the line on which `GLₙ` acts by `det ^ a` is isomorphic to the
trivial representation. -/
noncomputable def determinantLineRestrictIso (a : ℤ) :
    (FGComoduleCat.corestrict.{u, u, u, u} (SpecialLinear.coordinateMap R n).hom.toCoalgHom).obj
        (determinantGroupLike R n ^ a).line ≅
      𝟙_ (FGComoduleCat.{u, u, u} R (SpecialLinear.coordinateHopfAlgebra R n)) :=
  CoalgHom.corestrictLineIso _ (coordinateMap_determinantGroupLike_zpow R n a) ≪≫
    GroupLike.lineOneIso

-- The element lemmas below are not `@[simp]`: as for `corestrict_ε_apply` and the lemmas beside it
-- in `Corestrict/StrongMonoidal.lean`, `simp` rewrites the carrier type of the corestriction first.

theorem determinantLineRestrictIso_hom_apply (a : ℤ) (r : R) :
    (determinantLineRestrictIso R n a).hom r = r :=
  (GroupLike.lineOneIso_hom_apply (C := SpecialLinear.coordinateHopfAlgebra R n) _).trans <|
    CoalgHom.corestrictLineIso_hom_apply _ (coordinateMap_determinantGroupLike_zpow R n a) r

theorem determinantLineRestrictIso_inv_apply (a : ℤ) (r : R) :
    (determinantLineRestrictIso R n a).inv r = r :=
  (CoalgHom.corestrictLineIso_inv_apply _
      (coordinateMap_determinantGroupLike_zpow R n a) _).trans <|
    GroupLike.lineOneIso_inv_apply (C := SpecialLinear.coordinateHopfAlgebra R n) r

end TauCeti.GeneralLinear
