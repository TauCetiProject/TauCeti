/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine

/-!
# The determinant of the standard representation of `GLₙ` and its restriction to `SLₙ`

The coefficient matrix of the standard representation of `GLₙ` has as determinant the group-like
element `TauCeti.GeneralLinear.determinantGroupLike`. For `n = 2` this is the hypothesis of
`TauCeti.FGComoduleCat.detLineCup` and `TauCeti.FGComoduleCat.detLineCap`. The restriction to `SLₙ`
of the line on which `GLₙ` acts by a power of the determinant is isomorphic to the trivial
representation, and the restriction to `SLₙ` of the standard representation of `GLₙ` is the standard
representation of `SLₙ` (`TauCeti.GeneralLinear.standardRestrictIso`).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The restriction of representations from `GLₙ` to `SLₙ`. -/
noncomputable abbrev restrictSpecialLinear :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} R (SpecialLinear.coordinateHopfAlgebra R n) :=
  FGComoduleCat.corestrict (SpecialLinear.coordinateMap R n).hom.toCoalgHom

section Standard

attribute [local instance] standardComodule

/-- The determinant of the coefficient matrix of the standard representation of `GLₙ` is the
determinant group-like element. -/
theorem det_coefficientMatrix_basisFun :
    (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))).det =
      (determinantGroupLike R n : coordinateHopfAlgebra R n) := by
  rw [coefficientMatrix_basisFun, det_genericMatrix]

attribute [local instance] SpecialLinear.standardComodule

/-- The standard representation of `GLₙ`. -/
local notation "V" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R n) (Fin n → R)

/-- The standard representation of `SLₙ`. -/
local notation "S" =>
  FGComoduleCat.of (R := R) (C := SpecialLinear.coordinateHopfAlgebra R n) (Fin n → R)

/-- The coaction of `O(SLₙ)` on the standard representation is that of `O(GLₙ)` followed by the
restriction of functions. -/
private theorem coact_standard (v : Fin n → R) :
    Comodule.coact (R := R) (C := SpecialLinear.coordinateHopfAlgebra R n) v =
      TensorProduct.map LinearMap.id
        (SpecialLinear.coordinateMap R n).hom.toCoalgHom.toLinearMap
        (Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) v) := by
  refine LinearMap.congr_fun ((Pi.basisFun R (Fin n)).ext
    (f₁ := Comodule.coact (R := R) (C := SpecialLinear.coordinateHopfAlgebra R n))
    (f₂ := TensorProduct.map LinearMap.id
      (SpecialLinear.coordinateMap R n).hom.toCoalgHom.toLinearMap ∘ₗ
        Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)) fun j ↦ ?_) v
  rw [LinearMap.comp_apply, Comodule.coact_basis_eq_sum_coefficientMatrix,
    Comodule.coact_basis_eq_sum_coefficientMatrix, map_sum,
    SpecialLinear.coefficientMatrix_basisFun, coefficientMatrix_basisFun]
  -- On the right each term is the image of a pure tensor, which is the term on the left.
  rfl

/-- The standard representation of `SLₙ` is the restriction of that of `GLₙ`. -/
noncomputable def standardRestrictIso : S ≅ (restrictSpecialLinear R n).obj V :=
  FGComoduleCat.isoOfLinearEquiv (M := S) (N := (restrictSpecialLinear R n).obj V)
      (LinearEquiv.refl R (Fin n → R)) <|
    TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := SpecialLinear.coordinateHopfAlgebra R n)
      (M := Fin n → R) <| LinearMap.ext fun v ↦
        (coact_standard R n v).trans (FGComoduleCat.corestrict_obj_coact_apply _ V v).symm

-- As for the lines below, the element lemmas are not `@[simp]`.

theorem standardRestrictIso_hom_apply (v : Fin n → R) : (standardRestrictIso R n).hom v = v :=
  FGComoduleCat.isoOfLinearEquiv_hom_apply (M := S) (N := (restrictSpecialLinear R n).obj V)
    (LinearEquiv.refl R (Fin n → R)) _ v

theorem standardRestrictIso_inv_apply (v : Fin n → R) : (standardRestrictIso R n).inv v = v :=
  FGComoduleCat.isoOfLinearEquiv_inv_apply (M := S) (N := (restrictSpecialLinear R n).obj V)
    (LinearEquiv.refl R (Fin n → R)) _ v

end Standard

private theorem coordinateMap_determinantGroupLike_zpow (a : ℤ) :
    (SpecialLinear.coordinateMap R n).hom.toCoalgHom
        (determinantGroupLike R n ^ a : GroupLike R (coordinateHopfAlgebra R n)) =
      (1 : GroupLike R (SpecialLinear.coordinateHopfAlgebra R n)) :=
  (BialgHom.val_mapGroupLike _ _).symm.trans <|
    congrArg GroupLike.val <|
      SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike_zpow R n a

/-- The restriction to `SLₙ` of the line on which `GLₙ` acts by `det ^ a` is isomorphic to the
trivial representation. -/
noncomputable def determinantLineRestrictIso (a : ℤ) :
    (restrictSpecialLinear R n).obj (determinantGroupLike R n ^ a).line ≅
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
