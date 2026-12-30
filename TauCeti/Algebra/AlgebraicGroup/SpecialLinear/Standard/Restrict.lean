/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic

/-!
# Restriction of representations from `GLₙ` to `SLₙ`

Let `R` be a commutative ring. A representation of `GLₙ` restricts to `SLₙ` by corestriction of the
coaction along `O(GLₙ) → O(SLₙ)`. The restriction of the standard representation of `GLₙ` is the
standard representation of `SLₙ`.

## Main declarations

* `TauCeti.GeneralLinear.restrictSpecialLinear`: the restriction functor.
* `TauCeti.GeneralLinear.standardRestrictIso`: the restriction of the standard representation.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The restriction of representations from `GLₙ` to `SLₙ`. -/
noncomputable abbrev restrictSpecialLinear :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} R (SpecialLinear.coordinateHopfAlgebra R n) :=
  FGComoduleCat.corestrict (SpecialLinear.coordinateMap R n).hom.toCoalgHom

attribute [local instance] standardComodule SpecialLinear.standardComodule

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

-- The element lemmas below are not `@[simp]`: as for `corestrict_ε_apply` and the lemmas beside it
-- in `Corestrict/StrongMonoidal.lean`, `simp` rewrites the carrier type of the corestriction first.

theorem standardRestrictIso_hom_apply (v : Fin n → R) : (standardRestrictIso R n).hom v = v :=
  FGComoduleCat.isoOfLinearEquiv_hom_apply (M := S) (N := (restrictSpecialLinear R n).obj V)
    (LinearEquiv.refl R (Fin n → R)) _ v

theorem standardRestrictIso_inv_apply (v : Fin n → R) : (standardRestrictIso R n).inv v = v :=
  FGComoduleCat.isoOfLinearEquiv_inv_apply (M := S) (N := (restrictSpecialLinear R n).obj V)
    (LinearEquiv.refl R (Fin n → R)) _ v

end TauCeti.GeneralLinear
