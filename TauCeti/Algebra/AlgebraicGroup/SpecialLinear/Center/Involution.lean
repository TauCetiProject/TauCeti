/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.TensorPower
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarPoint

/-!
# The central involution of the representations of `SL₂`

The point `-1` of `SL₂` over a commutative ring `R` is central. So its action on representations is
a monoidal natural automorphism of the identity functor of the category of representations. Its
square is the identity, and it acts on the `n`-th tensor power of the standard representation by
`(-1) ^ n`.

If `2 = 0` in `R`, then the point `-1` is the unit point and the automorphism is the identity.

## Main declarations

* `TauCeti.SpecialLinear.negOnePoint`: the point `-1` of `SL₂`.
* `TauCeti.SpecialLinear.centralInvolution`: the action of `-1`.
* `TauCeti.SpecialLinear.centralInvolution_hom_comp_hom`: its square is the identity.
* `TauCeti.SpecialLinear.centralInvolution_hom_app_standard`,
  `TauCeti.SpecialLinear.centralInvolution_hom_app_tensorPow`: its values on the standard
  representation and on its tensor powers.
-/

public section

open CategoryTheory MonoidalCategory WithConv

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule

variable (R : Type u) [CommRing R]

/-- The point `-1` of `SL₂`: the scalar matrix of the square root of unity `-1`. -/
noncomputable def negOnePoint : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] R) :=
  rootsOfUnityScalarPoints 2
    ((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm ⟨-1, by simp [mem_rootsOfUnity]⟩)

/-- `negOnePoint` is the scalar matrix of the square root of unity `-1`. -/
theorem negOnePoint_def : negOnePoint R = rootsOfUnityScalarPoints 2
    ((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := R) 2).symm
      ⟨-1, by simp [mem_rootsOfUnity]⟩) :=
  (rfl)

/-- The matrix of `negOnePoint` is `-1`. -/
@[simp]
theorem pointsMulEquiv_negOnePoint : pointsMulEquiv (R := R) (A := R) 2 (negOnePoint R) = -1 := by
  refine Subtype.ext ?_
  rw [negOnePoint_def, coe_pointsMulEquiv_rootsOfUnityScalarPoints, MulEquiv.apply_symm_apply,
    Units.val_neg, Units.val_one, map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one]

/-- The point `-1` of `SL₂` is central. -/
theorem isCentralPoint_negOnePoint : HopfAlgebra.IsCentralPoint (negOnePoint R) :=
  isCentralPoint_rootsOfUnityScalarPoints 2 _

/-- The point `-1` of `SL₂` squares to the unit point. -/
@[simp]
theorem negOnePoint_mul_self : negOnePoint R * negOnePoint R = 1 :=
  (pointsMulEquiv (R := R) (A := R) 2).injective <| by
    rw [map_mul, pointsMulEquiv_negOnePoint, neg_mul_neg, one_mul, map_one]

/-- The point `-1` acts on the standard representation of `SL₂` by `-1`. -/
theorem endOfPoint_negOnePoint :
    Comodule.endOfPoint (Fin 2 → R) (negOnePoint R).ofConv = (-1 : R) • LinearMap.id := by
  rw [negOnePoint_def, endOfPoint_rootsOfUnityScalarPoints, MulEquiv.apply_symm_apply,
    Units.val_neg, Units.val_one]

/-- **The central involution**: the action of `-1` on all representations of `SL₂`, as a natural
automorphism of the identity functor. -/
noncomputable def centralInvolution :
    𝟭 (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) ≅
      𝟭 (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
  (isCentralPoint_negOnePoint R).comoduleNatIso

/-- The central involution is compatible with tensor products. -/
instance : NatTrans.IsMonoidal (centralInvolution R).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (isCentralPoint_negOnePoint R).comoduleNatIso.hom)

/-- The central involution acts on the elements of a representation as the point `-1` does. -/
theorem centralInvolution_hom_app_apply
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) (m : M) :
    (centralInvolution R).hom.app M m =
      Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R 2) M (negOnePoint R) m :=
  (isCentralPoint_negOnePoint R).comoduleNatIso_hom_app_apply M m

/-- **The central involution squares to the identity.** -/
@[reassoc (attr := simp)]
theorem centralInvolution_hom_comp_hom :
    (centralInvolution R).hom ≫ (centralInvolution R).hom = 𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, centralInvolution_hom_app_apply,
    centralInvolution_hom_app_apply, ← mul_apply_eq_comp, ← map_mul, negOnePoint_mul_self, map_one,
    one_apply_eq_self, NatTrans.id_app, ConcreteCategory.id_apply]

/-- The central involution acts on the standard representation of `SL₂` by `-1`. -/
theorem centralInvolution_hom_app_standard :
    (centralInvolution R).hom.app (FGComoduleCat.of (Fin 2 → R)) =
      (-1 : R) • 𝟙 (FGComoduleCat.of (Fin 2 → R) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
  (isCentralPoint_negOnePoint R).comoduleNatIso_hom_app_eq_smul_id (endOfPoint_negOnePoint R)

/-- **The central involution acts on `V^⊗n` by `(-1)ⁿ`**, for the standard representation `V` of
`SL₂`. -/
theorem centralInvolution_hom_app_tensorPow (n : ℕ) :
    (centralInvolution R).hom.app (tensorPow (FGComoduleCat.of (Fin 2 → R)) n) =
      ((-1 : R) ^ n) • 𝟙 (tensorPow (FGComoduleCat.of (Fin 2 → R) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) n) :=
  (isCentralPoint_negOnePoint R).comoduleNatIso_hom_app_eq_smul_id <|
    FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ (endOfPoint_negOnePoint R) n

end TauCeti.SpecialLinear
