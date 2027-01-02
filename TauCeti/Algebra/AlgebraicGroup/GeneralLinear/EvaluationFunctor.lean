/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TemperleyLieb
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.EvaluationFunctor

/-!
# The evaluation functor from the determinant-graded Temperley–Lieb category to `GL₂`

Let `R` be a commutative ring and `V` the standard representation of `GL₂` over `R`. This file
defines the *evaluation functor* from the determinant-graded Temperley–Lieb category
`TLDetCat R (-2)` to the representations of `GL₂`. It is `R`-linear and strong monoidal. Its value
at `(n, a)` is `V^⊗n ⊗ det ^ a`. It sends the cap `(2, 0) ⟶ (0, 1)` to the determinant form
`V ⊗ V ⟶ det`, and the cup `(0, 1) ⟶ (2, 0)` to the morphism `det ⟶ V ⊗ V` with value
`e₁ ⊗ e₀ - e₀ ⊗ e₁` at `1`.

The functor is the lift `TauCeti.GeneralLinear.detTemperleyLiebFunctor` of the evaluation functor
`TauCeti.SpecialLinear.evaluationFunctor` of `SL₂`. So its composite with the restriction from `GL₂`
to `SL₂` is the evaluation functor of `SL₂` on the underlying Temperley–Lieb category, by a monoidal
isomorphism.

## Main definitions

* `TauCeti.GeneralLinear.evaluationFunctor`: the evaluation functor.
* `TauCeti.GeneralLinear.evaluationFunctorObjMkIso`: its value at `(n, a)` is `V^⊗n ⊗ det ^ a`.
* `TauCeti.GeneralLinear.evaluationFunctorCompRestrictIso`: its composite with the restriction to
  `SL₂` is the evaluation functor of `SL₂`.

## Main results

* `TauCeti.GeneralLinear.evaluationFunctorObjMkIso_inv_comp_map_cap`,
  `TauCeti.GeneralLinear.evaluationFunctorObjMkIso_inv_comp_map_cup`: the values on the cap and the
  cup.
* `TauCeti.GeneralLinear.evaluationFunctorCompRestrictIso_hom_app`: the comparison with the
  evaluation functor of `SL₂` is the identification of the restriction of `V` with the standard
  representation of `SL₂`, and of the restriction of `det ^ a` with the unit object.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule SpecialLinear.standardComodule
  SpecialLinear.standardPairing

/-- The standard representation of `GL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- The data that determine the evaluation functor. -/
local notation "P₂" => detPowerData (SpecialLinear.evaluationFunctorObjIso R)
  (SpecialLinear.evaluationFunctor_sendsSelfDuality R)

/-- **The evaluation functor** from the determinant-graded Temperley–Lieb category at loop value
`-2` to the representations of `GL₂`. It is the lift of the evaluation functor of `SL₂` along the
restriction from `GL₂` to `SL₂`. -/
noncomputable def evaluationFunctor :
    TLDetCat R (-2 : R) ⥤ FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  detTemperleyLiebFunctor (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)

/-- The evaluation functor is the lift `TauCeti.GeneralLinear.detTemperleyLiebFunctor` of the
evaluation functor of `SL₂`. -/
theorem evaluationFunctor_def :
    evaluationFunctor R = detTemperleyLiebFunctor (SpecialLinear.evaluationFunctorObjIso R)
      (SpecialLinear.evaluationFunctor_sendsSelfDuality R) := (rfl)

-- `evaluationFunctor R` is `detTemperleyLiebFunctor _ _` by definition. The instances and the
-- values below are those of `detTemperleyLiebFunctor`.

@[no_expose]
noncomputable instance : (evaluationFunctor R).Monoidal :=
  inferInstanceAs (detTemperleyLiebFunctor (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)).Monoidal

instance : (evaluationFunctor R).Additive :=
  inferInstanceAs (detTemperleyLiebFunctor (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)).Additive

instance : (evaluationFunctor R).Linear R :=
  inferInstanceAs ((detTemperleyLiebFunctor (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)).Linear R)

/-! ### The values on objects, the cap and the cup -/

-- The isomorphism `detLiftDataMkIso` is `TLDetCat.PowerData.liftDataMkIso` for `P₂` by definition.

/-- **The value of the evaluation functor at `(n, a)` is `V^⊗n ⊗ det ^ a`.** -/
theorem evaluationFunctor_obj (X : TLDetCat R (-2 : R)) :
    (evaluationFunctor R).obj X = tensorPowDet R 2 (X.strands, X.detExponent) := by
  rw [evaluationFunctor, detTemperleyLiebFunctor_obj]

/-- The value of the evaluation functor at `(n, a)` is `V^⊗n ⊗ det ^ a`, as an isomorphism. -/
noncomputable def evaluationFunctorObjMkIso (n : ℕ) (a : ℤ) :
    (evaluationFunctor R).obj (TLDetCat.mk n a) ≅
      tensorPow V₂ n ⊗ (determinantGroupLike R 2 ^ a).line :=
  detLiftDataMkIso (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R) n a

/-- `evaluationFunctorObjMkIso` is the transport along `evaluationFunctor_obj`. -/
theorem evaluationFunctorObjMkIso_hom (n : ℕ) (a : ℤ) :
    (evaluationFunctorObjMkIso R n a).hom = eqToHom ((evaluationFunctor_obj R _).trans (by
      rw [TLDetCat.strands_mk, TLDetCat.detExponent_mk, tensorPowDet_def])) := by
  rw [evaluationFunctorObjMkIso]
  exact TLDetCat.PowerData.liftDataMkIso_hom (G := SpecialLinear.evaluationFunctor R)
    (W := restrictSpecialLinear R 2) P₂ n a

/-- The inverse of `evaluationFunctorObjMkIso` is the transport in the other direction. -/
theorem evaluationFunctorObjMkIso_inv (n : ℕ) (a : ℤ) :
    (evaluationFunctorObjMkIso R n a).inv = eqToHom ((evaluationFunctor_obj R _).trans (by
      rw [TLDetCat.strands_mk, TLDetCat.detExponent_mk, tensorPowDet_def])).symm := by
  rw [evaluationFunctorObjMkIso]
  exact TLDetCat.PowerData.liftDataMkIso_inv (G := SpecialLinear.evaluationFunctor R)
    (W := restrictSpecialLinear R 2) P₂ n a

/-- **The value on the cap** `(2, 0) ⟶ (0, 1)` is the determinant form, tensored with the line of
`det ^ 0` and followed by the multiplication of lines. -/
theorem evaluationFunctorObjMkIso_inv_comp_map_cap :
    (evaluationFunctorObjMkIso R 2 0).inv ≫
        (evaluationFunctor R).map (TLDetCat.cap 0) ≫ (evaluationFunctorObjMkIso R 0 1).hom =
      (((tensorPowTwoIso V₂).hom ≫ detCap R) ▷ (determinantGroupLike R 2 ^ (0 : ℤ)).line ≫
        ((determinantGroupLike R 2 ^ (1 : ℤ)).lineTensorIso (determinantGroupLike R 2 ^ (0 : ℤ)) ≪≫
          GroupLike.lineCongr (by rw [zpow_zero, mul_one])).hom) ≫
            (λ_ (determinantGroupLike R 2 ^ (1 : ℤ)).line).inv :=
  detLiftDataMkIso_inv_comp_detTemperleyLiebFunctor_map_cap
    (SpecialLinear.evaluationFunctorObjIso R) (SpecialLinear.evaluationFunctor_sendsSelfDuality R)

/-- **The value on the cup** `(0, 1) ⟶ (2, 0)` is the morphism `detCup`, tensored with the line of
`det ^ 0` and preceded by the inverse of the multiplication of lines. -/
theorem evaluationFunctorObjMkIso_inv_comp_map_cup :
    (evaluationFunctorObjMkIso R 0 1).inv ≫
        (evaluationFunctor R).map (TLDetCat.cup 0) ≫ (evaluationFunctorObjMkIso R 2 0).hom =
      (λ_ (determinantGroupLike R 2 ^ (1 : ℤ)).line).hom ≫
        ((determinantGroupLike R 2 ^ (1 : ℤ)).lineTensorIso (determinantGroupLike R 2 ^ (0 : ℤ)) ≪≫
          GroupLike.lineCongr (by rw [zpow_zero, mul_one])).inv ≫
            (detCup R ≫ (tensorPowTwoIso V₂).inv) ▷ (determinantGroupLike R 2 ^ (0 : ℤ)).line :=
  detLiftDataMkIso_inv_comp_detTemperleyLiebFunctor_map_cup
    (SpecialLinear.evaluationFunctorObjIso R) (SpecialLinear.evaluationFunctor_sendsSelfDuality R)

/-- **The value of a closed circle is `-2`**, for every determinant exponent `a`. -/
@[reassoc (attr := simp)]
theorem evaluationFunctor_map_cup_comp_map_cap (a : ℤ) :
    (evaluationFunctor R).map (TLDetCat.cup a) ≫ (evaluationFunctor R).map (TLDetCat.cap a) =
      (-2 : R) • 𝟙 _ := by
  rw [← Functor.map_comp, TLDetCat.cup_comp_cap, Functor.map_smul, CategoryTheory.Functor.map_id]

/-! ### The restriction to `SL₂` -/

/-- **The composite of the evaluation functor with the restriction to `SL₂`** is the evaluation
functor of `SL₂` on the underlying Temperley–Lieb category. -/
noncomputable def evaluationFunctorCompRestrictIso :
    evaluationFunctor R ⋙ restrictSpecialLinear R 2 ≅
      TLDetCat.forget R (-2 : R) ⋙ SpecialLinear.evaluationFunctor R :=
  (detLiftData (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)).functorCompIso

/-- The isomorphism `evaluationFunctorCompRestrictIso` is monoidal. -/
instance : NatTrans.IsMonoidal (evaluationFunctorCompRestrictIso R).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (detLiftData (SpecialLinear.evaluationFunctorObjIso R)
    (SpecialLinear.evaluationFunctor_sendsSelfDuality R)).functorCompIso.hom)

/-- The component of `evaluationFunctorCompRestrictIso` at `(n, a)`: on `V^⊗n` it is the comparison
of the restriction with tensor powers, followed by the identification of the restriction of `V` with
the standard representation of `SL₂`, and on `det ^ a` it is the identification of the restriction
with the unit object. -/
theorem evaluationFunctorCompRestrictIso_hom_app (X : TLDetCat R (-2 : R)) :
    (evaluationFunctorCompRestrictIso R).hom.app X =
      eqToHom (congrArg (restrictSpecialLinear R 2).obj
        ((evaluationFunctor_obj R X).trans (tensorPowDet_def R 2 _))) ≫
      Functor.OplaxMonoidal.δ (restrictSpecialLinear R 2) (tensorPow V₂ X.strands)
        (determinantGroupLike R 2 ^ X.detExponent).line ≫
      ((((restrictSpecialLinear R 2).mapTensorPowIso V₂ X.strands).hom ≫
          tensorPowMap (standardRestrictIso R 2).inv X.strands ≫
            ((SpecialLinear.evaluationFunctor R).temperleyLiebObjIso
              (SpecialLinear.evaluationFunctorObjIso R) X.strands).inv) ⊗ₘ
        ((TLDetCat.Lines.ofGroupLike _
          (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2)).iso
            X.detExponent).hom) ≫
      (ρ_ ((SpecialLinear.evaluationFunctor R).obj (TLCat.of X.strands))).hom := by
  have h : tensorPowMap (SpecialLinear.evaluationFunctorObjIso R ≪≫ standardRestrictIso R 2).inv
        X.strands ≫ (TLCat.mapObjIso (SpecialLinear.evaluationFunctor R) X.strands).inv =
      tensorPowMap (standardRestrictIso R 2).inv X.strands ≫
        ((SpecialLinear.evaluationFunctor R).temperleyLiebObjIso
          (SpecialLinear.evaluationFunctorObjIso R) X.strands).inv := by
    rw [Iso.trans_inv, tensorPowMap_comp, Category.assoc,
      Functor.temperleyLiebObjIso_inv]
  rw [← h]
  -- The object, the lines and the isomorphisms of `detPowerData` are the ones in the statement, by
  -- definition; see `detPowerData_gen`, `detPowerData_obj`, `detPowerData_genIso` and
  -- `detPowerData_iso`.
  exact (TLDetCat.LiftData.functorCompIso_hom_app _ X).trans
    (TLDetCat.PowerData.liftData_iso_hom (G := SpecialLinear.evaluationFunctor R)
      (W := restrictSpecialLinear R 2) P₂ X)

end TauCeti.GeneralLinear
