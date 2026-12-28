/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Line
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TensorPowDet
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Restrict
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Braided
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.DetLinePairing
public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded.GroupLike
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CentralWeight

/-!
# From the Temperley–Lieb category and `SL₂` to the determinant grading and `GL₂`

Let `R` be a commutative ring and `G` a monoidal functor from the Temperley–Lieb category
`TLCat R δ` to the representations of `SL₂`, which sends the self-dual generating object to the
standard representation with its determinant pairing. This file lifts `G` along the restriction from
`GL₂` to `SL₂`. The lift `TauCeti.GeneralLinear.detTemperleyLiebFunctor` is a functor from the
determinant-graded Temperley–Lieb category to the representations of `GL₂`. Its value at `(n, a)` is
`V^⊗n ⊗ det ^ a` for the standard representation `V` of `GL₂`. The cap goes to the determinant form
`V ⊗ V ⟶ det` and the cup to the morphism `det ⟶ V ⊗ V` with value `e₁ ⊗ e₀ - e₀ ⊗ e₁` at `1`.

The lift is an instance of `TauCeti.TLDetCat.LiftData.functor`. So for linear `G` it is monoidal and
linear, its composite with the restriction to `SL₂` is isomorphic to `G` on the underlying
Temperley–Lieb category (`TauCeti.TLDetCat.LiftData.functorCompIso`), and it is faithful if `G` is.
It is full if `G` is: the scalar matrices show that there are no nonzero morphisms between
`V^⊗n ⊗ det ^ a` and `V^⊗m ⊗ det ^ b` for `n + 2 * a ≠ m + 2 * b`.

The closed circle of the determinant pairing is `-2`, so the loop value of interest is `δ = -2`.

## Main declarations

* `TauCeti.GeneralLinear.detCap`, `TauCeti.GeneralLinear.detCup`: the images of the cap and the cup.
* `TauCeti.GeneralLinear.detPowerData`: the standard representation, the powers of the determinant
  and these morphisms, as data for a functor on the determinant-graded Temperley–Lieb category.
* `TauCeti.GeneralLinear.detLiftData`: the lifting data given by them.
* `TauCeti.GeneralLinear.detTemperleyLiebFunctor`: the functor.
* `TauCeti.GeneralLinear.full_detTemperleyLiebFunctor`: it is full if `G` is.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule SpecialLinear.standardComodule
  SpecialLinear.standardPairing

/-- The standard representation of `GL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- The standard representation of `SL₂`. -/
local notation "S₂" =>
  FGComoduleCat.of (R := R) (C := SpecialLinear.coordinateHopfAlgebra R 2) (Fin 2 → R)

/-! ### The images of the cap and the cup -/

/-- The **determinant form** `V ⊗ V ⟶ det` of the standard representation `V` of `GL₂`. -/
noncomputable def detCap : V₂ ⊗ V₂ ⟶ (determinantGroupLike R 2 ^ (1 : ℤ)).line :=
  FGComoduleCat.detLineCap (det_coefficientMatrix_basisFun R 2) ≫
    (GroupLike.lineCongr (zpow_one _).symm).hom

/-- The determinant form is `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. -/
@[simp]
theorem detCap_tmul (v w : Fin 2 → R) : detCap R (v ⊗ₜ[R] w) = v 0 * w 1 - v 1 * w 0 :=
  (GroupLike.lineCongr_hom_apply _ _).trans <|
    (FGComoduleCat.detLineCap_tmul (det_coefficientMatrix_basisFun R 2) v w).trans <| by
      simp only [Pi.basisFun_repr]
      -- The elements of `GroupLike.line _` are those of `R`, with the same operations.
      rfl

/-- The morphism `det ⟶ V ⊗ V` for the standard representation `V` of `GL₂`. -/
noncomputable def detCup : (determinantGroupLike R 2 ^ (1 : ℤ)).line ⟶ V₂ ⊗ V₂ :=
  (GroupLike.lineCongr (zpow_one _)).hom ≫
    FGComoduleCat.detLineCup (det_coefficientMatrix_basisFun R 2)

/-- The morphism `det ⟶ V ⊗ V` is `r ↦ r • (e₁ ⊗ e₀ - e₀ ⊗ e₁)`. -/
@[simp]
theorem detCup_apply (r : R) : detCup R r =
    r • ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 0 1 : Fin 2 → R) -
      (Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 1 1 : Fin 2 → R)) :=
  (congrArg _ (GroupLike.lineCongr_hom_apply _ r)).trans <|
    (FGComoduleCat.detLineCup_apply (det_coefficientMatrix_basisFun R 2) r).trans <| by
      simp only [Pi.basisFun_apply]

/-- **The closed circle of the determinant form of `GL₂` is `-2`.** -/
@[reassoc (attr := simp)]
theorem detCup_comp_detCap : detCup R ≫ detCap R = (-2 : R) • 𝟙 _ := by
  rw [detCup, detCap, Category.assoc, FGComoduleCat.detLineCup_comp_detLineCap_assoc,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  congr 1
  rw [GroupLike.lineCongr_eq_eqToIso, GroupLike.lineCongr_eq_eqToIso, eqToIso.hom, eqToIso.hom,
    eqToHom_trans, eqToHom_refl]

/-! ### The lift to `GL₂` -/

private theorem standardRestrictIso_hom_tensorHom_hom_apply (t : (Fin 2 → R) ⊗[R] (Fin 2 → R)) :
    ((standardRestrictIso R 2).hom ⊗ₘ (standardRestrictIso R 2).hom) t = t :=
  LinearMap.congr_fun (TensorProduct.ext' (g := ((standardRestrictIso R 2).hom ⊗ₘ
    (standardRestrictIso R 2).hom).hom.toLinearMap) (h := LinearMap.id) fun v w ↦
      (FGComoduleCat.tensorHom_tmul _ _ v w).trans <| congrArg₂ (· ⊗ₜ[R] ·)
        (standardRestrictIso_hom_apply R 2 v) (standardRestrictIso_hom_apply R 2 w)) t

private theorem standardRestrictIso_inv_tensorHom_inv_apply (t : (Fin 2 → R) ⊗[R] (Fin 2 → R)) :
    ((standardRestrictIso R 2).inv ⊗ₘ (standardRestrictIso R 2).inv) t = t :=
  LinearMap.congr_fun (TensorProduct.ext' (g := ((standardRestrictIso R 2).inv ⊗ₘ
    (standardRestrictIso R 2).inv).hom.toLinearMap) (h := LinearMap.id) fun v w ↦
      (FGComoduleCat.tensorHom_tmul _ _ v w).trans <| congrArg₂ (· ⊗ₜ[R] ·)
        (standardRestrictIso_inv_apply R 2 v) (standardRestrictIso_inv_apply R 2 w)) t

private theorem restrict_detCap :
    (restrictSpecialLinear R 2).map (detCap R) ≫ ((TLDetCat.Lines.ofGroupLike _
        (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2)).iso 1).hom =
      Functor.OplaxMonoidal.δ (restrictSpecialLinear R 2) V₂ V₂ ≫
        ((standardRestrictIso R 2).inv ⊗ₘ (standardRestrictIso R 2).inv) ≫ ε_ S₂ S₂ :=
  FGComoduleCat.hom_ext_toLinearMap <| TensorProduct.ext' fun v w ↦
    -- All maps in the statement other than the two forms are identities on elements.
    ((TLDetCat.Lines.ofGroupLike_iso_hom_apply _
      (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2) 1 _).trans
        (detCap_tmul R v w)).trans <|
          ((congrArg (ε_ S₂ S₂) (standardRestrictIso_inv_tensorHom_inv_apply R (v ⊗ₜ[R] w))).trans
            (SpecialLinear.standardPairing_evaluation_tmul R v w)).symm

private theorem restrict_detCup :
    ((TLDetCat.Lines.ofGroupLike _
        (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2)).iso 1).inv ≫
        (restrictSpecialLinear R 2).map (detCup R) =
      η_ S₂ S₂ ≫ ((standardRestrictIso R 2).hom ⊗ₘ (standardRestrictIso R 2).hom) ≫
        Functor.LaxMonoidal.μ (restrictSpecialLinear R 2) V₂ V₂ :=
  FGComoduleCat.hom_ext_toLinearMap <| LinearMap.ext fun r ↦
    -- All maps in the statement other than the two vectors are identities on elements.
    ((congrArg (detCup R) (TLDetCat.Lines.ofGroupLike_iso_inv_apply _
      (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2) 1 r)).trans
        (detCup_apply R r)).trans <|
        ((standardRestrictIso_hom_tensorHom_hom_apply R _).trans
          (SpecialLinear.standardPairing_coevaluation_apply R r)).symm

variable {R} {δ : R}
  {G : TLCat R δ ⥤ FGComoduleCat.{u, u, u} R (SpecialLinear.coordinateHopfAlgebra R 2)}
  [G.Monoidal] (e : G.obj (TLCat.of 1) ≅ FGComoduleCat.of (Fin 2 → R))
  (he : SendsSelfDuality G (FGComoduleCat.of (Fin 2 → R)) e)

/-- The standard representation of `GL₂`, the powers of the determinant and the morphisms `detCap`
and `detCup`, as data for a lift of `G` to the determinant-graded Temperley–Lieb category. Here `G`
is a monoidal functor to the representations of `SL₂` that sends the self-duality of one point to
the determinant pairing of the standard representation. -/
@[expose]
noncomputable def detPowerData : TLDetCat.PowerData G (restrictSpecialLinear R 2) :=
  TLDetCat.PowerData.ofSelfDuality (G := G) (W := restrictSpecialLinear R 2)
    (TLDetCat.Lines.ofGroupLike _
      (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2))
    V₂ e he (standardRestrictIso R 2) (detCap R) (detCup R)
    (by exact restrict_detCap R) (by exact restrict_detCup R)

@[simp]
theorem detPowerData_gen : (detPowerData e he).gen = V₂ := (rfl)

@[simp]
theorem detPowerData_obj (a : ℤ) :
    (detPowerData e he).obj a = (determinantGroupLike R 2 ^ a).line := (rfl)

@[simp]
theorem detPowerData_genIso : (detPowerData e he).genIso = e ≪≫ standardRestrictIso R 2 := (rfl)

@[simp]
theorem detPowerData_cap : (detPowerData e he).cap = detCap R := (rfl)

@[simp]
theorem detPowerData_cup : (detPowerData e he).cup = detCup R := (rfl)

@[simp]
theorem detPowerData_one :
    (detPowerData e he).one =
      GroupLike.lineOneIso.symm ≪≫ GroupLike.lineCongr (zpow_zero _).symm := (rfl)

@[simp]
theorem detPowerData_mul (a b : ℤ) :
    (detPowerData e he).mul a b =
      (determinantGroupLike R 2 ^ a).lineTensorIso (determinantGroupLike R 2 ^ b) ≪≫
        GroupLike.lineCongr (zpow_add _ a b).symm := (rfl)

/-- The identification of the restricted lines with the unit object is that of
`TauCeti.TLDetCat.Lines.ofGroupLike`. -/
@[simp]
theorem detPowerData_iso (a : ℤ) :
    (detPowerData e he).iso a = (TLDetCat.Lines.ofGroupLike _
      (SpecialLinear.mapGroupLike_coordinateMap_determinantGroupLike R 2)).iso a := (rfl)

-- The two element lemmas below are not `@[simp]`, as for `TLDetCat.Lines.ofGroupLike`. In both, the
-- object of `detPowerData` in degree `a` is that of `Lines.ofGroupLike`, by definition.

/-- The identification of the restricted lines with the unit object is the identity on elements. -/
theorem detPowerData_iso_hom_apply (a : ℤ) (r : R) : ((detPowerData e he).iso a).hom r = r := by
  rw [detPowerData_iso]
  exact TLDetCat.Lines.ofGroupLike_iso_hom_apply _ _ a r

/-- The identification of the unit object with the restricted lines is the identity on elements. -/
theorem detPowerData_iso_inv_apply (a : ℤ) (r : R) : ((detPowerData e he).iso a).inv r = r := by
  rw [detPowerData_iso]
  exact TLDetCat.Lines.ofGroupLike_iso_inv_apply _ _ a r

/-- The multiplication `det ⊗ det ^ 0 ≅ det` of the lines in `detPowerData`. -/
private theorem detPowerData_mul_one_zero :
    (detPowerData e he).mul 1 0 ≪≫ eqToIso (congrArg (detPowerData e he).obj (add_zero 1)) =
      (determinantGroupLike R 2 ^ (1 : ℤ)).lineTensorIso (determinantGroupLike R 2 ^ (0 : ℤ)) ≪≫
        GroupLike.lineCongr (by rw [zpow_zero, mul_one]) := by
  rw [detPowerData_mul, GroupLike.lineCongr_eq_eqToIso]
  -- The objects of `detPowerData` are the lines, by definition (`detPowerData_obj`).
  exact (Iso.trans_assoc _ _ _).trans (congrArg _ (eqToIso_trans _ _))

/-- The lifting data given by `detPowerData`. The value at `(n, a)` is `V^⊗n ⊗ det ^ a`. -/
noncomputable abbrev detLiftData : TLDetCat.LiftData R δ G (restrictSpecialLinear R 2) :=
  TLDetCat.PowerData.liftData (G := G) (W := restrictSpecialLinear R 2) (detPowerData e he)

/-- The value of `detLiftData` at `(n, a)` is `V^⊗n ⊗ det ^ a`, as an isomorphism. -/
noncomputable abbrev detLiftDataMkIso (n : ℕ) (a : ℤ) :
    (detLiftData e he).obj (TLDetCat.mk n a) ≅
      tensorPow V₂ n ⊗ (determinantGroupLike R 2 ^ a).line :=
  TLDetCat.PowerData.liftDataMkIso (G := G) (W := restrictSpecialLinear R 2) (detPowerData e he) n a

variable [G.Additive] [G.Linear R]

/-- **The lift to `GL₂`** of a linear monoidal functor `G` from the Temperley–Lieb category to the
representations of `SL₂` that sends the self-duality of one point to the determinant pairing of the
standard representation. It is an abbreviation, so that the results on
`TauCeti.TLDetCat.LiftData.functor` apply to it. -/
noncomputable abbrev detTemperleyLiebFunctor :
    TLDetCat R δ ⥤ FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  (detLiftData e he).functor

/-- **The value at `(n, a)` is `V^⊗n ⊗ det ^ a`.** -/
theorem detTemperleyLiebFunctor_obj (X : TLDetCat R δ) :
    (detTemperleyLiebFunctor e he).obj X = tensorPowDet R 2 (X.strands, X.detExponent) := by
  rw [TLDetCat.LiftData.functor_obj, TLDetCat.PowerData.liftData_obj, tensorPowDet_def,
    detPowerData_gen, detPowerData_obj]

/-- **The value on the cap** `(2, 0) ⟶ (0, 1)` is the determinant form, tensored with the line of
`det ^ 0` and followed by the multiplication of lines. -/
theorem detLiftDataMkIso_inv_comp_detTemperleyLiebFunctor_map_cap :
    (detLiftDataMkIso e he 2 0).inv ≫
        (detTemperleyLiebFunctor e he).map (TLDetCat.cap 0) ≫
          (detLiftDataMkIso e he 0 1).hom =
      (((tensorPowTwoIso V₂).hom ≫ detCap R) ▷ (determinantGroupLike R 2 ^ (0 : ℤ)).line ≫
        ((determinantGroupLike R 2 ^ (1 : ℤ)).lineTensorIso (determinantGroupLike R 2 ^ (0 : ℤ)) ≪≫
          GroupLike.lineCongr (by rw [zpow_zero, mul_one])).hom) ≫
            (λ_ (determinantGroupLike R 2 ^ (1 : ℤ)).line).inv := by
  rw [TLDetCat.LiftData.functor_map_cap, ← detPowerData_mul_one_zero e he, Iso.trans_hom,
    eqToIso.hom]
  exact TLDetCat.PowerData.liftDataMkIso_inv_comp_cap (G := G) (W := restrictSpecialLinear R 2)
    (detPowerData e he)

/-- **The value on the cup** `(0, 1) ⟶ (2, 0)` is the morphism `detCup`, tensored with the line of
`det ^ 0` and preceded by the inverse of the multiplication of lines. -/
theorem detLiftDataMkIso_inv_comp_detTemperleyLiebFunctor_map_cup :
    (detLiftDataMkIso e he 0 1).inv ≫
        (detTemperleyLiebFunctor e he).map (TLDetCat.cup 0) ≫
          (detLiftDataMkIso e he 2 0).hom =
      (λ_ (determinantGroupLike R 2 ^ (1 : ℤ)).line).hom ≫
        ((determinantGroupLike R 2 ^ (1 : ℤ)).lineTensorIso (determinantGroupLike R 2 ^ (0 : ℤ)) ≪≫
          GroupLike.lineCongr (by rw [zpow_zero, mul_one])).inv ≫
            (detCup R ≫ (tensorPowTwoIso V₂).inv) ▷ (determinantGroupLike R 2 ^ (0 : ℤ)).line := by
  rw [TLDetCat.LiftData.functor_map_cup, ← detPowerData_mul_one_zero e he, Iso.trans_inv,
    eqToIso.inv]
  exact TLDetCat.PowerData.liftDataMkIso_inv_comp_cup (G := G) (W := restrictSpecialLinear R 2)
    (detPowerData e he)

/-- **The lift to `GL₂` is full if `G` is.** -/
theorem full_detTemperleyLiebFunctor [G.Full] : (detTemperleyLiebFunctor e he).Full :=
  TLDetCat.PowerData.full_functor (G := G) (W := restrictSpecialLinear R 2) (detPowerData e he)
    fun X Y h g ↦ by
      rw [TLDetCat.obj_deg, TLDetCat.obj_deg] at h
      -- The source and the target of `g` are `tensorPowDet R 2 _` by `tensorPowDet_def`.
      revert g
      rw [detPowerData_gen, detPowerData_obj, detPowerData_obj,
        ← tensorPowDet_def R 2 (X.strands, X.detExponent),
        ← tensorPowDet_def R 2 (Y.strands, Y.detExponent)]
      exact tensorPowDet_hom_eq_zero h

end TauCeti.GeneralLinear
