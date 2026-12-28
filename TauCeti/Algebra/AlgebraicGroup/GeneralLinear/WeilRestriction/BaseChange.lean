/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.WeilRestriction.Semilinear

/-!
# Base change of the Weil restriction of `GLₙ`

Let `B` be a finite projective commutative algebra over a commutative ring `R`, let `R'` be an
`R`-algebra, and let `B' = B ⊗[R] R'`. Then `Res_{B'/R'} GLₙ` is the base change of `Res_{B/R} GLₙ`
to `R'`. On points over an `R'`-algebra `T` this is the identification
`GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`. The isomorphism combines the base change of Weil restrictions
(`TauCeti.Algebra.WeilRestriction.baseChangeAlgEquiv`) with that of `GLₙ`
(`TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv`).

## Main declarations

* `TauCeti.Algebra.WeilRestriction.generalLinearBaseChangeAlgEquiv`: the isomorphism of coordinate
  rings, with its effect on points
  `TauCeti.Algebra.WeilRestriction.generalLinearPoints_comp_generalLinearBaseChangeAlgEquiv`.
* `TauCeti.Algebra.WeilRestriction.generalLinearBaseChange`: the morphism
  `Res_{B'/R'} GLₙ ⟶ Res_{B/R} GLₙ`, which is cartesian over `Spec R' ⟶ Spec R`
  (`TauCeti.Algebra.WeilRestriction.isPullback_generalLinearBaseChange`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section Ring

variable (R B R' B' : Type*) [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R' B'] [Module.Projective R' B'] (n : ℕ)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **`Res_{B/R} GLₙ` commutes with base change**: for `B' = B ⊗[R] R'`, the coordinate ring of
`Res_{B'/R'} GLₙ` is the scalar extension to `R'` of the coordinate ring of `Res_{B/R} GLₙ`. -/
noncomputable def generalLinearBaseChangeAlgEquiv :
    R' ⊗[R] WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) ≃ₐ[R']
      WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n) :=
  let e : B' ⊗[B] GeneralLinear.coordinateHopfAlgebra B n ≃ₐ[B']
      GeneralLinear.coordinateHopfAlgebra B' n :=
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv B B' n).toAlgEquiv
  (baseChangeAlgEquiv R B (GeneralLinear.coordinateHopfAlgebra B n) R' B' _).trans
    (semilinearEquiv .refl e.toRingEquiv fun b ↦
      (congrFun e.coe_toRingEquiv _).trans (e.commutes b))

variable {R B R' B' n}

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- On points over an `R'`-algebra `T`, `generalLinearBaseChangeAlgEquiv` is the identification
`GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`. -/
theorem generalLinearPoints_comp_generalLinearBaseChangeAlgEquiv {T : Type*} [CommRing T]
    [Algebra R' T] [Algebra R T] [IsScalarTower R R' T]
    (g : WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n) →ₐ[R'] T) :
    generalLinearPoints R B n T (toConv (((g.comp
        (generalLinearBaseChangeAlgEquiv R B R' B' n).toAlgHom).restrictScalars R).comp
          Algebra.TensorProduct.includeRight)) =
      Matrix.GeneralLinearGroup.map (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T : _ →+* _)
        (generalLinearPoints R' B' n T (toConv g)) := by
  let C := GeneralLinear.coordinateHopfAlgebra B n
  let e : B' ⊗[B] C ≃ₐ[B'] GeneralLinear.coordinateHopfAlgebra B' n :=
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv B B' n).toAlgEquiv
  have he : (generalLinearBaseChangeAlgEquiv R B R' B' n).toAlgHom =
      (map R' B' e.toAlgHom).comp (baseChangeAlgEquiv R B C R' B' (B' ⊗[B] C)).toAlgHom := by
    rw [← semilinearMap_refl]
    ext x
    simp [generalLinearBaseChangeAlgEquiv, e, C]
  ext i j
  -- `e` maps the generic matrix over `B` to the generic matrix over `B'`
  have hX : e (algebraMap (GeneralLinear.coordinateHopfAlgebra B n) (B' ⊗[B] C)
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv B n
        (GeneralLinear.coordinateRingMap B n (MvPolynomial.X (i, j))))) =
        GeneralLinear.coordinateHopfAlgebraAlgEquiv B' n
          (GeneralLinear.coordinateRingMap B' n (MvPolynomial.X (i, j))) := by
    rw [Algebra.TensorProduct.right_algebraMap_apply]
    exact GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X B B' n i j
  rw [Matrix.GeneralLinearGroup.map_apply, generalLinearPoints_apply, generalLinearPoints_apply,
    ofConv_toConv, ofConv_toConv, he, ← AlgHom.comp_assoc, homEquiv_comp_baseChangeAlgEquiv,
    homEquiv_comp_map]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.coe_toAlgHom',
    AlgEquiv.toAlgHom_apply, RingHom.coe_coe, hX]

end Ring

section Scheme

variable (R B R' B' : Type u) [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R' B'] [Module.Projective R' B'] (n : ℕ)

/-- The projection `Res_{B'/R'} GLₙ ⟶ Res_{B/R} GLₙ` for `B' = B ⊗[R] R'`, given on coordinate rings
by `generalLinearBaseChangeAlgEquiv`. -/
noncomputable def generalLinearBaseChange :
    Spec (.of (WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n))) ⟶
      Spec (.of (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n))) :=
  Spec.map <| CommRingCat.ofHom <|
    (generalLinearBaseChangeAlgEquiv R B R' B' n).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[R] R' ⊗[R] _).toRingHom

variable {R B R' B' n} in
/-- On points over an `R'`-algebra `T`, `generalLinearBaseChange` is the identification
`GLₙ(B' ⊗[R'] T) = GLₙ(B ⊗[R] T)`. -/
theorem specMap_comp_generalLinearBaseChange {T : Type u} [CommRing T] [Algebra R' T]
    [Algebra R T] [IsScalarTower R R' T]
    (g : WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n) →ₐ[R'] T) :
    Spec.map (CommRingCat.ofHom (g : _ →+* T)) ≫ generalLinearBaseChange R B R' B' n =
      Spec.map (CommRingCat.ofHom (((generalLinearPoints R B n T).symm
        (Matrix.GeneralLinearGroup.map (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' T : _ →+* _)
          (generalLinearPoints R' B' n T (toConv g)))).ofConv : _ →+* T)) := by
  rw [← generalLinearPoints_comp_generalLinearBaseChangeAlgEquiv, MulEquiv.symm_apply_apply,
    ofConv_toConv, generalLinearBaseChange, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun x ↦ ?_)
  simp

/-- **`Res_{B/R} GLₙ` commutes with base change**: for `B' = B ⊗[R] R'` the group scheme
`Res_{B'/R'} GLₙ` is the base change of `Res_{B/R} GLₙ` to `R'`. -/
theorem isPullback_generalLinearBaseChange :
    IsPullback (generalLinearBaseChange R B R' B' n)
      (Spec.map (CommRingCat.ofHom (algebraMap R' _)))
      (Spec.map (CommRingCat.ofHom (algebraMap R _)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  rw [generalLinearBaseChange]
  exact TauCeti.AlgebraicGeometry.isPullback_SpecMap_of_algEquiv _

end Scheme

end TauCeti.Algebra.WeilRestriction
