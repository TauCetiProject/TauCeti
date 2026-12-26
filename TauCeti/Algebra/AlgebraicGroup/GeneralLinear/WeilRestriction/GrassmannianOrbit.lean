/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Closure
public import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.UnitGroup

/-!
# Orbits of `Res_{B/R} GLₙ` on the submodules of `Bⁿ`

Let `B` be a commutative algebra over a commutative ring `R` that is finitely generated and
projective as an `R`-module. This file studies the closures of the orbits of `Res_{B/R} GLₙ` on the
Grassmannian of rank-`k` quotients of the `R`-module `Bⁿ`, for the action
`TauCeti.Algebra.WeilRestriction.generalLinearStandardComodule`. For `B = R[X] ⧸ (Q)` with `Q`
monic, the group is the group of jets of `GLₙ` along the divisor `Q = 0`.

If `B' = B ⊗[R] R'`, then the base change `Res_{B'/R'} GLₙ ⟶ Res_{B/R} GLₙ`
(`TauCeti.Algebra.WeilRestriction.generalLinearBaseChange`) is compatible with the actions on `B'ⁿ`
and `Bⁿ`. So the results on orbit closures and base change of
`TauCeti.Comodule.grassmannianOrbitClosure` apply to these groups. Moreover the coordinate ring of
`Res_{B/R} GLₙ` is a domain when `R` is, even when `B` is not reduced, so over a domain its orbit
closures are integral.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.generalLinearGrassmannianOrbitMap_comp_grassmannianSchemeHom`:
  the orbit morphisms are compatible with base change.
* `TauCeti.Algebra.WeilRestriction.isIntegral_generalLinearGrassmannianOrbitClosure`:
  over a domain the orbit closures are integral.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i and Chapter 7.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian WithConv
open TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section BaseChange

variable {R B R' B' : Type u} [CommRing R] [CommRing B] [CommRing R'] [CommRing B'] [Algebra R B]
  [Algebra R R'] [Algebra R' B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R R' B']
  [IsScalarTower R B B'] [Algebra.IsPushout R B R' B'] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R' B'] [Module.Projective R' B'] {n : ℕ}

attribute [local instance] generalLinearStandardComodule

/-- **Orbit morphisms and base change.** Let `W ⊆ Bⁿ` and `W' ⊆ B'ⁿ` be points of the Grassmannians
of rank-`k` quotients such that the image of `W` in `B'ⁿ` is contained in `W'`. Then the orbit
morphism of `W'` lies over the orbit morphism of `W`. -/
theorem generalLinearGrassmannianOrbitMap_comp_grassmannianSchemeHom {k : ℕ}
    {W : G(k, Fin n → B; R)} {W' : G(k, Fin n → B'; R')}
    (hW : ∀ m ∈ W.toSubmodule, algebraMap B B' ∘ m ∈ W'.toSubmodule) :
    Comodule.grassmannianOrbitMap
        (WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)) W' ≫
        (Algebra.IsPushout.isBaseChange_compLeft R B R' B' (Fin n)).grassmannianSchemeHom k =
      generalLinearBaseChange R B R' B' n ≫ Comodule.grassmannianOrbitMap
        (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W := by
  let H' := WeilRestriction R' B' (GeneralLinear.coordinateHopfAlgebra B' n)
  let : Algebra R H' := ((algebraMap R' H').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' H' := .of_algebraMap_eq' rfl
  have h := specMap_comp_generalLinearBaseChange (R := R) (B := B) (.id R' H')
  rw [AlgHom.id_toRingHom, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at h
  have hf := Algebra.IsPushout.isBaseChange_compLeft R B R' B' (Fin n)
  rw [Comodule.grassmannianOrbitMap_eq_toSchemeHom,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
    hf.grassmannianEquiv_grassmannianOrbitPoint hW
      ((generalLinearPoints R B n H').symm (Matrix.GeneralLinearGroup.map
        (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : _ →+* _)
          (generalLinearPoints R' B' n H' (toConv (.id R' H'))))) _ fun m ↦ ?_]
  · -- the universal point of `Res_{B'/R'} GLₙ` is the point classified by the identity
    rw [h, Comodule.specMap_comp_grassmannianOrbitMap]
  · -- in coordinates both points act through the same matrix
    apply (TensorProduct.piRightComm R H' fun _ ↦ B).injective
    ext i
    rw [Algebra.IsPushout.piRightComm_cancelBaseChange, piRightComm_endOfPoint_generalLinear,
      piRightComm_endOfPoint_generalLinear, MulEquiv.apply_symm_apply,
      ← hf.cancelBaseChange_tmul H' (1 : H') m,
      funext (Algebra.IsPushout.piRightComm_cancelBaseChange (R := R) (B := B) (1 ⊗ₜ _)),
      Matrix.GeneralLinearGroup.val_map_apply]
    -- the isomorphism of coefficient rings acts on vectors and matrices as a ring homomorphism
    exact RingHom.map_mulVec
      (Algebra.IsPushout.cancelBaseChangeAlg R B R' B' H' : B' ⊗[R'] H' →+* B ⊗[R] H') _ _ i

end BaseChange

section OrbitClosure

attribute [local instance] generalLinearStandardComodule

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B] {n k : ℕ}

/-- Over a domain `R`, the closures of the orbits of `Res_{B/R} GLₙ` on the submodules of `Bⁿ` are
integral schemes. The algebra `B` need not be reduced. -/
theorem isIntegral_generalLinearGrassmannianOrbitClosure [IsDomain R] (W : G(k, Fin n → B; R)) :
    IsIntegral (Comodule.grassmannianOrbitClosure
      (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) W) := by
  have : IsDomain (WeilRestriction R B (GeneralLinear.coordinateHopfAlgebra B n)) :=
    (isDomain_generalLinear_iff R B n).2 ‹_›
  infer_instance

end OrbitClosure

end TauCeti.Algebra.WeilRestriction
