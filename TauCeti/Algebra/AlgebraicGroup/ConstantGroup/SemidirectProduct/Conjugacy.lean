/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction

/-!
# Conjugation-invariant functions on a finite semidirect product

Let `J = Spec H ⋊ Γ_R` be the semidirect product of an affine group with a finite group. A function
on `J` that is invariant under conjugation by `J` takes the same value on a point of `Spec H` and on
its translate by a point of `Γ_R`, which is a locally constant map from `Spec A` to `Γ`.

## Main results

* `MonoidHom.conjugationInvariants_apply_coordinateInl_locallyConstantAction`: translation
  by a locally constant map.
* `MonoidHom.conjugationInvariants_apply_coordinateInl_pointsAction`: translation by `γ : Γ`.

## References

* A. Borel, *Automorphic L-functions*, §2, for the semidirect product.
* Mathlib's `SemidirectProduct.inl_aut` writes the action as a conjugation, and
  `TauCeti.HopfAlgebra.conjugationInvariants_apply_conj` evaluates invariants at conjugate points.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.ConstantGroup TauCeti.HopfAlgebra

universe u

namespace MonoidHom

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
  {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H) {A : Type u} [CommRing A] [Algebra R A]
  {F : (action ρ).coordinateHopfAlgebra}

/-- A conjugation-invariant function on the semidirect product takes the same value on a point of
the normal factor and on its translate by a locally constant map from `Spec A` to `Γ`. -/
theorem conjugationInvariants_apply_coordinateInl_locallyConstantAction
    (hF : F ∈ conjugationInvariants R (action ρ).coordinateHopfAlgebra)
    (c : LocallyConstant (PrimeSpectrum A) Γ) (n : WithConv (H →ₐ[R] A)) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom (locallyConstantAction ρ A c n)).ofConv F =
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv F := by
  have hinl (m : WithConv (H →ₐ[R] A)) := (MulEquiv.eq_symm_apply _).2
    (semidirectPointsEquivLocallyConstant_mapDomain_coordinateInl ρ m)
  simp only [hinl, SemidirectProduct.inl_aut, map_mul, map_inv]
  exact conjugationInvariants_apply_conj hF _ _

/-- A conjugation-invariant function is constant on the `Γ`-translates of a point of `Spec H`. -/
theorem conjugationInvariants_apply_coordinateInl_pointsAction
    (hF : F ∈ conjugationInvariants R (action ρ).coordinateHopfAlgebra)
    (γ : Γ) (n : WithConv (H →ₐ[R] A)) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom (pointsAction ρ A γ n)).ofConv F =
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv F := by
  simpa only [locallyConstantAction_const] using
    ρ.conjugationInvariants_apply_coordinateInl_locallyConstantAction hF (.const _ γ) n

end MonoidHom
