/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.SemilinearEquiv

/-!
# Invertible Frobenius operators

Over a commutative ring with an automorphism `σ`, a linearized Frobenius module is a
difference module. Its Frobenius is a semilinear equivalence with inverse semilinear over
`σ⁻¹`. Conversely, any such operator on a module defines a linearization on that same
module. A horizontal map commutes with both the forward and the inverse operators.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Convention 1.5.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, §2.1.1.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] {σ : R ≃+* R}

/-- The semilinear automorphism associated to a linearized Frobenius module. -/
def frobeniusEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    M.carrier ≃ₛₗ[(σ : R →+* R)] M.carrier :=
  ModuleCat.extendScalarsIsoEquivSemilinearEquiv σ _ _ M.linearization

@[simp] theorem frobeniusEquiv_apply (M : FrobeniusModuleCat (σ : R →+* R)) (m : M.carrier) :
    M.frobeniusEquiv m = M.frobenius m :=
  (ModuleCat.extendScalarsIsoEquivSemilinearEquiv_apply σ M.linearization m).trans
    (M.frobenius_apply m).symm

@[simp] theorem toLinearMap_frobeniusEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    M.frobeniusEquiv.toLinearMap = M.frobenius :=
  LinearMap.ext (M.frobeniusEquiv_apply)

/-- The Frobenius of a module linearized along a ring automorphism is bijective. -/
theorem frobenius_bijective (M : FrobeniusModuleCat (σ : R →+* R)) :
    Function.Bijective M.frobenius := by
  rw [← M.toLinearMap_frobeniusEquiv]
  exact M.frobeniusEquiv.bijective

@[simp] theorem frobenius_frobeniusEquiv_symm (M : FrobeniusModuleCat (σ : R →+* R))
    (m : M.carrier) : M.frobenius (M.frobeniusEquiv.symm m) = m := by
  simpa only [frobeniusEquiv_apply] using M.frobeniusEquiv.apply_symm_apply m

@[simp] theorem frobeniusEquiv_symm_frobenius (M : FrobeniusModuleCat (σ : R →+* R))
    (m : M.carrier) : M.frobeniusEquiv.symm (M.frobenius m) = m := by
  simpa only [frobeniusEquiv_apply] using M.frobeniusEquiv.symm_apply_apply m

/-- A horizontal map intertwines the inverse Frobenius operators. -/
@[simp] theorem map_frobeniusEquiv_symm {M N : FrobeniusModuleCat (σ : R →+* R)} (f : M ⟶ N)
    (m : M.carrier) : f.hom.f (M.frobeniusEquiv.symm m) = N.frobeniusEquiv.symm (f.hom.f m) :=
  Function.Semiconj.inverses_right (map_frobenius f)
    M.frobenius_frobeniusEquiv_symm N.frobeniusEquiv_symm_frobenius m

/-- The linearized Frobenius module with prescribed invertible semilinear operator. -/
@[expose] def ofFrobeniusEquiv (M : ModuleCat.{u} R) (F : M ≃ₛₗ[(σ : R →+* R)] M) :
    FrobeniusModuleCat (σ : R →+* R) where
  carrier := M
  linearization := (ModuleCat.extendScalarsIsoEquivSemilinearEquiv σ M M).symm F

@[simp] theorem ofFrobeniusEquiv_carrier (M : ModuleCat.{u} R) (F : M ≃ₛₗ[(σ : R →+* R)] M) :
    (ofFrobeniusEquiv M F).carrier = M := (rfl)

/-- Extracting the operator from its linearization recovers the original equivalence. -/
@[simp] theorem frobeniusEquiv_ofFrobeniusEquiv (M : ModuleCat.{u} R) (F : M ≃ₛₗ[(σ : R →+* R)] M) :
    (ofFrobeniusEquiv M F).frobeniusEquiv = F :=
  (ModuleCat.extendScalarsIsoEquivSemilinearEquiv σ M M).apply_symm_apply F

@[simp] theorem frobenius_ofFrobeniusEquiv (M : ModuleCat.{u} R) (F : M ≃ₛₗ[(σ : R →+* R)] M) :
    (ofFrobeniusEquiv M F).frobenius = F.toLinearMap := by
  rw [← toLinearMap_frobeniusEquiv, frobeniusEquiv_ofFrobeniusEquiv]

/-- Reconstructing from the operator recovers the original linearized module. -/
@[simp] theorem ofFrobeniusEquiv_frobeniusEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    ofFrobeniusEquiv M.carrier M.frobeniusEquiv = M := by
  obtain ⟨V, L⟩ := M
  exact congrArg (FrobeniusModuleCat.mk V)
    ((ModuleCat.extendScalarsIsoEquivSemilinearEquiv σ V V).symm_apply_apply L)

end TauCeti.FrobeniusModuleCat
