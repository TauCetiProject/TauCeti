/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Affine.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Affine.RestrictScalars

/-!
# Coherent formal modules on the formal completion of an affine scheme

Let `R` be a commutative ring and `J` an ideal of `R`. Combining
`TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Affine.Basic` and
`TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Affine.RestrictScalars`, this
file provides the Noetherian specialization `coherentFormalModuleEquivSpec` (Stacks, Lemma 30.23.1)
for any ideal `J` of a Noetherian ring `R`, specializing `coherentFormalModuleEquivSpecOfFG` to
the Noetherian case `J.FG := IsNoetherian.noetherian J`.

## Main definitions

* `AlgebraicGeometry.Scheme.formalCompletion.coherentFormalModuleEquivSpec`:
  equivalence `FGModuleCat (AdicCompletion J R) ≌ CoherentFormalModule ((Spec R)/V(J))` for a
  Noetherian ring `R` (Stacks, Lemma 30.23.1).

## References

* [Stacks Project, Lemma 30.23.1](https://stacks.math.columbia.edu/tag/087W).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

noncomputable section

variable {R : Type u} [CommRing R]

/-- **Coherent formal modules on `(Spec R)/V(J)` over a Noetherian ring** (Stacks, Lemma 30.23.1):
for any ideal `J` of a Noetherian ring `R`, coherent formal modules on the formal completion of
`Spec R` along `V(J)` are equivalent to finite modules over the `J`-adic completion
`AdicCompletion J R`. -/
@[stacks 087W]
def coherentFormalModuleEquivSpec (J : Ideal R) [IsNoetherianRing R] :
    FGModuleCat.{u} (AdicCompletion J R) ≌
      CoherentFormalModule
        ((Spec (CommRingCat.of R)).formalCompletion
          (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))) :=
  coherentFormalModuleEquivSpecOfFG J (IsNoetherian.noetherian J)

/-- `coherentFormalModuleEquivSpec J` specializes `coherentFormalModuleEquivSpecOfFG J` to the
canonical Noetherian finite-generation witness `IsNoetherian.noetherian J`. -/
theorem coherentFormalModuleEquivSpec_eq (J : Ideal R) [IsNoetherianRing R] :
    coherentFormalModuleEquivSpec J =
      coherentFormalModuleEquivSpecOfFG J (IsNoetherian.noetherian J) :=
  (rfl)

/-- `coherentFormalModuleEquivSpec J` preserves addition of morphisms. -/
instance (J : Ideal R) [IsNoetherianRing R] :
    (coherentFormalModuleEquivSpec J).functor.Additive := by
  have fg : J.FG := IsNoetherian.noetherian J
  exact inferInstanceAs (coherentFormalModuleEquivSpecOfFG J fg).functor.Additive

/-- The inverse of `coherentFormalModuleEquivSpec J` transports along
`(specIsoSpfCompletion J (IsNoetherian.noetherian J)).inv` and takes the inverse limit of
levelwise global sections over the completed ring. -/
@[simp]
theorem coherentFormalModuleEquivSpec_inverse (J : Ideal R) [IsNoetherianRing R] :
    (coherentFormalModuleEquivSpec J).inverse =
      CoherentFormalModule.pullback
          (specIsoSpfCompletion J (IsNoetherian.noetherian J)).inv ⋙
        @CoherentFormalModule.finiteSectionsLim _ _
          (AdicRing.completion J (IsNoetherian.noetherian J)).ideal
          (AdicCompletion.isAdicComplete_self J (IsNoetherian.noetherian J)).toIsPrecomplete := by
  rw [coherentFormalModuleEquivSpec_eq]
  exact coherentFormalModuleEquivSpecOfFG_inverse J (IsNoetherian.noetherian J)

end

end AlgebraicGeometry.Scheme.formalCompletion
