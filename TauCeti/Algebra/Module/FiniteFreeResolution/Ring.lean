/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rings with finite free resolutions

The finite free resolution hypothesis on finitely generated modules occurs in Serre's theorem
and in computations of `K₁` for Laurent polynomial rings. It implies that the ring is Noetherian,
that finitely generated projectives are stably free, and that finitely generated modules have
finite projective dimension. The property passes to polynomial and Laurent polynomial rings.

## Main definitions

* `TauCeti.Module.HasFiniteFreeResolutions R`: every finitely generated `R`-module has a finite
  free resolution.

## Main results

* `TauCeti.Module.HasFiniteFreeResolutions.isNoetherianRing`: such a ring is Noetherian.
* `TauCeti.Module.hasFiniteFreeResolutions_of_isPrincipalIdealRing`: principal ideal domains.
* `TauCeti.Module.HasFiniteFreeResolutions.isStablyFree`: finite projectives are stably free.
* `TauCeti.Module.HasFiniteFreeResolutions.exists_hasProjectiveDimensionLE`: finite modules have
  finite projective dimension.
-/

public section

namespace TauCeti.Module

universe u

/-- Every finitely generated `R`-module has a finite free resolution. -/
def HasFiniteFreeResolutions (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], HasFiniteFreeResolution R M

/-- A ring has finite free resolutions exactly when each finitely generated module over it has
one. -/
theorem hasFiniteFreeResolutions_iff {R : Type u} [Ring R] :
    HasFiniteFreeResolutions R ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasFiniteFreeResolution R M :=
  Iff.rfl

/-- A ring with finite free resolutions is left Noetherian. -/
theorem HasFiniteFreeResolutions.isNoetherianRing {R : Type u} [Ring R]
    (h : HasFiniteFreeResolutions R) : IsNoetherianRing R := by
  refine isNoetherianRing_of_forall_exists_isFPD fun M _ _ _ => ?_
  obtain ⟨n, hn⟩ := hasFiniteFreeResolution_iff.mp (h M)
  exact ⟨n, hn.isFPD⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Having finite free resolutions is invariant under ring isomorphisms. -/
theorem HasFiniteFreeResolutions.of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (h : HasFiniteFreeResolutions R) : HasFiniteFreeResolutions S := by
  intro M _ _ _
  let : Module R M := Module.compHom M (e : R →+* S)
  let σ : M ≃ₛₗ[(e : R →+* S)] M := { AddEquiv.refl M with map_smul' := fun _ _ => rfl }
  have : Module.Finite R M := Module.Finite.of_surjective σ.symm.toLinearMap σ.symm.surjective
  obtain ⟨k, hk⟩ := hasFiniteFreeResolution_iff.mp (h M)
  exact (hk.of_ringEquiv e σ).hasFiniteFreeResolution

/-- Every finite module over a principal ideal domain has a finite free resolution. -/
theorem hasFiniteFreeResolutions_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : HasFiniteFreeResolutions R := by
  intro M _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact (HasFiniteFreeResolutionLE.succ_of_surjective (n := 0) hf
    hasFiniteFreeResolutionLE_zero).hasFiniteFreeResolution

/-- Finite projective modules over a ring with finite free resolutions are stably free. -/
theorem HasFiniteFreeResolutions.isStablyFree {R : Type u} [Ring R]
    (h : HasFiniteFreeResolutions R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : Module.IsStablyFree R M :=
  (h M).isStablyFree

/-- Finite modules over a ring with finite free resolutions have finite projective dimension. -/
theorem HasFiniteFreeResolutions.exists_hasProjectiveDimensionLE {R : Type u} [Ring R]
    (h : HasFiniteFreeResolutions R) (M : ModuleCat.{u} R) (_ : Module.Finite R M) :
    ∃ n, CategoryTheory.HasProjectiveDimensionLE M n := by
  obtain ⟨n, hn⟩ := hasFiniteFreeResolution_iff.mp (h M)
  exact ⟨n, (isFPD_iff_hasProjectiveDimensionLE.mp hn.isFPD).2⟩

end TauCeti.Module
