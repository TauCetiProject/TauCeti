/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Retract closure and local summand characterization of finite locally free sheaves

Quasicoherent `𝒪_X`-modules are stable under retracts because they are closed under ambient
kernels (`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_isClosedUnderKernels`).

Combined with the affine dictionary (`TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff`),
retract closure passes to finite locally free sheaves: on an affine open `Spec R`, a retract of a
finite locally free sheaf is quasi-coherent and its module of global sections is a retract of a
finitely generated projective `R`-module, hence again finitely generated and projective. Checking on
an affine open cover extends retract closure to an arbitrary scheme
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_retract`).

This yields the Thomason–Trobaugh pointwise local summand characterization of finite local
freeness on a scheme `X` (`isFiniteLocallyFree_iff_forall_exists_retract_free`): `M` is finite
locally free if and only if every point of `X` has an open neighborhood on which `M` is a retract
(direct summand) of a finite free sheaf.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_retract` and
  `AlgebraicGeometry.Scheme.Modules.isStableUnderRetracts_isFiniteLocallyFree`: finite local
  freeness is closed under retracts;
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_exists_retract_free`: pointwise
  local characterization by retracts of finite free sheaves.

## References

* [The Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.2.

Takes up the definition part of the closed [#43025](https://github.com/TauCetiProject/TauCeti/pull/43025).
Credit to its author chrisflav for the earlier work.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- On an affine scheme `Spec R`, a retract of a finite locally free sheaf is finite locally
free. -/
private theorem isFiniteLocallyFree_of_retract_spec {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (r : Retract M N) (hN : isFiniteLocallyFree (Spec R) N) :
    isFiniteLocallyFree (Spec R) M := by
  have hMq : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_retract r
      (N.isQuasicoherent_of_isFiniteLocallyFree hN)
  have hΓ := (TauCeti.finiteProjectiveModules R).prop_of_retract (r.map moduleSpecΓFunctor)
    (TauCeti.finiteProjectiveModules_iff.mpr
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨N, hN⟩))
  have htilde : isFiniteLocallyFree (Spec R) (tilde (moduleSpecΓFunctor.obj M)) :=
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff _).mpr
      (TauCeti.finiteProjectiveModules_iff.mp hΓ)
  have : IsIso (fromTildeΓ M) := isIso_fromTildeΓ_of_isQuasicoherent M
  exact (isFiniteLocallyFree (Spec R)).prop_of_iso (asIso (fromTildeΓ M)) htilde

/-- A retract (direct summand) of a finite locally free `𝒪_X`-module is finite locally free. -/
theorem isFiniteLocallyFree_of_retract {X : Scheme.{u}} {M N : X.Modules} (r : Retract M N)
    (hN : isFiniteLocallyFree X N) : isFiniteLocallyFree X M := by
  refine (isFiniteLocallyFree_iff_forall_pullback X.affineCover M).mpr fun i ↦ ?_
  exact isFiniteLocallyFree_of_retract_spec (r.map (pullback (X.affineCover.f i)))
    (isFiniteLocallyFree_pullback (X.affineCover.f i) hN)

/-- Finite local freeness of `𝒪_X`-modules is stable under retracts. -/
instance isStableUnderRetracts_isFiniteLocallyFree (X : Scheme.{u}) :
    (isFiniteLocallyFree X).IsStableUnderRetracts where
  of_retract r hN := isFiniteLocallyFree_of_retract r hN

/-- **Thomason–Trobaugh local summand characterization** (TT 2.2.2): an `𝒪_X`-module is finite
locally free if and only if every point of `X` has an open neighborhood over which it is a retract
(direct summand) of a finite free sheaf. -/
theorem isFiniteLocallyFree_iff_forall_exists_retract_free {X : Scheme.{u}} (M : X.Modules) :
    isFiniteLocallyFree X M ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        ∃ I : Type u, Finite I ∧ Nonempty (Retract (M.restrict U.ι) (SheafOfModules.free I)) := by
  constructor
  · intro hM x
    obtain ⟨U, hxU, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free M).mp hM x
    exact ⟨U, hxU, I, hI, ⟨Retract.ofIso e⟩⟩
  · intro h
    refine isFiniteLocallyFree_of_forall_exists_open M fun x ↦ ?_
    obtain ⟨U, hxU, I, hI, ⟨r⟩⟩ := h x
    exact ⟨U, hxU, isFiniteLocallyFree_of_retract r (isFiniteLocallyFree_free U.toScheme I)⟩

end

end AlgebraicGeometry.Scheme.Modules
