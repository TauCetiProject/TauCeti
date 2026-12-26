/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ProjectiveDimension
import TauCeti.LinearAlgebra.Exact
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Finite free resolutions over local rings

A finite module of projective dimension at most `n` over a Noetherian local ring has a finite
free resolution of length at most `n`. Convert a bounded finite projective resolution term by
term using freeness of finite projective modules over local rings.

Without the Noetherian hypothesis, a module over a local ring has a finite free resolution of
length at most `n` exactly when it has a resolution of length at most `n` by finitely generated
projective modules (`TauCeti.Module.isFPD_iff_hasFiniteFreeResolutionLE`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti.Module

/-- A finite projective resolution over a local ring supplies a finite free resolution
with the same length bound. -/
theorem HasFiniteFreeResolutionLE.of_finiteProjectiveResolution
    {R : Type u} [CommRing R] [IsLocalRing R] {M : ModuleCat.{u} R}
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (finiteProjectiveModules R) M) : HasFiniteFreeResolutionLE R r.length M := by
  induction r with
  | @base M hM =>
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hM
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    simpa only [ExactStructure.FiniteResolution.length_base] using
      (hasFiniteFreeResolutionLE_zero (R := R) (M := M))
  | @step K P M hP i p hzero hS r ih =>
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
    have : Module.Free R P := Module.free_of_flat_of_isLocalRing
    have hS' := (ExactStructure.abelian_conflation (ShortComplex.mk i p hzero)).mp hS
    have hi := (ModuleCat.mono_iff_injective i).mp hS'.mono_f
    have hp := (ModuleCat.epi_iff_surjective p).mp hS'.epi_g
    have hexact : Function.Exact i.hom p.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS'.exact
    simpa only [ExactStructure.FiniteResolution.length_step] using
      succ_of_surjective hp (ih.of_equiv (hexact.linearEquivOfInjective hi))

/-- A finite module of projective dimension at most `n` over a Noetherian local ring has a
finite free resolution of length at most `n`. -/
theorem HasFiniteFreeResolutionLE.of_hasProjectiveDimensionLE
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    HasFiniteFreeResolutionLE R n M := by
  obtain ⟨r, hr⟩ := TauCeti.exists_finiteProjectiveResolution_of_hasProjectiveDimensionLE hM
  exact (of_finiteProjectiveResolution r).mono hr

/-- **Over a local ring, finite projective resolutions can be taken free**: a module has a
resolution of length at most `n` by finitely generated projective modules exactly when it has one
by finite free modules. -/
theorem isFPD_iff_hasFiniteFreeResolutionLE {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
    {M : Type u} [AddCommGroup M] [Module R M] :
    IsFPD R M n ↔ HasFiniteFreeResolutionLE R n M := by
  refine ⟨fun h ↦ ?_, HasFiniteFreeResolutionLE.isFPD⟩
  induction n generalizing M with
  | zero =>
    obtain ⟨_, _⟩ := IsFPD.zero_iff.mp h
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact hasFiniteFreeResolutionLE_zero
  | succ n ih =>
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    exact hasFiniteFreeResolutionLE_succ_iff.mpr ⟨k, f, hf, ih ((IsFPD.succ_iff_ker hf).mp h)⟩

end TauCeti.Module
