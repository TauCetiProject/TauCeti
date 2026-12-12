/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Exactness and faithfully flat descent properties of scalar extension

When the target ring is flat over the source ring, scalar extension on linearized Frobenius
modules is an exact functor between abelian categories. When the ring map is faithfully flat,
scalar extension is faithful, reflects isomorphisms, and preserves and reflects short exact
sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- Scalar extension of linearized Frobenius modules is additive. -/
instance extendScalars_additive : (extendScalars f h).Additive where
  map_add {_ _} φ ψ := hom_ext <| by
    simp only [extendScalars_map_hom_f, add_hom_f]
    exact Functor.map_add (ModuleCat.extendScalars f)

/-- Scalar extension of linearized Frobenius modules preserves finite colimits. -/
noncomputable instance extendScalars_preservesFiniteColimits :
    PreservesFiniteColimits (extendScalars f h) := by
  have : PreservesFiniteColimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteColimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension along a flat ring map preserves finite limits on linearized Frobenius
modules when both base categories are abelian. -/
noncomputable instance extendScalars_preservesFiniteLimits
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] :
    PreservesFiniteLimits (extendScalars f h) := by
  have : PreservesFiniteLimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteLimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension along a faithfully flat ring map reflects isomorphisms on linearized
Frobenius modules. -/
theorem extendScalars_reflectsIsomorphisms_of_faithfullyFlat (hf : f.FaithfullyFlat) :
    (extendScalars f h).ReflectsIsomorphisms where
  reflects {M N} φ hφ := by
    have h1 : IsIso ((extendScalars f h ⋙ forget τ).map φ) :=
      Functor.map_isIso (forget τ) ((extendScalars f h).map φ)
    have h2 : IsIso ((forget σ ⋙ ModuleCat.extendScalars.{u, u, u} f).map φ) :=
      (NatIso.isIso_map_iff (extendScalarsCompForgetIso f h) φ).mp h1
    have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
    have h3 : IsIso ((forget σ).map φ) :=
      @isIso_of_reflects_iso _ _ _ _ _ _ ((forget σ).map φ)
        (ModuleCat.extendScalars.{u, u, u} f) h2 _
    exact isIso_of_reflects_iso φ (forget σ)

/-- Scalar extension along a faithfully flat ring map is faithful on linearized Frobenius
modules. -/
theorem extendScalars_faithful_of_faithfullyFlat (hf : f.FaithfullyFlat) :
    (extendScalars f h).Faithful where
  map_injective {M N} φ ψ hφψ := by
    algebraize [f]
    let d : M.carrier ⟶ N.carrier := φ.hom.f - ψ.hom.f
    have hzero : (ModuleCat.extendScalars f).map d = 0 := by
      rw [Functor.map_sub, ← extendScalars_map_hom_f f h φ, ← extendScalars_map_hom_f f h ψ]
      exact sub_eq_zero.mpr (congrArg (fun u ↦ u.hom.f) hφψ)
    have hl : LinearMap.lTensor S d.hom = 0 :=
      LinearMap.ext fun y ↦ congrArg (fun (u : (ModuleCat.extendScalars f).obj M.carrier ⟶
        (ModuleCat.extendScalars f).obj N.carrier) ↦ u.hom y) hzero
    have hex : Function.Exact (LinearMap.lTensor S (LinearMap.id : M.carrier →ₗ[R] M.carrier))
        (LinearMap.lTensor S d.hom) := by
      rw [LinearMap.lTensor_id (N := M.carrier) S, hl]
      intro y
      simp
    have hex' := (Module.FaithfullyFlat.lTensor_exact_iff_exact R S
      (LinearMap.id : M.carrier →ₗ[R] M.carrier) d.hom).mp hex
    apply hom_ext
    apply sub_eq_zero.mp
    apply ModuleCat.hom_ext
    ext m
    exact (hex' m).mpr ⟨m, rfl⟩

/-- Scalar extension along a faithfully flat ring map preserves and reflects short exact
sequences of linearized Frobenius modules. -/
theorem shortExact_map_extendScalars_iff
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    (hf : f.FaithfullyFlat) (S : ShortComplex (FrobeniusModuleCat σ)) :
    (S.map (extendScalars f h)).ShortExact ↔ S.ShortExact := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have : (extendScalars f h).Faithful := extendScalars_faithful_of_faithfullyFlat f h hf
  exact CategoryTheory.ShortExact.shortExact_map_iff (extendScalars f h)

end TauCeti.FrobeniusModuleCat
