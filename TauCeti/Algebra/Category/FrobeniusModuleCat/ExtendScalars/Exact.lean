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

Scalar extension on linearized Frobenius modules preserves finite colimits. It also preserves
finite limits when the module scalar-extension functors along both Frobenius endomorphisms and
the ring map do. For example, this holds when the endomorphisms are automorphisms and the ring
map is flat. Faithful flatness gives faithfulness and reflection of isomorphisms, and with the
finite-limit assumptions on the Frobenius endomorphisms it gives preservation and reflection of
short exact sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- Scalar extension of linearized Frobenius modules is additive. -/
instance additive_extendScalars : (extendScalars f h).Additive where
  map_add {_ _} φ ψ := hom_ext <| by
    simp only [extendScalars_map_hom_f, add_hom_f]
    exact Functor.map_add (ModuleCat.extendScalars f)

/-- Scalar extension of linearized Frobenius modules preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_extendScalars :
    PreservesFiniteColimits (extendScalars f h) := by
  have : PreservesFiniteColimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteColimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension on linearized Frobenius modules preserves finite limits when the module
scalar-extension functors along `σ`, `τ`, and `f` preserve finite limits. -/
noncomputable instance preservesFiniteLimits_extendScalars
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] :
    PreservesFiniteLimits (extendScalars f h) := by
  have : PreservesFiniteLimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteLimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension along a faithfully flat ring map reflects isomorphisms on linearized
Frobenius modules. -/
theorem reflectsIsomorphisms_extendScalars_of_faithfullyFlat (hf : f.FaithfullyFlat) :
    (extendScalars f h).ReflectsIsomorphisms where
  reflects {M N} φ hφ := by
    have h1 : IsIso ((extendScalars f h ⋙ forget τ).map φ) :=
      Functor.map_isIso (forget τ) ((extendScalars f h).map φ)
    have : IsIso ((ModuleCat.extendScalars.{u, u, u} f).map ((forget σ).map φ)) :=
      (NatIso.isIso_map_iff (extendScalarsCompForgetIso f h) φ).mp h1
    have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
    have h3 : IsIso ((forget σ).map φ) :=
      isIso_of_reflects_iso ((forget σ).map φ) (F := ModuleCat.extendScalars.{u, u, u} f)
    exact isIso_of_reflects_iso φ (forget σ)

/-- Scalar extension along a faithfully flat ring map is faithful on linearized Frobenius
modules. -/
theorem faithful_extendScalars_of_faithfullyFlat (hf : f.FaithfullyFlat) :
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
    have hd := (Module.FaithfullyFlat.zero_iff_lTensor_zero R S d.hom).mpr hl
    exact hom_ext (sub_eq_zero.mp (ModuleCat.hom_ext hd))

/-- Scalar extension along a faithfully flat ring map preserves and reflects short exact
sequences of linearized Frobenius modules when module scalar extension along `σ` and `τ`
preserves finite limits. -/
theorem shortExact_map_extendScalars_iff
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    (hf : f.FaithfullyFlat) (S : ShortComplex (FrobeniusModuleCat σ)) :
    (S.map (extendScalars f h)).ShortExact ↔ S.ShortExact := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have : (extendScalars f h).Faithful := faithful_extendScalars_of_faithfullyFlat f h hf
  exact CategoryTheory.ShortExact.shortExact_map_iff (extendScalars f h)

end TauCeti.FrobeniusModuleCat
