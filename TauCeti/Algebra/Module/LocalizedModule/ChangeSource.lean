/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Changing the source of a module localization

Given a localization `f : N → P`, the composite with `i : M → N` is a localization
at the same denominators exactly when the localized map of `i` is bijective.
Over a ring this amounts to torsion of the kernel and cokernel of `i` for these
denominators.

Under this condition, maps out of `M` into any module on which the denominators
act invertibly extend uniquely along `i`. This also holds for semilinear maps
when the images of the denominators act invertibly. In particular a generic fibre computed
from a lattice can also be computed from any modification with torsion quotient.
-/

public section

namespace IsLocalizedModule

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  (S : Submonoid R) (i : M →ₗ[R] N) (f : N →ₗ[R] P)

/-- A composite with a localization map is a localization at the same denominators
if and only if the first map becomes bijective after localization. -/
theorem comp_iff_bijective_localizedMap [IsLocalizedModule S f] :
    IsLocalizedModule S (f ∘ₗ i) ↔ Function.Bijective (LocalizedModule.map S i) := by
  let j := LocalizedModule.mkLinearMap S M
  rw [← map_bijective_iff_localizedModuleMap_bijective j f, ← map_comp S j f i]
  constructor
  · intro h
    rw [← linearEquiv_of_isLocalizedModule_comp S j (map S j f i)]
    exact LinearEquiv.bijective _
  · intro h
    exact (comp_iff_of_bijective_left S _ h).mpr inferInstance

/-- Precomposition by a map that becomes bijective after localization is a bijection
on maps into any module on which the denominators act invertibly. -/
theorem bijective_precomp_of_bijective_localizedMap
    (hi : Function.Bijective (LocalizedModule.map S i))
    (hP : ∀ s : S, IsUnit (algebraMap R (Module.End R P) s)) :
    Function.Bijective (fun g : N →ₗ[R] P ↦ g ∘ₗ i) := by
  let j := LocalizedModule.mkLinearMap S N
  have := (comp_iff_bijective_localizedMap S i j).mpr hi
  constructor
  · intro g g' h
    have he : lift S j g hP = lift S j g' hP := by
      apply IsLocalizedModule.ext S (j ∘ₗ i) hP
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, lift_comp, lift_comp]
      exact h
    rw [← lift_comp S j g hP, ← lift_comp S j g' hP, he]
  · intro g
    exact ⟨lift S (j ∘ₗ i) g hP ∘ₗ j, lift_comp S (j ∘ₗ i) g hP⟩

/-- Semilinear maps extend uniquely across a map that becomes bijective after
localization, provided the images of the denominators act invertibly on the target. -/
theorem bijective_semilinearPrecomp_of_bijective_localizedMap
    {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] (σ : R →+* A)
    (hi : Function.Bijective (LocalizedModule.map S i))
    (hW : ∀ s : S.map σ, IsUnit (algebraMap A (Module.End A W) s)) :
    Function.Bijective (fun g : N →ₛₗ[σ] W ↦ g.comp i) := by
  let := Module.compHom W σ
  have hw (s : S) : IsUnit (algebraMap R (Module.End R W) s) := by
    have h := hW ⟨σ s, Submonoid.mem_map_of_mem σ s.property⟩
    rw [Module.End.isUnit_iff] at h ⊢
    exact h
  have hb := bijective_precomp_of_bijective_localizedMap S i hi hw
  constructor
  · intro g g' h
    let l : N →ₗ[R] W := ⟨g.toAddHom, g.map_smulₛₗ⟩
    let l' : N →ₗ[R] W := ⟨g'.toAddHom, g'.map_smulₛₗ⟩
    have he : l = l' := hb.injective (LinearMap.ext fun x ↦ DFunLike.congr_fun h x)
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun he x
  · intro g
    obtain ⟨l, hl⟩ := hb.surjective ⟨g.toAddHom, g.map_smulₛₗ⟩
    exact ⟨⟨l.toAddHom, l.map_smul⟩, LinearMap.ext fun x ↦ DFunLike.congr_fun hl x⟩

/-- A map that becomes bijective after localization can be removed from the
source of a localization without changing the target. -/
theorem comp_iff_of_bijective_localizedMap (hi : Function.Bijective (LocalizedModule.map S i)) :
    IsLocalizedModule S (f ∘ₗ i) ↔ IsLocalizedModule S f := by
  constructor
  · intro h
    let j := LocalizedModule.mkLinearMap S N
    have := (comp_iff_bijective_localizedMap S i j).mpr hi
    let e := linearEquiv S (j ∘ₗ i) (f ∘ₗ i)
    have he : e.toLinearMap ∘ₗ j = f := by
      apply (bijective_precomp_of_bijective_localizedMap S i hi (map_units (f ∘ₗ i))).injective
      exact LinearMap.ext fun x ↦ linearEquiv_apply S (j ∘ₗ i) (f ∘ₗ i) x
    rw [← he]
    exact (comp_iff_of_bijective_left S _ e.bijective).mpr inferInstance
  · intro h
    exact (comp_iff_bijective_localizedMap S i f).mpr hi

/-- If the first step already localizes at a smaller set of denominators, the
second step is a localization at `S` precisely when the composite is. -/
theorem comp_iff_of_le (T : Submonoid R) [IsLocalizedModule T i] (h : T ≤ S) :
    IsLocalizedModule S (f ∘ₗ i) ↔ IsLocalizedModule S f := by
  apply comp_iff_of_bijective_localizedMap
  let j := LocalizedModule.mkLinearMap S M
  let k := LocalizedModule.mkLinearMap S N
  rw [← map_bijective_iff_localizedModuleMap_bijective j k]
  have := isLocalizedModule_map S j k i (T := T)
  exact (bijective_iff_forall_isUnit T _).mpr fun t ↦ map_units j ⟨t, h t.property⟩

end IsLocalizedModule

/-- A linear map becomes bijective after localization exactly when every element of
its kernel and cokernel is killed by some denominator. -/
theorem LinearMap.bijective_localizedMap_iff_isTorsion' {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submonoid R) (i : M →ₗ[R] N) :
    Function.Bijective (LocalizedModule.map S i) ↔
      Module.IsTorsion' (LinearMap.ker i) S ∧ Module.IsTorsion' (N ⧸ LinearMap.range i) S := by
  rw [Function.Bijective, LinearMap.localizedMap_injective_iff_subsingleton_localized_ker,
    LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker]
  simp [LocalizedModule.subsingleton_iff, Module.IsTorsion']
