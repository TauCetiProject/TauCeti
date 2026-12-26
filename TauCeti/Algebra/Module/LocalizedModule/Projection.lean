/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Localization by projection to a component

Suppose a family of linear maps jointly detects equality. A surjective component
realizes localization if denominators act bijectively there and a common denominator
annihilates every other component. For a finite family the annihilators may be
chosen independently. If every component is annihilated the localization vanishes.
-/

public section

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  (f : ∀ i, M →ₗ[R] N i) (hf : Function.Injective (LinearMap.pi f)) (S : Submonoid R)

namespace IsLocalizedModule

include hf in
private theorem smul_eq_smul_of_component_eq {s : R} {x y : M}
    (h : ∀ i, f i x ≠ f i y → ∀ z : N i, s • z = 0) : s • x = s • y := by
  apply hf
  funext i
  rw [LinearMap.pi_apply, LinearMap.pi_apply, map_smul, map_smul]
  by_cases he : f i x = f i y
  · rw [he]
  rw [h i he, h i he]

include hf in
/-- A surjective component is a localization if denominators act bijectively on it
and one denominator annihilates all remaining components. -/
theorem of_injective_pi_of_smul_eq_zero (j : ι) (hs : Function.Surjective (f j))
    (hu : ∀ s ∈ S, Function.Bijective fun y : N j ↦ s • y)
    {s : R} (hs' : s ∈ S) (hz : ∀ i, i ≠ j → ∀ z : N i, s • z = 0) :
    IsLocalizedModule S (f j) where
  map_units t := by
    apply (Module.End.isUnit_iff _).mpr
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      Module.algebraMap_end_apply] using hu t t.property
  surj y := by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨⟨x, 1⟩, one_smul _ _⟩
  exists_of_eq := by
    intro x y he
    exact ⟨⟨s, hs'⟩, smul_eq_smul_of_component_eq f hf fun i hi ↦
      hz i (fun h ↦ hi (h.symm ▸ he))⟩

include hf in
/-- In a finite family each other component may have its own annihilating denominator. -/
theorem of_injective_pi_of_exists_smul_eq_zero [Finite ι] (j : ι)
    (hs : Function.Surjective (f j))
    (hu : ∀ s ∈ S, Function.Bijective fun y : N j ↦ s • y)
    (hz : ∀ i, i ≠ j → ∃ s ∈ S, ∀ z : N i, s • z = 0) : IsLocalizedModule S (f j) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨s, h, he⟩ :=
    S.exists_forall_smul_eq_zero_of_forall_exists_smul_eq_zero
      (N := N) (Finset.univ.erase j)
      fun i hi ↦ hz i (Finset.mem_erase.mp hi).1
  exact of_injective_pi_of_smul_eq_zero f hf S j hs hu h fun i hi ↦
    he i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

end IsLocalizedModule

namespace LocalizedModule

include hf in
/-- A common denominator annihilating all components kills the localization. -/
theorem subsingleton_of_injective_pi_of_smul_eq_zero {s : R} (hs : s ∈ S)
    (hz : ∀ i, ∀ z : N i, s • z = 0) : Subsingleton (LocalizedModule S M) := by
  refine (IsLocalizedModule.subsingleton_iff S (LocalizedModule.mkLinearMap S M)).mpr
    fun x ↦ ⟨s, hs, ?_⟩
  exact (IsLocalizedModule.smul_eq_smul_of_component_eq f hf (x := x) (y := 0) (s := s)
    (fun i _ ↦ hz i)).trans (smul_zero _)

include hf in
/-- Localization vanishes if every component of a finite family is annihilated by
some denominator. -/
theorem subsingleton_of_injective_pi_of_exists_smul_eq_zero [Finite ι]
    (hz : ∀ i, ∃ s ∈ S, ∀ z : N i, s • z = 0) : Subsingleton (LocalizedModule S M) := by
  let := Fintype.ofFinite ι
  obtain ⟨s, h, he⟩ :=
    S.exists_forall_smul_eq_zero_of_forall_exists_smul_eq_zero
      (N := N) Finset.univ fun i _ ↦ hz i
  exact subsingleton_of_injective_pi_of_smul_eq_zero f hf S h fun i ↦ he i (Finset.mem_univ _)

end LocalizedModule
