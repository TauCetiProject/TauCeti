/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LocalizedModule.Map

/-!
# Changing the source of a module localization

Given a localization `f : N → P`, the composite with `i : M → N` is a localization
at the same denominators exactly when the localized map of `i` is bijective.
Over a ring this amounts to torsion of the kernel and cokernel of `i` for these
denominators.

Under this condition, maps out of `M` into any module on which the denominators
act invertibly extend uniquely along `i`. This also holds for semilinear maps
when the images of the denominators act invertibly, even over a noncommutative target
semiring. In particular a generic fibre computed from a lattice can also be computed
from any modification with torsion quotient.

## Main results

* `IsLocalizedModule.comp_iff_bijective_localizedMap` characterizes a composite localization.
* `IsLocalizedModule.bijective_semilinearPrecomp_of_bijective_smul` gives unique extension
  of semilinear maps, assuming each denominator acts bijectively on the target.
* `IsLocalizedModule.comp_iff_of_bijective_localizedMap` cancels a map that becomes
  bijective upon localization. The case of nested submonoids is
  `IsLocalizedModule.comp_iff_of_le`.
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
  rw [← Function.Bijective.of_comp_iff _ (bijective_precomp S j hP)]
  exact bijective_precomp S (j ∘ₗ i) hP

/-- Semilinear maps extend uniquely across a map that becomes bijective after
localization, provided the images of the denominators act invertibly on the target. -/
theorem bijective_semilinearPrecomp_of_bijective_smul
    {A W : Type*} [Semiring A] [AddCommMonoid W] [Module A W] (σ : R →+* A)
    (hi : Function.Bijective (LocalizedModule.map S i))
    (hW : ∀ s : S, Function.Bijective fun w : W ↦ σ s • w) :
    Function.Bijective (fun g : N →ₛₗ[σ] W ↦ g.comp i) := by
  let := Module.compHom W σ
  have hw (s : S) : IsUnit (algebraMap R (Module.End R W) s) :=
    (Module.End.isUnit_iff _).mpr (hW s)
  have he (r : R) (w : W) : r • w = σ r • w := rfl
  let eM := LinearMap.semilinearEquivLinearOfCompHom (P := M) ℕ he
  let eN := LinearMap.semilinearEquivLinearOfCompHom (P := N) ℕ he
  rw [← Function.Bijective.of_comp_iff' eM.bijective]
  have hcomp (g : N →ₛₗ[σ] W) : eM (g.comp i) = (eN g) ∘ₗ i := by
    ext x
    simp [eM, eN]
  simp_rw [Function.comp_def, hcomp]
  exact (bijective_precomp_of_bijective_localizedMap S i hi hw).comp eN.bijective

/-- For a commutative target semiring, the unit condition on the image submonoid
can be supplied directly by `IsLocalizedModule.map_units`. -/
theorem bijective_semilinearPrecomp_of_bijective_localizedMap
    {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] (σ : R →+* A)
    (hi : Function.Bijective (LocalizedModule.map S i))
    (hW : ∀ s : S.map σ, IsUnit (algebraMap A (Module.End A W) s)) :
    Function.Bijective (fun g : N →ₛₗ[σ] W ↦ g.comp i) :=
  bijective_semilinearPrecomp_of_bijective_smul S i σ hi fun s ↦
    (Module.End.isUnit_iff _).mp (hW ⟨σ s, Submonoid.mem_map_of_mem σ s.property⟩)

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
