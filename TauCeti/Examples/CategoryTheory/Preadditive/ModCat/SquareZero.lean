/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts

/-!
# Tests: multiplication by a square-zero element has no kernel in `proj R`

Let `R` be a commutative local ring with a nonzero element `ε` such that `ε * ε = 0`, for instance
`k[ε]/(ε²)` or `ℤ/p²ℤ`. In the category `proj R` of finitely generated projective `R`-modules,
multiplication by `ε` on `R` has no kernel: its kernel `εR` in `mod R` is not projective. So by
`TauCeti.hasKernels_iff_forall_hasProjectiveDimensionLE_two`, when `proj R` has weak kernels, some
finitely presented functor on `proj R` has projective dimension greater than two.
-/

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-- **Multiplication by `ε` has no kernel in `proj R`** for a commutative local ring `R` and a
nonzero `ε` with `ε * ε = 0`, such as `k[ε]/(ε²)`. A kernel `ι : K ⟶ R` would be injective, since
`R` maps onto each element of `K`, so `K` would be killed by `ε`. But `K` is free, as a finitely
generated projective module over a local ring, so `K = 0`, while multiplication by `ε` factors
through `ι`. -/
example {R : Type u} [CommRing R] [IsLocalRing R] {ε : R} (hε : ε * ε = 0) (hε₀ : ε ≠ 0) :
    let B : (finiteProjectiveModules R).FullSubcategory :=
      ⟨ModuleCat.of R R, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    ¬ HasKernel (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R ε)) : B ⟶ B) := by
  intro B hker
  set f : B ⟶ B := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R ε))
  let K := kernel f
  let ι := kernel.ι f
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp K.property
  -- `ι` is injective: test it against the maps `R ⟶ K`.
  have hinj : Function.Injective ι.hom.hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    let g : B ⟶ K := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R K.obj x))
    have hg : g ≫ ι = 0 := by
      ext
      simp [g, hx]
    have h1 := congrArg (fun h : B ⟶ K ↦ h.hom.hom 1) ((cancel_mono ι).1 (hg.trans zero_comp.symm))
    have h2 : (1 : R) • x = (0 : B ⟶ K).hom.hom 1 := h1
    simpa using h2
  -- `K` is killed by `ε`.
  have hkill (x : K.obj) : ε • x = 0 := hinj (by
    rw [map_smul, map_zero]
    exact (Eq.trans rfl (congrArg (fun h : K ⟶ B ↦ h.hom.hom x) (kernel.condition f))).trans
      (by simp))
  -- A free module killed by the nonzero `ε` is zero.
  have : Module.Free R K.obj := Module.free_of_flat_of_isLocalRing
  have hK : Subsingleton K.obj := by
    by_contra hns
    have := not_subsingleton_iff_nontrivial.1 hns
    exact hε₀ (eq_of_smul_eq_smul fun x : K.obj ↦ by rw [hkill, zero_smul])
  have hf := congrArg (fun h : B ⟶ B ↦ h.hom.hom 1) (kernel.lift_ι f f (by
    ext
    simp only [f, ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp,
      LinearMap.comp_apply, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
    simp only [LinearMap.lsmul_apply, smul_eq_mul, mul_one]
    exact (smul_eq_mul ε ε).trans hε))
  rw [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    Subsingleton.elim ((kernel.lift f f _).hom.hom 1) 0, map_zero] at hf
  have h3 : ε * 1 = 0 := hf.symm
  exact hε₀ (by simpa using h3)

end TauCeti
