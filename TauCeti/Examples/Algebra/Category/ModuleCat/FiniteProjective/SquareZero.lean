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
    ¬ HasKernel (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R ε)) :
      FiniteProjectiveModules.of R R ⟶ FiniteProjectiveModules.of R R) := by
  intro hker
  set f : FiniteProjectiveModules.of R R ⟶ FiniteProjectiveModules.of R R :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R ε))
  have hinj := FiniteProjectiveModules.injective_hom_of_mono (kernel.ι f)
  -- `K` is killed by `ε`.
  have hkill (x : (kernel f).obj) : ε • x = 0 := hinj (by
    simpa [f, -kernel.condition] using congr(($(kernel.condition f)).hom.hom x))
  -- A free module killed by the nonzero `ε` is zero.
  have : Module.Free R (kernel f).obj := Module.free_of_flat_of_isLocalRing
  have hK : Subsingleton (kernel f).obj := by
    by_contra hns
    have := not_subsingleton_iff_nontrivial.1 hns
    exact hε₀ (eq_of_smul_eq_smul fun x : (kernel f).obj ↦ by rw [hkill, zero_smul])
  -- But `ε` factors through the kernel, as `ε * ε = 0`.
  have hf := congr(($(kernel.lift_ι f f (by ext; simpa [f] using hε))).hom.hom 1)
  exact hε₀ (by simpa [f, -kernel.lift_ι, Subsingleton.elim ((kernel.lift f f _).hom.hom 1) 0]
    using hf.symm)

end TauCeti
