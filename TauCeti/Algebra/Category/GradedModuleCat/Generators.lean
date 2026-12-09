/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free

/-!
# Comparing graded morphisms using shifted regular modules

Every homogeneous element of degree `n` corresponds to a morphism from the shifted regular
module `A{n}`. Hence precomposition with all these morphisms determines an entire graded map.
This reuses the native rank-one universal property and extensionality on homogeneous elements.
-/

public section

open CategoryTheory

universe uk uA

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
variable {M N : GradedModuleCat.{uA} 𝒜}

/-- Graded morphisms agree if their composites with every shifted regular probe agree. -/
theorem hom_ext_regularShift {f g : M ⟶ N}
    (h : ∀ (n : ℤ) (u : (regular (𝒜 := 𝒜)).shiftObj n ⟶ M),
      u ≫ f = u ≫ g) : f = g := by
  apply hom_ext
  apply M.grading.linearMap_ext
  intro n x hx
  let u := (regularShiftHomEquiv M n).symm ⟨x, hx⟩
  have hu : f.hom (u.hom 1) = g.hom (u.hom 1) := by
    simpa only [hom_comp, LinearMap.comp_apply] using
      congrArg (fun a : (regular (𝒜 := 𝒜)).shiftObj n ⟶ N => a.hom 1) (h n u)
  have hx' : u.hom 1 = x := by
    dsimp only [u]
    rw [hom_regularShiftHomEquiv_symm_apply]
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
  simpa only [hx'] using hu

end TauCeti.GradedModuleCat
