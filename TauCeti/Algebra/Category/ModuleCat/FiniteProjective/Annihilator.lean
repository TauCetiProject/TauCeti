/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

/-!
# Weak kernels among finitely generated projective modules

For a ring `R` and a morphism `f : P ⟶ Q` of finitely generated projective `R`-modules, a weak
kernel `w` of `f` in the category of finitely generated projective modules has image the kernel of
`f`: the image lies in the kernel, and each `p` with `f p = 0` gives a map `R ⟶ P`, `1 ↦ p`, that
factors through `w`. So the kernel of `f` is finitely generated. For multiplication by `a` on a
commutative ring, the kernel is the annihilator of `a`; over a ring with an element whose
annihilator is not finitely generated, these modules therefore have no weak kernels.

## Main results

* `TauCeti.FiniteProjectiveModules.ker_eq_range_of_hasWeakKernel`: the kernel of `f` is the image
  of a weak kernel.
* `TauCeti.FiniteProjectiveModules.fg_ker_of_hasWeakKernel`: so it is finitely generated.
* `TauCeti.FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel`: the annihilator case.
-/

public section

open CategoryTheory Limits

namespace TauCeti.FiniteProjectiveModules

universe u

section Ring

variable {R : Type u} [Ring R] {P Q : (finiteProjectiveModules R).FullSubcategory}

/-- **The kernel of a morphism of finitely generated projective modules is the image of a weak
kernel** in the category of finitely generated projective modules. -/
theorem ker_eq_range_of_hasWeakKernel (f : P ⟶ Q) [HasWeakKernel f] :
    LinearMap.ker f.hom.hom = LinearMap.range (weakKernel.ι f).hom.hom := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · -- `1 ↦ p` is killed by `f`, so it factors through the weak kernel.
    let t : of R R ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ p))
    have ht : t ≫ f = 0 := by
      ext
      simpa [t] using hp
    refine ⟨(weakKernel.lift f t ht).hom.hom 1, ?_⟩
    have h := congr(($(weakKernel.lift_ι f t ht)).hom.hom (1 : R))
    rw [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    simpa [t] using h
  · rintro _ ⟨x, rfl⟩
    have h := congr(($(weakKernel.condition f)).hom.hom x)
    rw [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    simpa using h

/-- **If a morphism of finitely generated projective modules has a weak kernel** in the category
of finitely generated projective modules, its kernel is finitely generated. -/
theorem fg_ker_of_hasWeakKernel (f : P ⟶ Q) [HasWeakKernel f] :
    (LinearMap.ker f.hom.hom).FG := by
  have : Module.Finite R (weakKernel f).obj :=
    (finiteProjectiveModules_iff.1 (weakKernel f).property).1
  rw [ker_eq_range_of_hasWeakKernel, LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

end Ring

section CommRing

variable {R : Type u} [CommRing R]

/-- Multiplication by `a` on `R`, as an endomorphism in the subcategory of finitely generated
projective modules. -/
noncomputable def mulLeftHom (a : R) : of R R ⟶ of R R :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulLeft R a))

@[simp]
theorem mulLeftHom_hom_hom (a : R) : (mulLeftHom a).hom.hom = LinearMap.mulLeft R a :=
  (rfl)

/-- **If multiplication by `a` has a weak kernel among finitely generated projective modules, the
annihilator of `a` is finitely generated.** -/
theorem fg_ker_mulLeft_of_hasWeakKernel (a : R) [HasWeakKernel (mulLeftHom a)] :
    (LinearMap.ker (LinearMap.mulLeft R a)).FG :=
  mulLeftHom_hom_hom a ▸ fg_ker_of_hasWeakKernel (mulLeftHom a)

end CommRing

end TauCeti.FiniteProjectiveModules
