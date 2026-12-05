/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

/-!
# Weak kernels of multiplication maps force finitely generated annihilators

For a commutative ring `R` and `a : R`, a weak kernel `w : P ⟶ R` of multiplication by `a` in the
category of finitely generated projective `R`-modules has image the annihilator of `a`: the image
lies in the annihilator, and each `r` with `a r = 0` gives a map `R ⟶ R`, `1 ↦ r`, that factors
through `w`. So the annihilator is finitely generated. Over a ring with an element whose
annihilator is not finitely generated, these modules therefore have no weak kernels.

## Main results

* `TauCeti.FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.FiniteProjectiveModules

universe u

variable {R : Type u} [CommRing R]

/-- Multiplication by `a` on `R`, as an endomorphism in the subcategory of finitely generated
projective modules. -/
noncomputable abbrev mulLeftHom (a : R) : of R R ⟶ of R R :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulLeft R a))

/-- **The annihilator of `a` is the image of a weak kernel of multiplication by `a`**, so it is
finitely generated when a weak kernel exists among finitely generated projective modules. -/
theorem fg_ker_mulLeft_of_hasWeakKernel (a : R) [HasWeakKernel (mulLeftHom a)] :
    (LinearMap.ker (LinearMap.mulLeft R a)).FG := by
  let w := weakKernel.ι (mulLeftHom a)
  have : Module.Finite R (weakKernel (mulLeftHom a)).obj :=
    (finiteProjectiveModules_iff.1 (weakKernel (mulLeftHom a)).property).1
  suffices h : LinearMap.ker (LinearMap.mulLeft R a) = LinearMap.range w.hom.hom by
    rw [h, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · -- `1 ↦ r` is killed by multiplication by `a`, so it factors through `w`.
    let t : of R R ⟶ of R R := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight R r))
    have ht : t ≫ mulLeftHom a = 0 := by
      ext
      simpa [t, mul_comm] using hr
    refine ⟨(weakKernel.lift _ t ht).hom.hom 1, ?_⟩
    simpa [t, w, -weakKernel.lift_ι] using congr(($(weakKernel.lift_ι _ t ht)).hom.hom (1 : R))
  · rintro _ ⟨x, rfl⟩
    simpa [w, -weakKernel.condition] using congr(($(weakKernel.condition (mulLeftHom a))).hom.hom x)

end TauCeti.FiniteProjectiveModules
