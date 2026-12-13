/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FreeFinite

/-!
# Weak kernels of finitely generated projective modules over a Noetherian ring

Over a left Noetherian ring `R`, the kernel of a map `f : P ⟶ Q` of finitely generated modules is
finitely generated, so some finite free module `Rⁿ` maps onto it. The composite `w : Rⁿ ⟶ P` is a
weak kernel of `f` in any full subcategory of finitely generated projective modules containing
`Rⁿ`: a map `t : T ⟶ P` with `t ≫ f = 0` lands in the kernel, and lifts along `Rⁿ ↠ ker f`
since `T` is projective. Unlike the kernel, the weak kernel stays inside the subcategory.

## Main results

* `TauCeti.hasWeakKernels_of_forall_projective`: the criterion for a full subcategory of
  `ModuleCat R`.
* The instances `HasWeakKernels (finiteProjectiveModules R).FullSubcategory` and
  `HasWeakKernels (isFreeFiniteModule R).FullSubcategory` over a left Noetherian ring.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe u

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- **Weak kernels of finitely generated projective modules.** Over a left Noetherian ring `R`, a
full subcategory of finitely generated projective modules that contains every `Rⁿ` has weak
kernels: a finite free module mapping onto the kernel of `f` is a weak kernel. -/
theorem hasWeakKernels_of_forall_projective (P : ObjectProperty (ModuleCat.{u} R))
    (hP : ∀ X, P X → Module.Finite R X ∧ Module.Projective R X)
    (hfree : ∀ n : ℕ, P (ModuleCat.of R (Fin n → R))) : HasWeakKernels P.FullSubcategory where
  hasWeakLimit {X Y} f := by
    have := (hP _ X.property).1
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (LinearMap.ker f.hom.hom)
    let w : (⟨ModuleCat.of R (Fin n → R), hfree n⟩ : P.FullSubcategory) ⟶ X :=
      ObjectProperty.homMk (ModuleCat.ofHom ((LinearMap.ker f.hom.hom).subtype ∘ₗ π))
    have hw : w ≫ f = 0 := (ObjectProperty.ι P).map_injective
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [w]))
    refine HasWeakLimit.mk ⟨KernelFork.ofι w hw, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    -- `s.ι` lands in the kernel of `f`, and lifts along `π` since `s.pt` is projective.
    have := (hP _ s.pt.property).2
    let t : s.pt.obj →ₗ[R] LinearMap.ker f.hom.hom :=
      s.ι.hom.hom.codRestrict _ fun x ↦ congr(($(KernelFork.condition s)).hom.hom x)
    have hl := (Module.projective_lifting_property π t hπ).choose_spec
    refine ⟨ObjectProperty.homMk (ModuleCat.ofHom
      (Module.projective_lifting_property π t hπ).choose), (ObjectProperty.ι P).map_injective
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
    simpa [w, t] using congr(($hl x).val)

/-- Over a left Noetherian ring, finitely generated projective modules have weak kernels. -/
instance hasWeakKernels_finiteProjectiveModules :
    HasWeakKernels (finiteProjectiveModules R).FullSubcategory :=
  hasWeakKernels_of_forall_projective _ (fun _ h ↦ finiteProjectiveModules_iff.1 h)
    fun _ ↦ finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩

/-- Over a left Noetherian ring, finitely generated free modules have weak kernels. -/
instance hasWeakKernels_isFreeFiniteModule :
    HasWeakKernels (isFreeFiniteModule.{u} R).FullSubcategory :=
  hasWeakKernels_of_forall_projective _
    (fun _ h ↦ ⟨(isFreeFiniteModule_iff.1 h).2,
      have := (isFreeFiniteModule_iff.1 h).1; Module.Projective.of_free⟩)
    fun _ ↦ isFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩

end TauCeti
