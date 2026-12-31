/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Tensor products with free modules

A morphism out of the tensor product `M₁ ⊗ (ModuleCat.free S).obj X` of a module with a free
module is determined by its values on the pure tensors `m ⊗ₜ ModuleCat.freeMk x` of an element of
`M₁` with a basis element: `TauCeti.ModuleCat.tensor_free_hom_ext` combines Mathlib's
extensionality lemmas `ModuleCat.MonoidalCategory.tensor_ext` for tensor products and
`ModuleCat.free_hom_ext` for free modules.

The modules `(ModuleCat.free R).obj X` are free (`ModuleCat.free_free_obj`), hence flat:
`ModuleCat.preservesFiniteLimits_tensorLeft_forget_comp_free_obj` states this for values of
`forget ⋙ ModuleCat.free R`, so that instance search finds it for the free-forgetful cover of a
module.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.ModuleCat

variable {S : Type u} [CommRing S] {M₁ M₂ : ModuleCat.{u} S} {X : Type u}

/-- Two morphisms out of the tensor product of a module with a free module agree once they agree
on pure tensors with basis elements. -/
theorem tensor_free_hom_ext {f g : M₁ ⊗ (ModuleCat.free S).obj X ⟶ M₂}
    (h : ∀ (m : M₁) (x : X), f (m ⊗ₜ ModuleCat.freeMk x) = g (m ⊗ₜ ModuleCat.freeMk x)) :
    f = g := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun m s ↦ ?_
  have := ModuleCat.free_hom_ext
    (f := ModuleCat.ofHom (f.hom ∘ₗ TensorProduct.mk S M₁ ((ModuleCat.free S).obj X) m))
    (g := ModuleCat.ofHom (g.hom ∘ₗ TensorProduct.mk S M₁ ((ModuleCat.free S).obj X) m))
    (fun x ↦ h m x)
  exact ConcreteCategory.congr_hom this s

end TauCeti.ModuleCat

namespace ModuleCat

/-- The free module `(ModuleCat.free R).obj X` on a type `X` is a free module, hence flat. The ring
`R` need not be commutative. -/
instance free_free_obj {R : Type u} [Ring R] (X : Type u) :
    Module.Free R ((ModuleCat.free R).obj X) :=
  -- The carrier of `(ModuleCat.free R).obj X` is `X →₀ R` by definition.
  inferInstanceAs (Module.Free R (X →₀ R))

variable {R : Type u} [CommRing R]

/-- Tensoring with the free module on the elements of a module preserves finite limits.
This instance exposes the free object through composition of the forgetful and free functors. -/
instance preservesFiniteLimits_tensorLeft_forget_comp_free_obj (X : ModuleCat.{u} R) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft
      ((CategoryTheory.forget (ModuleCat.{u} R) ⋙ ModuleCat.free R).obj X)) := by
  dsimp only [Functor.comp_obj]
  exact (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp inferInstance

end ModuleCat
