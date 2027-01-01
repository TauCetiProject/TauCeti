/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Adjunction
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Exact
public import TauCeti.Algebra.Homology.Ext.Opposite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Transposition of extensions into the restricted dual

The exact adjunction transposes extensions in every degree. For graded augmentation
modules, this permits transferring off-diagonal vanishing from right to left.

Adapted from the unpublished `RestrictedDualExt.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace AlgHom

open TauCeti CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

attribute [local instance] preservesFiniteLimits_rightOp preservesFiniteColimits_rightOp

universe u v w w'
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (hA : ∀ a, (e (d a).unop).unop = a) (hB : ∀ b, (d (e b).unop).unop = b)
    [Module.Injective k k]
    [HasExt.{w} (GradedModuleCat.{max u v} 𝒜)] [HasExt.{w'} (GradedModuleCat.{max u v} ℬ)]

/-- Transpose all extensions into restricted duals. Over a self-injective base ring the
weight spaces can be arbitrary modules. -/
def restrictedDualExtEquiv (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) :
    Ext.{w'} Y (restrictedDual e he X) n ≃+ Ext.{w} X (restrictedDual d hd Y) n := by
  letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  exact (Ext.opAddEquiv Y (restrictedDual e he X) n).trans
    ((restrictedDualAdjunction e he d hd hA hB).extEquiv (X := X) (Y := op Y))

/-- On extension classes, reverse arrows, apply the second dual functor, and precompose
with the unit of the adjunction. -/
theorem restrictedDualExtEquiv_apply (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) (x : Ext.{w'} Y (restrictedDual e he X) n) :
    letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
    restrictedDualExtEquiv e he d hd hA hB X Y n x =
      (Ext.mk₀ ((restrictedDualAdjunction e he d hd hA hB).unit.app X)).comp
        ((Ext.opAddEquiv Y (restrictedDual e he X) n x).mapExactFunctor
          (restrictedDualFunctor.{u, max u v} d hd)) (zero_add n) := by
  let := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  unfold restrictedDualExtEquiv
  rw [AddEquiv.trans_apply, Adjunction.extEquiv_apply]

/-- The inverse sends an extension through the first dual functor, postcomposes with
the counit and reverses the arrows back to the original category. -/
theorem restrictedDualExtEquiv_symm_apply (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) (x : Ext.{w} X (restrictedDual d hd Y) n) :
    letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
    (restrictedDualExtEquiv e he d hd hA hB X Y n).symm x =
      (Ext.opAddEquiv Y (restrictedDual e he X) n).symm
        ((x.mapExactFunctor (restrictedDualFunctor.{u, max u v} e he).rightOp).comp
          (Ext.mk₀ ((restrictedDualAdjunction e he d hd hA hB).counit.app (op Y)))
          (add_zero n)) := by
  let := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  unfold restrictedDualExtEquiv
  rw [AddEquiv.symm_trans_apply, Adjunction.extEquiv_symm_apply]

end AlgHom
