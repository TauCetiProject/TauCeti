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

Over a self-injective commutative ring the exact adjunction transposes extensions in every
degree. To transfer off-diagonal vanishing from right to left for graded augmentation
modules, one must also identify
the restricted duals of their shifts. Those identifications are separate from this comparison.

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
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (h𝒜 : ⨆ i, 𝒜 i = ⊤)
    (hA : ∀ a, (e (d a).unop).unop = a) (hB : ∀ b, (d (e b).unop).unop = b)
    [Module.Injective k k]
    [HasExt.{w} (GradedModuleCat.{max u v} 𝒜)] [HasExt.{w'} (GradedModuleCat.{max u v} ℬ)]

/-- Transpose all extensions into restricted duals. Over a self-injective base ring the
weight spaces can be arbitrary modules. -/
def restrictedDualExtEquiv (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) :
    Ext.{w'} Y (restrictedDual e he hℬ X) n ≃+ Ext.{w} X (restrictedDual d hd h𝒜 Y) n := by
  letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  exact (Ext.opAddEquiv Y (restrictedDual e he hℬ X) n).trans
    ((restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).extEquiv (X := X) (Y := op Y))

/-- On extension classes, reverse arrows, apply the second dual functor, and precompose
with the unit of the adjunction. -/
theorem restrictedDualExtEquiv_apply (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) (x : Ext.{w'} Y (restrictedDual e he hℬ X) n) :
    letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
    restrictedDualExtEquiv e he hℬ d hd h𝒜 hA hB X Y n x =
      (Ext.mk₀ ((restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).unit.app X)).comp
        ((Ext.opAddEquiv Y (restrictedDual e he hℬ X) n x).mapExactFunctor
          (restrictedDualFunctor.{u, max u v} d hd h𝒜)) (zero_add n) := by
  let := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  unfold restrictedDualExtEquiv
  rw [AddEquiv.trans_apply, Adjunction.extEquiv_apply]

/-- The inverse sends an extension through the first dual functor, postcomposes with
the counit and reverses the arrows back to the original category. -/
theorem restrictedDualExtEquiv_symm_apply (X : GradedModuleCat.{max u v} 𝒜)
    (Y : GradedModuleCat.{max u v} ℬ) (n : ℕ) (x : Ext.{w} X (restrictedDual d hd h𝒜 Y) n) :
    letI := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
    (restrictedDualExtEquiv e he hℬ d hd h𝒜 hA hB X Y n).symm x =
      (Ext.opAddEquiv Y (restrictedDual e he hℬ X) n).symm
        ((x.mapExactFunctor (restrictedDualFunctor.{u, max u v} e he hℬ).rightOp).comp
          (Ext.mk₀ ((restrictedDualAdjunction e he hℬ d hd h𝒜 hA hB).counit.app (op Y)))
          (add_zero n)) := by
  let := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  unfold restrictedDualExtEquiv
  rw [AddEquiv.symm_trans_apply, Adjunction.extEquiv_symm_apply]

/-- Degree-zero extension classes transpose by exchanging the two arguments of a pairing. -/
@[simp] theorem restrictedDualExtEquiv_mk₀ {X : GradedModuleCat.{max u v} 𝒜}
    {Y : GradedModuleCat.{max u v} ℬ} (f : Y ⟶ restrictedDual e he hℬ X) :
    restrictedDualExtEquiv e he hℬ d hd h𝒜 hA hB X Y 0 (Ext.mk₀ f) =
      Ext.mk₀ (restrictedTranspose e he hℬ d hd h𝒜 hA f) := by
  let := HasExt.standard (GradedModuleCat.{max u v} ℬ)ᵒᵖ
  unfold restrictedDualExtEquiv
  rw [AddEquiv.trans_apply, Ext.opAddEquiv_mk₀, Adjunction.extEquiv_mk₀,
    restrictedDualAdjunction_homEquiv_apply, Quiver.Hom.unop_op]

/-- In degree zero, the inverse transposes the pairing in the other variable. -/
@[simp] theorem restrictedDualExtEquiv_symm_mk₀ {X : GradedModuleCat.{max u v} 𝒜}
    {Y : GradedModuleCat.{max u v} ℬ} (g : X ⟶ restrictedDual d hd h𝒜 Y) :
    (restrictedDualExtEquiv e he hℬ d hd h𝒜 hA hB X Y 0).symm (Ext.mk₀ g) =
      Ext.mk₀ (restrictedTranspose d hd h𝒜 e he hℬ hB g) := by
  apply (restrictedDualExtEquiv e he hℬ d hd h𝒜 hA hB X Y 0).injective
  simp

end AlgHom
