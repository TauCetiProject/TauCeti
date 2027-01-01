/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# `Ext` and ideals annihilating an object

Let `C` be an `R`-linear abelian category and let `I` be an ideal of `R` annihilating an object `N`,
that is, `r • 𝟙 N = 0` for every `r ∈ I`. Then `I` annihilates every `Extⁿ(N, M)`, by
`CategoryTheory.Abelian.Ext.smul_eq_zero_of_smul_id_eq_zero_left`. This file draws two consequences.

## Main results

* `CategoryTheory.Abelian.Ext.subsingleton_of_sup_eq_top`: `Extⁿ(N, M)` vanishes when comaximal
  ideals annihilate `N` and `M`.
* `CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_mem_smul_top`: a morphism in `I • Hom(K, F)`
  induces zero on `Extⁿ(N, -)` when `I` annihilates `N`.

For modules over a commutative ring, the same results in terms of `Module.annihilator` are in
`TauCeti.Algebra.Category.ModuleCat.Ext.Basic`.
-/

public section

universe w v u

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {R : Type*} [Ring R] [Linear R C]

/-- If the ideals `I` and `J` are comaximal, `I` annihilates `N` and `J` annihilates `M`, then
`Extⁿ(N, M) = 0` for every `n`. -/
theorem subsingleton_of_sup_eq_top {N M : C} {I J : Ideal R}
    (h : I ⊔ J = ⊤) (hI : ∀ r ∈ I, r • 𝟙 N = 0) (hJ : ∀ r ∈ J, r • 𝟙 M = 0) (n : ℕ) :
    Subsingleton (Ext.{w} N M n) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ J)
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  rw [← one_smul R z, ← hab, add_smul, smul_eq_zero_of_smul_id_eq_zero_left (hI a ha),
    smul_eq_zero_of_smul_id_eq_zero (hJ b hb), add_zero]

/-- If the ideal `I` annihilates `N` and the morphism `f : K ⟶ F` lies in `I • Hom(K, F)`, then
`f` induces the zero map `Extⁿ(N, K) → Extⁿ(N, F)`. -/
theorem comp_mk₀_eq_zero_of_mem_smul_top {N K F : C}
    {I : Ideal R} (hI : ∀ r ∈ I, r • 𝟙 N = 0) {f : K ⟶ F}
    (hf : f ∈ I • (⊤ : Submodule R (K ⟶ F))) {n : ℕ} (x : Ext.{w} N K n) :
    x.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  refine Submodule.smul_induction_on hf (fun r hr g _ ↦ ?_) fun g₁ g₂ h₁ h₂ ↦ ?_
  · rw [Ext.mk₀_smul, Ext.comp_smul, smul_eq_zero_of_smul_id_eq_zero_left (hI r hr)]
  · rw [Ext.mk₀_add, Ext.comp_add, h₁, h₂, add_zero]

end CategoryTheory.Abelian.Ext
