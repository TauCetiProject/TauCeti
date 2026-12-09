/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Linear

/-!
# Two-term complexes of modules and scalars

This file collects facts about Mathlib's two-term complexes `HomologicalComplex.double φ h` of
modules that involve scalar multiplication.

## Main results

* `HomologicalComplex.isSMulRegular_double_X`: multiplication by `f` is injective on the terms of
  a two-term complex if it is on its two nonzero terms.
* `HomologicalComplex.double_smul_d`: the differential of `[X₀ --f • ψ--> X₁]` is `f` times that of
  `[X₀ --ψ--> X₁]`, the two complexes having the same terms.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex

section Ring

variable {R : Type u} [Ring R] {X₀ X₁ : ModuleCat.{v} R} (φ : X₀ ⟶ X₁) {ι : Type*}
  {c : ComplexShape ι} {i₀ i₁ : ι} (h : c.Rel i₀ i₁) {f : R}

/-- Multiplication by `f` is injective on every term of the two-term complex `[X₀ --φ--> X₁]` when
it is injective on `X₀` and on `X₁`. -/
lemma isSMulRegular_double_X (h₀ : IsSMulRegular X₀ f) (h₁ : IsSMulRegular X₁ f) (k : ι) :
    IsSMulRegular ((double φ h).X k) f := by
  by_cases hk₀ : k = i₀
  · subst hk₀
    exact h₀.of_injective (doubleXIso₀ φ h).toLinearEquiv
      (doubleXIso₀ φ h).toLinearEquiv.injective
  by_cases hk₁ : k = i₁
  · subst hk₁
    exact h₁.of_injective (doubleXIso₁ φ h (Ne.symm hk₀)).toLinearEquiv
      (doubleXIso₁ φ h (Ne.symm hk₀)).toLinearEquiv.injective
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_double_X φ h k hk₀ hk₁)
  exact fun _ _ _ ↦ Subsingleton.elim _ _

end Ring

section CommRing

variable {R : Type u} [CommRing R] {X₀ X₁ : ModuleCat.{v} R} {ι : Type*} {c : ComplexShape ι}
  {i₀ i₁ : ι} (h : c.Rel i₀ i₁) (f : R)

/-- The differential of the two-term complex `[X₀ --f • ψ--> X₁]` is `f` times that of
`[X₀ --ψ--> X₁]`. Both complexes have the same terms by definition of `double`, so the identities
compare them. -/
lemma double_smul_d (ψ : X₀ ⟶ X₁) (i j : ι) :
    (double (f • ψ) h).d i j ≫ 𝟙 _ = f • (𝟙 _ ≫ (double ψ h).d i j) := by
  -- The comparison isomorphisms `doubleXIso₀`, `doubleXIso₁` and the zero maps of the two
  -- complexes agree up to unfolding `double`; each case closes by `rfl` once the differentials
  -- are computed.
  by_cases hne : i₀ = i₁
  · -- When `i₀ = i₁`, both differentials vanish by definition of `double`.
    have hz (φ : X₀ ⟶ X₁) : (double φ h).d i j = 0 := dite_eq_right (by tauto)
    rw [hz, hz, zero_comp, comp_zero, smul_zero]
    rfl
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i₁
    · subst hj
      rw [double_d _ h hne, double_d _ h hne]
      simp only [Category.comp_id, Category.id_comp, Linear.comp_smul, Linear.smul_comp]
      rfl
    · rw [double_d_eq_zero₁ _ h _ _ hj, double_d_eq_zero₁ _ h _ _ hj, Category.comp_id,
        Category.id_comp, smul_zero]
      rfl
  · rw [double_d_eq_zero₀ _ h _ _ hi, double_d_eq_zero₀ _ h _ _ hi, Category.comp_id,
      Category.id_comp, smul_zero]
    rfl

end CommRing

end HomologicalComplex
