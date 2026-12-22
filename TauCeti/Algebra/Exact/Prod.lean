/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness through the projection and inclusion of a product

For linear maps `f : M → A` and `g : A → N`, the sequence

`A --inr ∘ g--> M × N --f ∘ fst--> A`

is exact exactly when `f` is injective and `g` is surjective
(`LinearMap.exact_inr_comp_comp_fst_iff`). This is the exactness, at the even place, of the
two-periodic complex folded from a complex `M --f--> A --g--> N` of length two.

A complex `M₀ --f--> M₁ --g--> M₂ --h--> M₃` of length three folds into the two-periodic sequence

`M₁ × M₃ --inr ∘ g ∘ fst--> M₀ × M₂ --f × h--> M₁ × M₃ --inr ∘ g ∘ fst--> M₀ × M₂`.

It is exact at `M₀ × M₂` exactly when `f` is injective and `M₁ --g--> M₂ --h--> M₃` is exact
(`LinearMap.exact_inr_comp_comp_fst_prodMap_iff`), and at `M₁ × M₃` exactly when
`M₀ --f--> M₁ --g--> M₂` is exact and `h` is surjective
(`LinearMap.exact_prodMap_inr_comp_comp_fst_iff`). So the folded sequence is exact at both places
exactly when `0 → M₀ → M₁ → M₂ → M₃ → 0` is exact.
-/

public section

namespace LinearMap

variable {R M N A : Type*} [Semiring R] [AddCommGroup M] [AddCommMonoid N] [AddCommMonoid A]
  [Module R M] [Module R N] [Module R A]

/-- The sequence `A --inr ∘ g--> M × N --f ∘ fst--> A` is exact exactly when `f` is injective and
`g` is surjective. -/
theorem exact_inr_comp_comp_fst_iff (f : M →ₗ[R] A) (g : A →ₗ[R] N) :
    Function.Exact (inr R M N ∘ₗ g) (f ∘ₗ fst R M N) ↔
      Function.Injective f ∧ Function.Surjective g := by
  refine ⟨fun h ↦ ⟨(injective_iff_map_eq_zero f).2 fun a ha ↦ ?_, fun c ↦ ?_⟩,
    fun ⟨hf, hg⟩ y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (h (a, 0)).1 (by simp [ha])
    exact (congrArg Prod.fst hz).symm
  · obtain ⟨z, hz⟩ := (h (0, c)).1 (by simp)
    exact ⟨z, congrArg Prod.snd hz⟩
  · obtain ⟨z, hz⟩ := hg y.2
    exact ⟨z, Prod.ext (hf (by simpa using hy.symm)) hz⟩
  · rintro ⟨z, rfl⟩
    simp

section LengthThree

variable {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R M₁] [Module R M₂] [Module R M₃]

/-- The sequence `M₁ × M₃ --inr ∘ g ∘ fst--> M₀ × M₂ --f × h--> M₁ × M₃` is exact exactly when `f`
is injective and `M₁ --g--> M₂ --h--> M₃` is exact. -/
theorem exact_inr_comp_comp_fst_prodMap_iff {M₀ : Type*} [AddCommGroup M₀] [Module R M₀]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (h : M₂ →ₗ[R] M₃) :
    Function.Exact (inr R M₀ M₂ ∘ₗ g ∘ₗ fst R M₁ M₃) (f.prodMap h) ↔
      Function.Injective f ∧ Function.Exact g h := by
  refine ⟨fun H ↦ ⟨(injective_iff_map_eq_zero f).2 fun a ha ↦ ?_, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩,
    fun ⟨hf, hgh⟩ y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (H (a, 0)).1 (by simp [ha])
    exact (congrArg Prod.fst hz).symm
  · obtain ⟨z, hz⟩ := (H (0, y)).1 (by simp [hy])
    exact ⟨z.1, congrArg Prod.snd hz⟩
  · rintro ⟨z, rfl⟩
    simpa using congrArg Prod.snd ((H _).2 ⟨(z, 0), rfl⟩)
  · simp only [prodMap_apply, Prod.mk_eq_zero] at hy
    obtain ⟨z, hz⟩ := (hgh y.2).1 hy.2
    exact ⟨(z, 0), Prod.ext (hf (by simpa using hy.1.symm)) hz⟩
  · rintro ⟨z, rfl⟩
    simpa using (hgh (g z.1)).2 ⟨z.1, rfl⟩

/-- The sequence `M₀ × M₂ --f × h--> M₁ × M₃ --inr ∘ g ∘ fst--> M₀ × M₂` is exact exactly when
`M₀ --f--> M₁ --g--> M₂` is exact and `h` is surjective. -/
theorem exact_prodMap_inr_comp_comp_fst_iff {M₀ : Type*} [AddCommMonoid M₀] [Module R M₀]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (h : M₂ →ₗ[R] M₃) :
    Function.Exact (f.prodMap h) (inr R M₀ M₂ ∘ₗ g ∘ₗ fst R M₁ M₃) ↔
      Function.Exact f g ∧ Function.Surjective h := by
  refine ⟨fun H ↦ ⟨fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, fun c ↦ ?_⟩,
    fun ⟨hfg, hh⟩ y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := (H (y, 0)).1 (by simp [hy])
    exact ⟨z.1, congrArg Prod.fst hz⟩
  · rintro ⟨a, rfl⟩
    simpa using congrArg Prod.snd ((H _).2 ⟨(a, 0), rfl⟩)
  · obtain ⟨z, hz⟩ := (H (0, c)).1 (by simp)
    exact ⟨z.2, congrArg Prod.snd hz⟩
  · obtain ⟨a, ha⟩ := (hfg y.1).1 (by simpa using hy)
    obtain ⟨b, hb⟩ := hh y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨z, rfl⟩
    simpa using (hfg (f z.1)).2 ⟨z.1, rfl⟩

end LengthThree

end LinearMap
