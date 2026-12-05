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

end LinearMap
