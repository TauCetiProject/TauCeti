/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Spans of indexed families

For two families of the same finite size, one inclusion of spans suffices for equality
if the smaller span comes from an independent family. For families in a submodule we
also transport membership in a selected span to the ambient module. A semilinear map whose range
spans its target vanishes only when the target is zero
(`LinearMap.eq_zero_iff_subsingleton_of_span_range_eq_top`). Replacing one member of a family
by `x` gives the span of the other members together with `x` (`Submodule.span_range_update`).
-/

public section

open Module Submodule

/-- The span of a finite family is finitely generated. Used locally to infer finiteness for
the spans of families restricted to a finset. -/
local instance Module.Finite.span_range {R V I : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Finite I]
    (v : I → V) : Module.Finite R (span R (Set.range v)) :=
  Module.Finite.span_of_finite R (Set.finite_range v)

/-- If an independent family lies in the span of a family of the same finite size,
the two spans coincide. -/
theorem LinearIndependent.span_range_eq_of_mem_span {ι K V : Type*} [Finite ι] [DivisionRing K]
    [AddCommGroup V] [Module K V] {u v : ι → V} (hv : LinearIndependent K v)
    (h : ∀ i, v i ∈ span K (Set.range u)) :
    span K (Set.range v) = span K (Set.range u) := by
  let := Fintype.ofFinite ι
  refine eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr h)) ?_
  rw [finrank_span_eq_card hv]
  exact finrank_range_le_card u

/-- A vector that differs from a multiple of a selected generator by an element of the
selected span belongs to that span also in the ambient module. -/
theorem Submodule.coe_mem_span_image_of_sub_smul_mem_span_image
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] (W : Submodule R M)
    {u : ι → W} {s : Set ι} {i : ι} {x : W} {r : R} (hi : i ∈ s)
    (h : x - r • u i ∈ span R (u '' s)) :
    (x : M) ∈ span R ((fun j ↦ (u j : M)) '' s) := by
  have hx := (sub_mem_iff_left _ (smul_mem _ r (subset_span (Set.mem_image_of_mem u hi)))).mp h
  simpa only [Set.image_image, subtype_apply] using apply_mem_span_image_of_mem_span W.subtype hx

/-- A semilinear map whose range spans its target vanishes exactly when the target is zero. -/
theorem LinearMap.eq_zero_iff_subsingleton_of_span_range_eq_top {R R₂ M M₂ : Type*} [Semiring R]
    [Semiring R₂] {σ : R →+* R₂} [AddCommMonoid M] [AddCommMonoid M₂] [Module R M]
    [Module R₂ M₂] (f : M →ₛₗ[σ] M₂) (h : span R₂ (Set.range f) = ⊤) :
    f = 0 ↔ Subsingleton M₂ := by
  refine ⟨fun hf ↦ ?_, fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  have hbot : span R₂ (Set.range f) = ⊥ :=
    span_eq_bot.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ congrArg (· m) hf
  exact (Submodule.subsingleton_iff R₂).mp (subsingleton_iff_bot_eq_top.mp (hbot.symm.trans h))

/-- Replacing the member `f j` of a family by `x` gives the span of the other members together
with `x`. -/
theorem Submodule.span_range_update {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq ι] (f : ι → M) (j : ι) (x : M) :
    span R (Set.range (Function.update f j x)) =
      span R (Set.range fun i : {i // i ≠ j} ↦ f i) ⊔ span R {x} := by
  rw [← span_union]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      simp
    · exact Or.inl ⟨i, hi, by simp [hi]⟩
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by simp [hi]⟩
    · exact ⟨j, by simp⟩
