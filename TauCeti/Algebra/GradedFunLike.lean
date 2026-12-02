/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedFunLike

/-!
# Injective graded maps reflect homogeneity

For decompositions `ℳ` of `M` and `𝒩` of `N`, an injective additive map `f : M → N` sending each
`ℳ i` into `𝒩 i` also reflects homogeneity: `f x ∈ 𝒩 i` exactly when `x ∈ ℳ i`
(`Graded.map_mem_iff_of_injective`). In particular the inverse of a bijective graded ring
homomorphism is again graded.
-/

public section

variable {ι M N σ τ F : Type*} [DecidableEq ι] [AddCommMonoid M] [AddCommMonoid N]
  [SetLike σ M] [SetLike τ N] [AddSubmonoidClass σ M] [AddSubmonoidClass τ N]
  {ℳ : ι → σ} {𝒩 : ι → τ} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [FunLike F M N] [GradedFunLike F ℳ 𝒩] [AddMonoidHomClass F M N]

/-- An injective graded additive map reflects homogeneity: `f x` is homogeneous of degree `i`
exactly when `x` is. In particular the inverse of a bijective graded ring homomorphism is again
graded. -/
theorem Graded.map_mem_iff_of_injective (f : F) (hf : Function.Injective f) {i : ι} {x : M} :
    f x ∈ 𝒩 i ↔ x ∈ ℳ i := by
  refine ⟨fun h ↦ ?_, Graded.map_mem f⟩
  -- `f` sends the degree-`i` component of each element to the degree-`i` component of its image
  have hcomp (y : M) : f (DirectSum.decompose ℳ y i) = DirectSum.decompose 𝒩 (f y) i := by
    induction y using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous j y =>
      obtain ⟨y, hy⟩ := y
      by_cases hji : j = i
      · subst hji
        simp [DirectSum.decompose_of_mem_same, hy, Graded.map_mem f hy]
      · simp [DirectSum.decompose_of_mem_ne _ hy hji,
          DirectSum.decompose_of_mem_ne _ (Graded.map_mem f hy) hji]
    | add y z hy hz => simp [hy, hz]
  -- the degree-`i` component of `f x` is `f x` itself
  rw [← hf ((hcomp x).trans (DirectSum.decompose_of_mem_same 𝒩 h))]
  exact SetLike.coe_mem _

