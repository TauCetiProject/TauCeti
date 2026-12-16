/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedFunLike
import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous pieces under graded maps

For decompositions `ℳ` of `M` and `𝒩` of `N`, an injective additive map `f : M → N` sending each
`ℳ i` into `𝒩 i` also reflects homogeneity: `f x ∈ 𝒩 i` exactly when `x ∈ ℳ i`
(`Graded.map_mem_iff_of_injective`). In particular the inverse of a bijective graded ring
homomorphism is again graded.

A surjective graded additive map is surjective on each piece
(`Function.Surjective.exists_mem_eq_of_graded`), so graded quotient properties can be checked
on homogeneous preimages.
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
  -- `f` sends the degree-`i` component of `x` to that of `f x`, which is `f x` itself
  rw [← hf ((TauCeti.DirectSum.map_decompose_restrict 𝒩 ℳ f (fun _ _ ↦ Graded.map_mem f) i x).trans
    (DirectSum.decompose_of_mem_same 𝒩 h))]
  exact SetLike.coe_mem _

/-- Every homogeneous target element has a homogeneous preimage under a surjective graded
additive map. Neither multiplication nor a shared scalar ring is needed. -/
theorem Function.Surjective.exists_mem_eq_of_graded {f : F} (hf : Function.Surjective f)
    {p : ι} {b : N} (hb : b ∈ 𝒩 p) : ∃ a ∈ ℳ p, f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨(DirectSum.decompose ℳ a p : M), (DirectSum.decompose ℳ a p).property, ?_⟩
  rw [← DirectSum.decompose_of_mem_same 𝒩 hb]
  exact TauCeti.DirectSum.map_decompose_restrict 𝒩 ℳ f (fun _ _ ↦ Graded.map_mem f) p a
