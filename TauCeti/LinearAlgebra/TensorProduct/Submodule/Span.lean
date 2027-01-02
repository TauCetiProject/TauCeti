/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Spanning via scalar extension

If the ranges of a family of linear maps span the target, a set containing the images of
spanning sets under the base-changed maps spans the base-changed target.

If an `O`-submodule `S` spans `W` over an `O`-algebra `K`, generators of `S` over `O` give
generators of `L ⊗[K] W` over every `K`-algebra `L` (`Submodule.span_range_one_tmul_eq_top`).

Let `A` be an `R`-algebra and `v ∈ M`. The scalar extension to `A` of the line `R v` is the line of
`1 ⊗ v`. So an `A`-linear map `A ⊗ M → A ⊗ N` carries it into the scalar extension of `R w` if and
only if it maps `1 ⊗ v` to some `c ⊗ w` (`Submodule.map_baseChange_span_singleton_le_iff`).
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- If the ranges of `f i` span `W` over `R`, the sets `s i` span their scalar extensions over `A`,
and the base changes of `f i` send `s i` into `t`, then `t` spans `A ⊗[R] W` over `A`. -/
theorem span_eq_top_of_mapsTo_baseChange {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    {W : Type*} [AddCommMonoid W] [Module R W] (f : ∀ i, V i →ₗ[R] W)
    (hspan : Submodule.span R (⋃ i, Set.range (f i)) = ⊤)
    {s : ∀ i, Set (A ⊗[R] V i)} {t : Set (A ⊗[R] W)}
    (hs : ∀ i, Submodule.span A (s i) = ⊤)
    (hf : ∀ i, Set.MapsTo ((f i).baseChange A) (s i) t) : Submodule.span A t = ⊤ := by
  rw [← Set.range_sigma_eq_iUnion_range (fun x : Σ i, V i ↦ f x.1 x.2)] at hspan
  rw [eq_top_iff, ← span_one_tmul_eq_top (A := A) hspan, Submodule.span_le]
  rintro _ ⟨⟨i, x⟩, rfl⟩
  have hx : (1 : A) ⊗ₜ[R] x ∈ Submodule.span A (s i) := by
    rw [hs i]
    exact Submodule.mem_top
  simpa only [LinearMap.baseChange_tmul] using Submodule.mapsTo_span (hf i) hx

end TauCeti

namespace Submodule

/-- If the `O`-submodule `S` spans `W` over `K`, elements `b k` which generate `S` over `O` give a
spanning family `1 ⊗ b k` of `L ⊗[K] W` over every `K`-algebra `L`. In particular this holds for the
full lattices and for the orders of a `K`-algebra. -/
theorem span_range_one_tmul_eq_top {O K W κ : Type*} [CommSemiring O] [CommSemiring K]
    [Algebra O K] [AddCommMonoid W] [Module O W] [Module K W] [IsScalarTower O K W] (L : Type*)
    [Semiring L] [Algebra K L] {S : Submodule O W} (hS : span K (S : Set W) = ⊤) {b : κ → S}
    (hb : span O (Set.range b) = ⊤) :
    span L (Set.range fun k ↦ (1 : L) ⊗ₜ[K] (b k : W)) = ⊤ := by
  have h : span O (Set.range fun k ↦ (b k : W)) = S := by
    have := congrArg (map S.subtype) hb
    rwa [map_span, ← Set.range_comp, map_top, range_subtype] at this
  refine TauCeti.span_one_tmul_eq_top ?_
  rw [← span_span_of_tower O, h, hS]

end Submodule

/-- An `A`-linear map `f : A ⊗ M → A ⊗ N` carries the scalar extension of the line of `v` into the
scalar extension of the line of `w` if and only if `f (1 ⊗ v) = c ⊗ w` for some `c` in `A`. -/
theorem Submodule.map_baseChange_span_singleton_le_iff {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : A ⊗[R] M →ₗ[A] A ⊗[R] N} {v : M} {w : N} :
    ((R ∙ v).baseChange A).map f ≤ (R ∙ w).baseChange A ↔ ∃ c : A, f (1 ⊗ₜ v) = c ⊗ₜ w := by
  simp [baseChange_span, map_span, mem_span_singleton, TensorProduct.smul_tmul', eq_comm]
