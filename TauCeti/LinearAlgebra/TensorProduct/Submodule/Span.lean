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
