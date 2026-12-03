/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# The graph of a linear map against the first axis

For a linear map `f : M → M₂`, the graph of `f` and the axis `M × 0` of `M × M₂` meet in
`ker f × 0`, and their sum is `M × range f`, since the second coordinate of `(x, 0) + (y, f y)` is
`f y`. So the two submodules meet only in `0` exactly when `f` is injective, span `M × M₂` exactly
when `f` is surjective, and are complementary exactly when `f` is bijective.

This is the linear model of transversality to a zero section: in the tangent space of a vector
bundle at a zero vector, the zero section is the axis and the graph of a section through that zero
vector is the graph of its linearization. The complement on the other side,
`LinearMap.isCompl_graph_ker_fst`, holds for every `f`.

## Main results

* `LinearMap.disjoint_range_inl_graph_iff`: `M × 0` and the graph of `f` meet only in `0` exactly
  when `f` is injective.
* `LinearMap.codisjoint_range_inl_graph_iff`: they span `M × M₂` exactly when `f` is surjective.
* `LinearMap.isCompl_range_inl_graph_iff`: they are complementary exactly when `f` is bijective.
-/

public section

namespace LinearMap

variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]

/-- The axis `M × 0` and the graph of a linear map `f : M → M₂` meet only at the origin exactly
when `f` is injective: their intersection is `ker f × 0`. -/
theorem disjoint_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    Disjoint (range (inl R M M₂)) (graph f) ↔ Function.Injective f := by
  simp only [range_inl, Submodule.disjoint_def, mem_ker, snd_apply, mem_graph_iff,
    injective_iff_map_eq_zero, Prod.forall, Prod.mk_eq_zero]
  exact ⟨fun h x hx ↦ (h x 0 rfl hx.symm).1, fun h x y hy hxy ↦ ⟨h x (hxy ▸ hy), hy⟩⟩

/-- The axis `M × 0` and the graph of a linear map `f : M → M₂` span `M × M₂` exactly when `f` is
surjective: the second coordinate of `(x, 0) + (y, f y)` is `f y`. -/
theorem codisjoint_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    Codisjoint (range (inl R M M₂)) (graph f) ↔ Function.Surjective f := by
  rw [Submodule.codisjoint_iff_exists_add_eq]
  refine ⟨fun h z ↦ ?_, fun h ⟨x, z⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨y, w⟩, ⟨a, rfl⟩, hw, heq⟩ := h (0, z)
    rw [mem_graph_iff] at hw
    exact ⟨y, by simpa [hw] using congrArg Prod.snd heq⟩
  · obtain ⟨y, rfl⟩ := h z
    exact ⟨(x - y, 0), (y, f y), ⟨x - y, rfl⟩, (mem_graph_iff _ _).2 rfl, by simp⟩

/-- **The axis `M × 0` and the graph of `f` are complementary exactly when `f` is bijective.** -/
theorem isCompl_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    IsCompl (range (inl R M M₂)) (graph f) ↔ Function.Bijective f := by
  rw [isCompl_iff, disjoint_range_inl_graph_iff, codisjoint_range_inl_graph_iff, Function.Bijective]

end LinearMap
