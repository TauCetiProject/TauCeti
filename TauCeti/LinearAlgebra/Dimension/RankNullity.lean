/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank–nullity on a submodule in terms of `finrank`

Mathlib's `LinearMap.rank_map_add_rank_inf_ker` says that a linear map `f` restricted to a submodule
`p` has image `f(p)` and kernel `p ⊓ ker f` of ranks adding to the rank of `p`. This file records
its `finrank` form for a finitely generated submodule `p` over a ring with the rank-nullity
property, such as a division ring or a commutative domain.

## Main results

* `LinearMap.finrank_map_add_finrank_inf_ker`: `dim f(p) + dim (p ⊓ ker f) = dim p`.
* `LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero`: a linear form that does not vanish on `p`
  cuts it by one dimension, `dim (p ⊓ ker φ) + 1 = dim p`.
* `LinearMap.ker_eq_span_singleton_of_finrank_eq_add_one`: a surjective linear map whose domain
  has one more dimension than its target has as kernel the line through any nonzero kernel vector.
-/

public section

namespace LinearMap

universe v

/-- The `finrank` form of `LinearMap.rank_map_add_rank_inf_ker`, **rank–nullity on a
submodule**: the image `f(p)` and the kernel `p ⊓ ker f` of a linear map on a finite submodule `p`
have dimensions adding to that of `p`. -/
theorem finrank_map_add_finrank_inf_ker {K : Type*} {M : Type v} {N : Type*} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (f : M →ₗ[K] N) (p : Submodule K M) [Module.Finite K p] :
    Module.finrank K (p.map f) + Module.finrank K ↥(p ⊓ ker f) = Module.finrank K p := by
  rw [← (f.domRestrict p).finrank_range_add_finrank_ker, range_domRestrict, ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p, Submodule.map_comap_subtype]

/-- **Cutting a submodule by a hyperplane.** A linear form `φ` that does not vanish at some vector
of a finite submodule `p` maps `p` onto the scalars, so the hyperplane `ker φ` cuts `p` down by one
dimension. This is the submodule form of `Module.Dual.finrank_ker_add_one_of_ne_zero`. -/
theorem finrank_inf_ker_add_one_of_apply_ne_zero {K : Type*} {M : Type v} [DivisionRing K]
    [AddCommGroup M] [Module K M] (φ : M →ₗ[K] K) {p : Submodule K M} [Module.Finite K p] {v : M}
    (hv : v ∈ p) (hφ : φ v ≠ 0) :
    Module.finrank K ↥(p ⊓ ker φ) + 1 = Module.finrank K p := by
  have hmap : p.map φ = ⊤ := Submodule.eq_top_iff'.2 fun x ↦
    ⟨(x * (φ v)⁻¹) • v, p.smul_mem _ hv, by simp [inv_mul_cancel_right₀ hφ]⟩
  rw [← φ.finrank_map_add_finrank_inf_ker p, hmap, finrank_top, Module.finrank_self, add_comm]

/-- **A kernel of dimension one.** By rank–nullity, a surjective linear map `f : M → N` with
`dim M = dim N + 1` has a one-dimensional kernel, so its kernel is the line through any nonzero
vector `x` of the kernel. -/
theorem ker_eq_span_singleton_of_finrank_eq_add_one {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {f : M →ₗ[K] N}
    (hf : Function.Surjective f) (h : Module.finrank K M = Module.finrank K N + 1) {x : M}
    (hx : x ∈ ker f) (hx0 : x ≠ 0) :
    ker f = K ∙ x := by
  have : Module.Finite K M := Module.finite_of_finrank_pos (by omega)
  have hrank := f.finrank_range_add_finrank_ker
  rw [range_eq_top.2 hf, finrank_top, h] at hrank
  exact eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hx hx0

end LinearMap
