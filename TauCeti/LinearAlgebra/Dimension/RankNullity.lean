/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank–nullity in terms of `finrank`

Mathlib's `LinearMap.rank_map_add_rank_inf_ker` says that a linear map `f` restricted to a submodule
`p` has image `f(p)` and kernel `p ⊓ ker f` of ranks adding to the rank of `p`. This file records
its `finrank` form for a finitely generated submodule `p` over a ring with the rank-nullity
property, such as a division ring or a commutative domain. It also records the `finrank` form of
rank–nullity for a linear map whose kernel and codomain, rather than its source, are finitely
generated.

## Main results

* `LinearMap.finrank_map_add_finrank_inf_ker`: `dim f(p) + dim (p ⊓ ker f) = dim p`.
* `LinearMap.finrank_ker_add_finrank_ker_inf`: if `G'` is induced by a linear map `G` on the
  quotients by `W` and `W₂` and `range G ⊓ W₂ = G(W)`, then
  `dim (ker G') + dim (ker G ⊓ W) = dim (ker G)`.
* `LinearMap.finrank_span_inf_ker_of_map_eq_span_singleton`: the span of a finite independent
  family mapping onto a nonzero line loses one dimension on intersecting the kernel.
* `LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero`: a linear form that does not vanish on `p`
  cuts it by one dimension, `dim (p ⊓ ker φ) + 1 = dim p`.
* `LinearMap.ker_eq_span_singleton_of_finrank_eq_add_one`: a surjective linear map whose domain
  has one more dimension than its target has as kernel the line through any nonzero kernel vector.
* `LinearMap.finrank_range_add_finrank_ker_of_finite_ker`: `dim (range f) + dim (ker f) = dim M`
  when `ker f` and the codomain of `f` are finitely generated.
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

/-- Let `G'` be induced by a linear map `G` on the quotients by `W` and `W₂`. If the part of the
range of `G` in `W₂` is the image of `W`, then the dimensions of the kernels of `G'` and of `G` on
`W` add up to the dimension of the kernel of `G`. Only this kernel has to be finitely generated. -/
theorem finrank_ker_add_finrank_ker_inf {K : Type*} {V : Type v} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup V] [Module K V] {V₂ : Type*}
    [AddCommGroup V₂] [Module K V₂] (G : V →ₗ[K] V₂) [Module.Finite K (ker G)] {W : Submodule K V}
    {W₂ : Submodule K V₂} {G' : V ⧸ W →ₗ[K] V₂ ⧸ W₂} (hG' : G'.comp W.mkQ = W₂.mkQ.comp G)
    (hW : range G ⊓ W₂ = W.map G) :
    Module.finrank K (ker G') + Module.finrank K ↥(ker G ⊓ W) = Module.finrank K (ker G) := by
  have hker : ker G' = (ker G).map W.mkQ := by
    refine le_antisymm (fun y hy ↦ ?_) ?_
    · obtain ⟨x, rfl⟩ := W.mkQ_surjective y
      have h := LinearMap.congr_fun hG' x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_ker.1 hy] at h
      have hGx : G x ∈ ker W₂.mkQ := mem_ker.2 h.symm
      rw [Submodule.ker_mkQ] at hGx
      -- correct `x` by an element of `W` with the same image under `G`
      obtain ⟨w, hw, hwx⟩ : G x ∈ W.map G := by
        rw [← hW]
        exact Submodule.mem_inf.2 ⟨mem_range_self G x, hGx⟩
      have hwQ : w ∈ ker W.mkQ := by
        rw [Submodule.ker_mkQ]
        exact hw
      refine Submodule.mem_map.2 ⟨x - w, mem_ker.2 ?_, ?_⟩
      · rw [map_sub, hwx, sub_self]
      · rw [map_sub, mem_ker.1 hwQ, sub_zero]
    · rintro _ ⟨x, hx, rfl⟩
      have h := LinearMap.congr_fun hG' x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_ker.1 hx, map_zero] at h
      exact mem_ker.2 h
  have h := W.mkQ.finrank_map_add_finrank_inf_ker (ker G)
  rwa [Submodule.ker_mkQ, ← hker] at h

/-- An independent family whose span maps onto a line loses one dimension on
intersecting its span with the kernel. Neither ambient space need be finite-dimensional. -/
theorem finrank_span_inf_ker_of_map_eq_span_singleton {K V W ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]
    (f : V →ₗ[K] W) {u : ι → V}
    (hli : LinearIndependent K u) {w : W} (hw : w ≠ 0)
    (hmap : (Submodule.span K (Set.range u)).map f = K ∙ w) :
    Module.finrank K ↥(Submodule.span K (Set.range u) ⊓ ker f) = Fintype.card ι - 1 := by
  have := Module.Finite.span_of_finite K (Set.finite_range u)
  have hr := f.finrank_map_add_finrank_inf_ker (Submodule.span K (Set.range u))
  rw [hmap, finrank_span_singleton hw, finrank_span_eq_card hli] at hr
  omega

/-- **Rank–nullity with finite kernel and codomain.** Over a ring with `StrongRankCondition` and
`HasRankNullity`, if the kernel of `f : M →ₗ[K] N` and the codomain `N` are finitely generated,
then `finrank (range f) + finrank (ker f) = finrank M`. The source `M` need not be finitely
generated. -/
theorem finrank_range_add_finrank_ker_of_finite_ker {K : Type*} {M : Type v} {N : Type*} [Ring K]
    [HasRankNullity.{v} K] [StrongRankCondition K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (f : M →ₗ[K] N) [Module.Finite K N] [Module.Finite K (ker f)] :
    Module.finrank K (range f) + Module.finrank K (ker f) = Module.finrank K M := by
  -- The range, a submodule of the finitely generated codomain, has finite rank, and so has the
  -- source, whose rank is the sum.
  have h := f.lift_rank_range_add_rank_ker
  have hr : Module.rank K (range f) < Cardinal.aleph0 :=
    (Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 K N)
  have hk : Module.rank K (ker f) < Cardinal.aleph0 := Module.rank_lt_aleph0 K _
  apply_fun Cardinal.toNat at h
  rw [Cardinal.toNat_add (Cardinal.lift_lt_aleph0.2 hr) (Cardinal.lift_lt_aleph0.2 hk),
    Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_lift] at h
  simp only [Module.finrank]
  exact h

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
