/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.DirectSum.Internal

/-!
# Images of graded pieces under homogeneous maps

A homogeneous linear map `g : M → N` of degree `r` carries the piece `M_p` onto the part of its
image of degree `p + r`, as soon as `p ↦ p + r` is injective. The degrees form any additive monoid.
For cancellative degrees this is `LinearMap.IsHomogeneous.map_piece_eq_inf_range`.

## Main results

* `LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_injective`: the statement for a degree `r` with
  an injective shift.
* `LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_degree_zero`: the case `r = 0`.
-/

public section

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A homogeneous linear map whose degree `r` shifts degrees injectively carries the degree-`p`
piece onto the elements of its image of degree `p + r`. When addition of degrees is cancellative,
this is `LinearMap.IsHomogeneous.map_piece_eq_inf_range`. -/
theorem LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_injective
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {g : M →ₗ[R] N} {r : ι}
    (hg : LinearMap.IsHomogeneous g ℳ 𝓝 r) (hr : Function.Injective (· + r)) (p : ι) :
    (ℳ p).map g = 𝓝 (p + r) ⊓ LinearMap.range g := by
  refine le_antisymm (fun _ ⟨x, hx, hgx⟩ ↦ ⟨hgx ▸ hg.map_mem hx, x, hgx⟩) ?_
  rintro y ⟨hy, x, rfl⟩
  refine ⟨DirectSum.decompose ℳ x p, SetLike.coe_mem _, ?_⟩
  have h := DirectSum.map_decompose_shift ℳ 𝓝 g.toAddMonoidHom (· + r) hr
    (fun _ _ hx ↦ hg.map_mem hx) p x
  exact h.trans (DirectSum.decompose_of_mem_same 𝓝 hy)

/-- A homogeneous linear map of degree zero carries the degree-`p` piece onto the elements of its
image of degree `p`, for degrees in any additive monoid. -/
theorem LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_degree_zero
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {g : M →ₗ[R] N}
    (hg : LinearMap.IsHomogeneous g ℳ 𝓝 0) (p : ι) :
    (ℳ p).map g = 𝓝 p ⊓ LinearMap.range g := by
  simpa only [add_zero] using hg.map_piece_eq_inf_range_of_injective
    (fun _ _ h ↦ by simpa only [add_zero] using h) p
