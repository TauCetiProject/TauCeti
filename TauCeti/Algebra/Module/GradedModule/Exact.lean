/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Exactness on homogeneous components

For a homogeneous map of degree `r`, an element of the image in degree `p + r` has a
preimage in degree `p`. When the first map has degree zero, this lets us test exactness
on each piece of the middle module. The second map can have any degree.
The semiring acting on the pieces need not be the semiring of linearity of the maps.

Adapted from the unpublished `KoszulHomogeneousExact.lean` by The Tau Ceti contributors.
-/

public section

open TauCeti

namespace LinearMap.IsHomogeneous

variable {ι R S M N P : Type*} [DecidableEq ι] [AddRightCancelMonoid ι]
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [Module S M]
    [AddCommMonoid N] [Module R N] [Module S N]
    {f : M →ₗ[S] N} {r : ι}

/-- A vector of degree `p + r` in the range of a homogeneous map of degree `r` has a
preimage of degree `p`. Projecting any preimage to that degree suffices. -/
theorem mem_range_iff_exists_mem_piece
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝]
    (hf : IsHomogeneous f ℳ 𝓝 r) (p : ι) {y : N} (hy : y ∈ 𝓝 (p + r)) :
    y ∈ Set.range f ↔ ∃ x ∈ ℳ p, f x = y := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨DirectSum.decompose ℳ x p, SetLike.coe_mem _, ?_⟩
    rw [hf.map_decompose, DirectSum.decompose_of_mem_same 𝓝 hy]
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

variable [AddCommMonoid P] [Module R P] [Module S P]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {K : InternalGrading R P ι}
    {g : N →ₗ[S] P}

/-- For a degree-zero map followed by a homogeneous map of any degree, exactness can be
checked on each homogeneous piece of the middle module. -/
theorem exact_iff_forall_mem_piece (hf : IsHomogeneous f G.piece H.piece 0)
    (hg : IsHomogeneous g H.piece K.piece r) :
    Function.Exact f g ↔
      ∀ p, ∀ y ∈ H.piece p, (g y = 0 ↔ ∃ x ∈ G.piece p, f x = y) := by
  have lift (p : ι) {y : N} (hy : y ∈ H.piece p) :=
    hf.mem_range_iff_exists_mem_piece p (y := y) (by rwa [add_zero])
  constructor
  · intro h p y hy
    exact (h y).trans (lift p hy)
  · intro h
    apply LinearMap.exact_iff.mpr
    apply _root_.DirectSum.AddSubmonoidClass.IsHomogeneous.ext
      hg.isHomogeneous_ker hf.isHomogeneous_range
    intro p y hy
    exact (h p y hy).trans (lift p hy).symm

end LinearMap.IsHomogeneous
