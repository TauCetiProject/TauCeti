/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Pointwise finite sums of linear maps

Let `g i : M → N` be a family of semilinear maps such that for every `x` only finitely many of the
vectors `g i x` are nonzero. Then `x ↦ ∑ᶠ i, g i x` is a semilinear map, even if infinitely many of
the maps `g i` are nonzero, in which case the sum `∑ᶠ i, g i` in the module of linear maps is `0` by
convention. This file defines the map. A typical family is `i ↦ s i • f i ∘ e i`, where every vector
is killed by all but finitely many of the maps `e i`; the lemmas on finite supports below cover it.

## Main definitions

* `LinearMap.pointwiseFinsum`: the semilinear map `x ↦ ∑ᶠ i, g i x`.

## Main results

* `LinearMap.pointwiseFinsum_apply`: its values.
* `LinearMap.pointwiseFinsum_apply_eq_sum`: its value at `x` is the sum over any finite set outside
  of which the vectors `g i x` are zero.
* `Function.HasFiniteSupport.of_forall_ge_eq_zero`: a family indexed by the natural numbers that is
  zero from some index on has finite support.
* `Function.HasFiniteSupport.map_apply`: applying to each member of a family with finite support a
  map preserving zero, which may depend on the index, gives a family with finite support.
-/

public section

namespace Function.HasFiniteSupport

variable {ι M : Type*} [Zero M]

/-- A family that is zero from some index on has finite support, if there are only finitely many
indices below any given one, as for the natural numbers. -/
theorem of_forall_ge_eq_zero [LinearOrder ι] [LocallyFiniteOrderBot ι] {v : ι → M}
    (hv : ∃ b, ∀ i, b ≤ i → v i = 0) : v.HasFiniteSupport := by
  obtain ⟨b, hb⟩ := hv
  exact (Set.finite_Iio b).subset fun i hi ↦ not_le.1 fun h ↦ hi (hb i h)

/-- Applying maps that preserve zero to the members of a family with finite support gives a family
with finite support. The maps may depend on the index. -/
theorem map_apply {N F : Type*} [Zero N] [FunLike F M N] [ZeroHomClass F M N] (f : ι → F)
    {v : ι → M} (hv : v.HasFiniteSupport) : (fun i ↦ f i (v i)).HasFiniteSupport :=
  Set.Finite.subset hv fun i hi h ↦ hi (by simp only [h, map_zero])

end Function.HasFiniteSupport

namespace LinearMap

variable {ι R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module S N]

/-- **Pointwise finite sum of semilinear maps.** For a family `g` such that for every `x` only
finitely many of the vectors `g i x` are nonzero, this is the semilinear map `x ↦ ∑ᶠ i, g i x`. -/
noncomputable def pointwiseFinsum (g : ι → M →ₛₗ[σ] N)
    (hg : ∀ x, (fun i ↦ g i x).HasFiniteSupport) : M →ₛₗ[σ] N where
  toFun x := ∑ᶠ i, g i x
  map_add' x y := by simp only [map_add, finsum_add_distrib (hg x) (hg y)]
  map_smul' a x := by simp only [map_smulₛₗ, smul_finsum' _ (hg x)]

variable (g : ι → M →ₛₗ[σ] N) (hg : ∀ x, (fun i ↦ g i x).HasFiniteSupport)

@[simp]
theorem pointwiseFinsum_apply (x : M) : pointwiseFinsum g hg x = ∑ᶠ i, g i x := by
  rfl

/-- The value of a pointwise finite sum at `x` is the sum over any finite set of indices outside of
which the vectors `g i x` are zero. -/
theorem pointwiseFinsum_apply_eq_sum {x : M} {s : Finset ι} (hs : ∀ i ∉ s, g i x = 0) :
    pointwiseFinsum g hg x = ∑ i ∈ s, g i x :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun h ↦ hi (hs i h)

end LinearMap
