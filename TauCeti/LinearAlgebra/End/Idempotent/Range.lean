/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.RingTheory.Idempotents
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Products of ranges of sums of orthogonal idempotents

For a complete family of orthogonal projections, membership in the range of a partial sum
is detected by the projections outside the sum. In an algebra this reduces containment of
products of two such ranges to testing individual pairs of components.

In a cometric association scheme the projections are the primitive idempotents acting on
functions. Vanishing of the Krein parameters above degree `i + j` then puts products of
functions of degrees at most `i` and `j` in the space of degree at most `i + j`.
-/

public section

open Finset LinearMap

namespace CompleteOrthogonalIdempotents

variable {R ι : Type*} [Semiring R] [Fintype ι]

/-- A vector belongs to the range of a partial sum of a complete family of orthogonal
idempotents exactly when every omitted projection annihilates it. -/
theorem mem_range_sum_iff {M : Type*} [AddCommMonoid M] [Module R M]
    {E : ι → Module.End R M} (hE : CompleteOrthogonalIdempotents E)
    {s : Finset ι} {x : M} :
    x ∈ range (∑ i ∈ s, E i) ↔ ∀ i ∉ s, E i x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [← mul_apply_eq_comp, hE.toOrthogonalIdempotents.mul_sum_of_notMem hi]
    rfl
  · intro h
    refine ⟨x, ?_⟩
    rw [LinearMap.sum_apply, sum_subset (subset_univ s) (fun i _ hi ↦ h i hi),
      ← LinearMap.sum_apply, hE.complete]
    rfl

/-- Products from two partial ranges lie in a third if and only if each omitted projection
annihilates the products from every pair of constituent ranges. -/
theorem range_sum_mul_range_sum_le_iff {A : Type*} [Semiring A] [Module R A]
    [IsScalarTower R A A] {E : ι → Module.End R A} (hE : CompleteOrthogonalIdempotents E)
    {s t u : Finset ι} :
    range (∑ i ∈ s, E i) * range (∑ j ∈ t, E j) ≤ range (∑ k ∈ u, E k) ↔
      ∀ i ∈ s, ∀ j ∈ t, ∀ k ∉ u, ∀ x y : A, E k (E i x * E j y) = 0 := by
  rw [Submodule.mul_le]
  constructor
  · intro h i hi j hj k hk x y
    have hm {v : Finset ι} {a : ι} (ha : a ∈ v) (z : A) : E a z ∈ range (∑ b ∈ v, E b) :=
      ⟨E a z, by rw [← mul_apply_eq_comp, hE.toOrthogonalIdempotents.sum_mul_of_mem ha]⟩
    exact hE.mem_range_sum_iff.mp (h _ (hm hi x) _ (hm hj y)) k hk
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine hE.mem_range_sum_iff.mpr fun k hk ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_mul_sum, map_sum]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [map_sum]
    exact sum_eq_zero fun j hj ↦ h i hi j hj k hk x y

end CompleteOrthogonalIdempotents
