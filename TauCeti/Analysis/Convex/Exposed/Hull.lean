/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Exposed sets of Minkowski sums and of convex hulls

For a continuous linear functional `l`, `l.toExposed A` is the set of points of `A` at which `l`
attains its greatest value on `A`. This file computes it for the two operations out of which
polytopes are built.

* A point of a Minkowski sum `A + B` maximizes `l` exactly when it is the sum of a maximizer on `A`
  and a maximizer on `B`, so `l.toExposed (A + B) = l.toExposed A + l.toExposed B`
  (`ContinuousLinearMap.toExposed_add`), and the same holds for finite Minkowski sums
  (`ContinuousLinearMap.toExposed_finsetSum`).
* Over a linearly ordered ring, the maximizers of `l` on the convex hull of `A` are the convex
  combinations of its maximizers on `A`,
  `l.toExposed (convexHull 𝕜 A) = convexHull 𝕜 (l.toExposed A)`
  (`ContinuousLinearMap.toExposed_convexHull`). The maximizers on the hull form an extreme subset
  of it, so they are convex combinations of maximizers lying in `A`
  (`IsExtreme.convexHull_inter_subset`).

For the convex hull of a finite set of lattice points these say that the faces of a Minkowski sum of
polytopes are the sums of the faces of the summands with the same outer normal, and that a face of
the convex hull of a finite set is the convex hull of the points of the set lying on it; these are
the facts behind the computation of the faces of Newton polytopes of products and of initial forms.

## Main results

* `ContinuousLinearMap.toExposed_add`: the exposed set of a Minkowski sum.
* `ContinuousLinearMap.toExposed_finsetSum`: the exposed set of a finite Minkowski sum.
* `ContinuousLinearMap.toExposed_convexHull`: the exposed set of a convex hull.
-/

public section

open Set
open scoped Pointwise

namespace ContinuousLinearMap

section OrderedRing

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] (l : StrongDual 𝕜 E)

/-- The exposed set of a single point is that point. -/
@[simp]
theorem toExposed_singleton (x : E) : l.toExposed {x} = {x} := by
  ext y
  simp only [toExposed, mem_singleton_iff, Set.mem_ofPred_eq, forall_eq]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ le_rfl⟩⟩

/-- The empty set has no exposed points. -/
@[simp]
theorem toExposed_empty : l.toExposed (∅ : Set E) = ∅ := by
  simp [toExposed]

variable [IsOrderedAddMonoid 𝕜]

/-- **Exposed sets of a Minkowski sum.** A point of `A + B` maximizes `l` exactly when it is the sum
of a maximizer of `l` on `A` and a maximizer of `l` on `B`. -/
theorem toExposed_add (A B : Set E) : l.toExposed (A + B) = l.toExposed A + l.toExposed B := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
    refine ⟨a, ⟨ha, fun a' ha' ↦ ?_⟩, b, ⟨hb, fun b' hb' ↦ ?_⟩, rfl⟩
    · have := hmax (a' + b) (add_mem_add ha' hb)
      rwa [map_add, map_add, add_le_add_iff_right] at this
    · have := hmax (a + b') (add_mem_add ha hb')
      rwa [map_add, map_add, add_le_add_iff_left] at this
  · rintro ⟨a, ⟨ha, hamax⟩, b, ⟨hb, hbmax⟩, rfl⟩
    refine ⟨add_mem_add ha hb, ?_⟩
    rintro _ ⟨a', ha', b', hb', rfl⟩
    rw [map_add, map_add]
    exact add_le_add (hamax a' ha') (hbmax b' hb')

/-- **Exposed sets of a finite Minkowski sum.** The exposed set of `∑ i ∈ s, A i` is the sum of
the exposed sets of the `A i`; for `s = ∅` both sides are `{0}`. -/
theorem toExposed_finsetSum {ι : Type*} (s : Finset ι) (A : ι → Set E) :
    l.toExposed (∑ i ∈ s, A i) = ∑ i ∈ s, l.toExposed (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← singleton_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, toExposed_add, ih]

end OrderedRing

section LinearOrderedRing

variable {𝕜 E : Type*} [TopologicalSpace 𝕜] [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] (l : StrongDual 𝕜 E)

/-- **Exposed sets of a convex hull.** The maximizers of `l` on the convex hull of `A` are the
convex combinations of the maximizers of `l` on `A`. -/
theorem toExposed_convexHull (A : Set E) :
    l.toExposed (convexHull 𝕜 A) = convexHull 𝕜 (l.toExposed A) := by
  apply Subset.antisymm
  · -- The maximizers on the hull form an extreme subset of it, so a maximizer is a convex
    -- combination of points of `A` that are themselves maximizers on the hull.
    intro x hx
    have hext := (ContinuousLinearMap.toExposed.isExposed (l := l) (A := convexHull 𝕜 A)).isExtreme
    refine convexHull_mono ?_ (hext.convexHull_inter_subset subset_rfl ⟨hx.1, hx⟩)
    rintro y ⟨hyA, hy⟩
    exact ⟨hyA, fun z hz ↦ hy.2 z (subset_convexHull 𝕜 A hz)⟩
  · -- Every point of `A` lies below the common value of `l` on the maximizers.
    rcases (l.toExposed A).eq_empty_or_nonempty with he | ⟨a, ha, hamax⟩
    · simp [he]
    have hlin : IsLinearMap 𝕜 (l : E → 𝕜) := ⟨map_add l, map_smul l⟩
    have hhull : convexHull 𝕜 A ⊆ {y | l y ≤ l a} :=
      convexHull_min (fun y hy ↦ hamax y hy) (convex_halfSpace_le hlin _)
    have hface : convexHull 𝕜 (l.toExposed A) ⊆ {y | l y = l a} :=
      convexHull_min (fun y (hy : y ∈ l.toExposed A) ↦ le_antisymm (hamax y hy.1) (hy.2 a ha))
        (convex_hyperplane hlin _)
    intro x hx
    refine ⟨convexHull_mono (fun y (hy : y ∈ l.toExposed A) ↦ hy.1) hx, fun y hy ↦ ?_⟩
    rw [hface hx]
    exact hhull hy

end LinearOrderedRing

end ContinuousLinearMap
