/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.ConvexCore.Basic
public import TauCeti.GameTheory.Cooperative.ExtremePoints
public import TauCeti.GameTheory.Cooperative.Shapley.Basic
public import TauCeti.GameTheory.Cooperative.Weber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convex-game core hull, extreme points, and Shapley value membership

For a normalized convex cooperative game (`v ∅ = 0` and `IsSubmodular (-v)`), the core is the
convex hull of the marginal vectors and its extreme points are precisely the marginal vectors.
Combined with the Shapley–Ichiishi characterization of convex games, equality between the core
and the Weber set (the convex hull of the marginal vectors) characterizes convexity among
normalized games.

Since the Shapley value of any set function lies in the Weber set
(`TauCeti.shapleyValue_mem_convexHull_range_marginalVector`), the Shapley value of a normalized
convex game lies in its core, witnessing nonemptiness of the core.

## Main statements

* `TauCeti.core_eq_convexHull_range_marginalVector`: for a normalized convex game, `core v`
  equals `convexHull ℝ (Set.range (marginalVector v))`.
* `TauCeti.isSubmodular_neg_iff_core_eq_convexHull_range_marginalVector`: a normalized set
  function is convex if and only if its core equals the convex hull of its marginal vectors.
* `TauCeti.extremePoints_core_eq_range_marginalVector`: for a normalized convex game, the extreme
  points of `core v` are exactly `Set.range (marginalVector v)`.
* `TauCeti.shapleyValue_mem_core`: for a normalized convex game, `shapleyValue v ∈ core v`.
* `TauCeti.core_nonempty_of_isSubmodular_neg`: every normalized convex game has a nonempty core.

## References

* L. S. Shapley, *Notes on n-person games VII: cores of convex games*, RAND RM-4571-PR (1965),
  Theorems 2, 3, and 4; published in *Internat. J. Game Theory* **1** (1971), 11–26.
* R. J. Weber, *Probabilistic values for games*, in *The Shapley Value* (1988), Chapter 7.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Shapley's core-hull theorem.** For a normalized convex game, the core is the convex hull of
its marginal vectors. -/
theorem core_eq_convexHull_range_marginalVector {v : Finset ι → ℝ} (hv : v ∅ = 0)
    (hc : IsSubmodular (-v)) :
    core v = convexHull ℝ (Set.range (marginalVector v)) := by
  refine Set.Subset.antisymm (core_subset_convexHull_range_marginalVector hv) ?_
  refine convexHull_min ?_ (convex_core v)
  rintro _ ⟨σ, rfl⟩
  exact marginalVector_mem_core_of_isSubmodular_neg hc hv σ

/-- A normalized set function is convex if and only if its core coincides with the Weber set,
the convex hull of its marginal vectors. -/
theorem isSubmodular_neg_iff_core_eq_convexHull_range_marginalVector {v : Finset ι → ℝ}
    (hv : v ∅ = 0) :
    IsSubmodular (-v) ↔ core v = convexHull ℝ (Set.range (marginalVector v)) := by
  refine ⟨core_eq_convexHull_range_marginalVector hv, fun heq ↦ ?_⟩
  rw [isSubmodular_neg_iff_forall_marginalVector_mem_core hv]
  intro σ
  rw [heq]
  exact subset_convexHull ℝ _ (Set.mem_range_self σ)

/-- **Shapley's extreme-point theorem.** The extreme points of the core of a normalized convex
game are precisely its marginal vectors. -/
theorem extremePoints_core_eq_range_marginalVector {v : Finset ι → ℝ} (hv : v ∅ = 0)
    (hc : IsSubmodular (-v)) :
    (core v).extremePoints ℝ = Set.range (marginalVector v) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [core_eq_convexHull_range_marginalVector hv hc]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨σ, rfl⟩
    exact (marginalVector_mem_extremePoints_core_iff v σ).mpr
      (marginalVector_mem_core_of_isSubmodular_neg hc hv σ)

/-- **Shapley's core-membership theorem.** The Shapley value of a normalized convex game belongs
to its core. -/
theorem shapleyValue_mem_core {v : Finset ι → ℝ} (hv : v ∅ = 0) (hc : IsSubmodular (-v)) :
    shapleyValue v ∈ core v := by
  rw [core_eq_convexHull_range_marginalVector hv hc]
  exact shapleyValue_mem_convexHull_range_marginalVector v

/-- Every normalized convex game has a nonempty core, witnessed by its Shapley value. -/
theorem core_nonempty_of_isSubmodular_neg {v : Finset ι → ℝ} (hv : v ∅ = 0)
    (hc : IsSubmodular (-v)) : (core v).Nonempty :=
  ⟨shapleyValue v, shapleyValue_mem_core hv hc⟩

/-! ### Examples and sharpness checks -/

-- For the squared-cardinality game on three players, the Shapley value `(3, 3, 3)` lies in the
-- core, which is the convex hull of the marginal vectors.
example :
    let v : Finset (Fin 3) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
    shapleyValue v ∈ core v ∧ core v = convexHull ℝ (Set.range (marginalVector v)) := by
  intro v
  have hv : v ∅ = 0 := by simp [v]
  have hc : IsSubmodular (-v) :=
    (isSubmodular_comp_card_iff (g := fun k ↦ -(k : ℝ) ^ 2)).mpr fun k _ ↦ by
      push_cast
      nlinarith
  exact ⟨shapleyValue_mem_core hv hc, core_eq_convexHull_range_marginalVector hv hc⟩

-- In the three-player glove game, the core is nonempty yet the Shapley value `(2/3, 1/6, 1/6)`
-- lies outside the core: a nonempty core does not suffice without convexity.
example :
    let v : Finset (Fin 3) → ℝ := fun S ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
    (core v).Nonempty ∧ shapleyValue v ∉ core v := by
  intro v
  refine ⟨⟨Pi.single 0 1, mem_core.mpr ⟨by simp [v], fun S ↦ ?_⟩⟩, fun hmem ↦ ?_⟩
  · simp only [v, Pi.single_apply, sum_ite_eq']
    split_ifs <;> simp_all
  · have h := apply_le_of_mem_core hmem 1
    have hp1 : (univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
    have hs1 : shapleyValue v 1 = 1 / 6 := by
      rw [shapleyValue_def, hp1]
      simp (disch := decide) only [sum_insert, sum_singleton]
      norm_num [v, Nat.shapleyWeight_def, Nat.factorial]
    have huniv : v univ = 1 := by simp [v]
    have hsdiff : v (univ \ {1}) = 1 := by simp [v]
    linarith

-- The constant game `1` on one player is convex yet has an empty core, so both core-hull
-- equality and Shapley core membership require `v ∅ = 0`.
example :
    let v : Finset (Fin 1) → ℝ := fun _ ↦ 1
    IsSubmodular (-v) ∧ shapleyValue v ∉ core v ∧
      core v ≠ convexHull ℝ (Set.range (marginalVector v)) := by
  intro v
  have hne : ∀ x : Fin 1 → ℝ, x ∉ core v := fun x hx ↦ by
    have h0 := le_sum_of_mem_core hx ∅
    norm_num [v] at h0
  refine ⟨isSubmodular_const (-1), hne _, fun heq ↦ ?_⟩
  have hmem : shapleyValue v ∈ convexHull ℝ (Set.range (marginalVector v)) :=
    shapleyValue_mem_convexHull_range_marginalVector v
  rw [← heq] at hmem
  exact hne _ hmem

end TauCeti
