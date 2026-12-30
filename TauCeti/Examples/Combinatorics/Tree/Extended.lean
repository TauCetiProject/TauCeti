/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Extended
public import TauCeti.Examples.Combinatorics.Tree.Plane.WeakConvergence

/-!
# Examples: plane trees with an infinite degree

The star with `r` leaves converges to the infinite star as `r` tends to infinity. The infinite star
lies outside the image of the locally finite trees. The point mass at a finite star gives
probability zero to infinite root degree, and the point mass at the infinite star gives it
probability one. For each natural number `k`, the event that the root has at least `k` children is
open and closed.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace TauCeti.Examples.Extended

/-- The infinite star: the root has infinitely many children, all of them leaves. -/
def infiniteStar : ExtendedTree := extendedPrune fun u ↦ if u = [] then ⊤ else 0

/-- The degrees of the infinite star: `⊤` at the root and `0` elsewhere. -/
theorem val_infiniteStar_apply (u : List ℕ) :
    infiniteStar.val u = if u = [] then ⊤ else 0 := by
  rw [infiniteStar, val_extendedPrune_apply]
  by_cases hu : u = []
  · subst hu
    simp
  · simp [hu]

/-- The degrees of the star with `r` leaves, as an extended tree: `r` at the root and `0`
elsewhere. -/
theorem val_extendLocal_star_apply (r : ℕ) (u : List ℕ) :
    (extendLocal (LocalConvergence.star r).toLocallyFinite).val u =
      if u = [] then (r : ℕ∞) else 0 := by
  have hstar : LocalConvergence.star r = (LocalConvergence.regular r).truncate 1 := by
    rw [LocalConvergence.star_eq]
    exact (LocallyFiniteTree.truncate_one_eq_iff.mpr (by simp [LocalConvergence.regular_eq])).symm
  rw [val_extendLocal_apply, PlaneTree.val_toLocallyFinite, hstar,
    LocallyFiniteTree.degreeAt_truncate]
  cases u <;> simp [LocalConvergence.regular_eq]

/-- The stars converge to the infinite star as the number of leaves tends to infinity. -/
theorem tendsto_extendLocal_star :
    Tendsto (fun r ↦ extendLocal (LocalConvergence.star r).toLocallyFinite) atTop
      (𝓝 infiniteStar) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro u
  by_cases hu : u = []
  · subst hu
    have hfun : (fun r : ℕ ↦ (extendLocal (LocalConvergence.star r).toLocallyFinite).val []) =
        fun r : ℕ ↦ (r : ℕ∞) := funext fun r ↦ by
      rw [val_extendLocal_star_apply, ite_eq_left rfl]
    rw [hfun, val_infiniteStar_apply, ite_eq_left rfl]
    exact ENat.tendsto_natCast_nhds_top
  · have hfun : (fun r : ℕ ↦ (extendLocal (LocalConvergence.star r).toLocallyFinite).val u) =
        fun _ : ℕ ↦ 0 := funext fun r ↦ by
      rw [val_extendLocal_star_apply, ite_eq_right hu]
    rw [hfun, val_infiniteStar_apply, ite_eq_right hu]
    exact tendsto_const_nhds

-- The infinite star is not locally finite.
example : infiniteStar ∉ range extendLocal := by
  intro h
  rw [range_extendLocal] at h
  exact (h []) (by rw [val_infiniteStar_apply]; simp)

-- For finite `k`, having at least `k` children at the root is an open and closed condition.
example (k : ℕ) : IsClopen {T : ExtendedTree | (k : ℕ∞) ≤ T.val []} :=
  (ENat.isClopen_Ici (ENat.natCast_ne_top k)).preimage
    (f := fun T : ExtendedTree ↦ T.val []) (ExtendedTree.continuous_val_apply (u := []))

-- The root of a finite star almost surely has finite degree.
example (r : ℕ) :
    Measure.dirac (extendLocal (LocalConvergence.star r).toLocallyFinite)
      {T | T.val [] = ⊤} = 0 := by
  rw [Measure.dirac_apply]
  simp

-- In the limit it almost surely has infinite degree.
example : Measure.dirac infiniteStar {T | T.val [] = ⊤} = 1 := by
  exact Measure.dirac_apply_of_mem (by simp [val_infiniteStar_apply])

-- The σ-algebra on extended trees is the Borel σ-algebra.
example : BorelSpace ExtendedTree := inferInstance

end TauCeti.Examples.Extended
