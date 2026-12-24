/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Combinatorics.Tree.Plane.DyckWord
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.HasLaw

/-!
# The simple random walk and the contours of plane trees

Condition the simple random walk to be at `-1` for the first time at time `2 * n + 1`, that is, to
be nonnegative before this time and at `-1` at this time. Its positions at the times `0, …, 2 * n`
are then distributed as the contour of a uniform plane tree with `n + 1` vertices. The reason is
that all sequences of `2 * n + 1` signs have the same probability, and that the sequences
whose walk is at `-1` for the first time at the end are the steps of the contours of these trees,
followed by a last step `-1` (`TauCeti.PlaneTree.bijOn_sum_image_contour`).

The uniform plane tree with `n + 1` vertices is the Bienaymé–Galton–Watson tree with geometric
offspring of any parameter `0 < p < 1` conditioned to have `n + 1` vertices
(`TauCeti.Probability.sizeConditionedLaw_geometric_eq_uniformOn`). So the limits in law of the
contour functions of these conditioned trees can be computed on the conditioned walk.

## Main results

* `TauCeti.Probability.IsSimpleRandomWalk.hasLaw_partialSum_cond_firstPassage`: the conditioned walk
  has the law of the contour of the uniform tree.
* `TauCeti.Probability.IsSimpleRandomWalk.hasLaw_interpolate_partialSum_cond_firstPassage`: the
  conditioned walk, interpolated on `[0, 1]`, has the law of the contour function of the uniform
  tree.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Mathematics
  Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, proof of Theorem 2.10, p. 12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- **The contour of a uniform plane tree is a conditioned simple random walk.** Given that the
simple random walk is at `-1` for the first time at time `2 * n + 1`, its positions at the times
`0, …, 2 * n` have the law of the contour of a uniform plane tree with `n + 1` vertices. The
conditioning event asks for a walk that is nonnegative before the time `2 * n + 1`; since its steps
are almost surely `1` or `-1`, this means that it has not been at `-1`. -/
theorem IsSimpleRandomWalk.hasLaw_partialSum_cond_firstPassage (h : IsSimpleRandomWalk P ξ)
    (n : ℕ) :
    HasLaw (fun ω (j : Fin (2 * n + 1)) ↦ partialSum ξ j ω)
      ((uniformOn {t : PlaneTree Unit | t.size = n + 1}).map fun t j ↦ (t.contour.getD j 0 : ℤ))
      (P[|{ω | (∀ j < 2 * n + 1, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (2 * n + 1) ω = -1}]) := by
  -- The event is the event `s` for the vector of the first `2 * n + 1` steps.
  set s : Set (Fin (2 * n + 1) → ℤ) :=
    {v | (∀ k < 2 * n + 1, 0 ≤ ∑ i with i.val < k, v i) ∧ ∑ i, v i = -1}
  have hevent : (fun ω (i : Fin (2 * n + 1)) ↦ ξ i ω) ⁻¹' s =
      {ω | (∀ j < 2 * n + 1, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (2 * n + 1) ω = -1} := by
    ext ω
    have hend : partialSum ξ (2 * n + 1) ω = ∑ i : Fin (2 * n + 1), ξ i ω := by
      rw [partialSum_apply, Fin.sum_univ_eq_sum_range (ξ · ω)]
    refine and_congr (forall₂_congr fun k hk ↦ ?_) (by rw [hend])
    rw [partialSum_eq_sum_fin ξ hk.le]
  have hfin : {v : Fin (2 * n + 1) → ℤ | ∀ i, IsUnit (v i)}.Finite := by
    simpa [Int.isUnit_iff] using
      Set.Finite.pi' fun _ : Fin (2 * n + 1) ↦ Set.toFinite ({1, -1} : Set ℤ)
  -- So given this event the vector of steps is uniform on the sign vectors in `s`.
  have hsteps := h.hasLaw_steps_fin (2 * n + 1)
  rw [pi_signLaw_eq_uniformOn] at hsteps
  replace hsteps := hsteps.cond (s := s) .of_discrete
  rw [hevent, hfin.cond_uniformOn, ← Set.ofPred_and] at hsteps
  -- The walks of these vectors are the contours of the trees, and both maps are injective.
  have hinj : Set.InjOn (fun (t : PlaneTree Unit) (j : Fin (2 * n + 1)) ↦ (t.contour.getD j 0 : ℤ))
      {t | t.size = n + 1} := fun t (ht : t.size = n + 1) u hu htu ↦
    PlaneTree.eq_of_contour_getD_eq (ht.trans hu.symm) fun k hk ↦
      Nat.cast_injective (congrFun htu ⟨k, by omega⟩)
  have hlaw := (hasLaw_map (X := fun (v : Fin (2 * n + 1) → ℤ) (j : Fin (2 * n + 1)) ↦
    ∑ i with i.val < j.val, v i) Measurable.of_discrete.aemeasurable).comp hsteps
  rw [(PlaneTree.bijOn_sum_image_contour (α := Unit) n).map_uniformOn,
    ← hinj.bijOn_image.map_uniformOn] at hlaw
  exact hlaw.congr (.of_forall fun ω ↦ funext fun j ↦ partialSum_eq_sum_fin ξ j.isLt.le ω)

/-- **The contour function of a uniform plane tree is an interpolated conditioned walk.** Given that
the simple random walk is nonnegative before the time `2 * n + 1` and at `-1` at this time, its
positions at the times `0, …, 2 * n`, interpolated on `[0, 1]` at speed `2 * n`, have the law on
`C([0, 1])` of the contour function of a uniform plane tree with `n + 1` vertices. For `n = 0` both
are the constant function `0`. -/
theorem IsSimpleRandomWalk.hasLaw_interpolate_partialSum_cond_firstPassage
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (fun ω ↦ interpolate (2 * n) fun k ↦ ((partialSum ξ k ω : ℤ) : ℝ))
      ((uniformOn {t : PlaneTree Unit | t.size = n + 1}).map PlaneTree.contourFunction)
      (P[|{ω | (∀ j < 2 * n + 1, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (2 * n + 1) ω = -1}]) := by
  -- The interpolation, as a function of the positions at the times `0, …, 2 * n`.
  set Φ : (Fin (2 * n + 1) → ℤ) → C(I, ℝ) :=
    fun f ↦ interpolate (2 * n) fun k ↦ (f (.ofNat _ k) : ℝ)
  have hΦ (f : ℕ → ℤ) : Φ (fun j ↦ f j) = interpolate (2 * n) fun k ↦ (f k : ℝ) :=
    interpolate_congr fun k hk ↦ by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
  have hlaw := (hasLaw_map (P := (uniformOn {t : PlaneTree Unit | t.size = n + 1}).map
      fun t (j : Fin (2 * n + 1)) ↦ (t.contour.getD j 0 : ℤ)) (X := Φ)
    Measurable.of_discrete.aemeasurable).comp (h.hasLaw_partialSum_cond_firstPassage n)
  rw [Measure.map_map .of_discrete .of_discrete] at hlaw
  have hmap : (uniformOn {t : PlaneTree Unit | t.size = n + 1}).map
        (Φ ∘ fun t (j : Fin (2 * n + 1)) ↦ (t.contour.getD j 0 : ℤ)) =
      (uniformOn {t : PlaneTree Unit | t.size = n + 1}).map PlaneTree.contourFunction := by
    refine Measure.map_congr ?_
    filter_upwards [ae_cond_mem (μ := Measure.count) (s := {t : PlaneTree Unit | t.size = n + 1})
      .of_discrete] with t (ht : t.size = n + 1)
    have hsize : t.size - 1 = n := by rw [ht, Nat.add_sub_cancel]
    rw [Function.comp_apply, hΦ fun k ↦ t.contour.getD k 0,
      PlaneTree.contourFunction_eq_interpolate, hsize]
    simp only [Int.cast_natCast]
  rw [hmap] at hlaw
  exact hlaw.congr (.of_forall fun ω ↦ (hΦ (partialSum ξ · ω)).symm)

end TauCeti.Probability
