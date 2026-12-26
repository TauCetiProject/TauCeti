/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk

/-!
# Compression into weakly equivalent subspaces

Let `B` be a subspace of `Y` whose inclusion is a weak homotopy equivalence. The relative homotopy
groups of `(Y, B)` then vanish, so by the compression lemma maps of disk pairs
`(Dⁿ, Sⁿ⁻¹) → (Y, B)`, and maps of relative CW complexes `(C, D) → (Y, B)`, are homotopic relative
to `Sⁿ⁻¹`, respectively `D`, to maps into `B`. Conversely the inclusion of `B` is a weak homotopy
equivalence as soon as maps of disk pairs are homotopic, through maps of pairs, to maps into `B`.
The disks and spheres are the closed unit balls and unit spheres of the sup norm on `Fin n → ℝ`,
which are the domains of the characteristic maps of `Topology.RelCWComplex`.

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopicRel_closedBall_range_subset`:
  compression of maps of disk pairs.
* `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopicRel_range_subset`: compression of maps of
  relative CW complexes.
* `ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith`: the converse, tested
  on disk pairs.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Lemma 4.6 and the compression criterion preceding Theorem 4.3.
-/

public section

open Metric Set Topology Topology.RelCWComplex TauCeti
open scoped unitInterval

universe u

namespace ContinuousMap

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y}

/-- **Compressing disks into a weakly equivalent subspace.** If the inclusion of `B` in `Y` is a
weak homotopy equivalence, every map from the closed unit ball of `Fin n → ℝ` to `Y` sending the
unit sphere into `B` is homotopic, relative to the sphere, to a map into `B`. -/
theorem IsWeakHomotopyEquivalence.exists_homotopicRel_closedBall_range_subset
    (hB : (subtypeVal B).IsWeakHomotopyEquivalence) {n : ℕ}
    (g : C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) :
    ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
      g.HomotopicRel g' {x | (x : Fin n → ℝ) ∈ sphere 0 1} ∧ range g' ⊆ B := by
  rcases n with _ | n
  · -- The ball is a point and the sphere is empty.
    have hempty : {x : closedBall (0 : Fin 0 → ℝ) 1 | (x : Fin 0 → ℝ) ∈ sphere 0 1} = ∅ := by
      simp [sphere_eq_empty_of_subsingleton]
    let x₀ : closedBall (0 : Fin 0 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨b, ⟨γ⟩⟩ := hB.exists_joined (g x₀)
    refine ⟨.const _ b, ?_, by rintro _ ⟨_, rfl⟩; exact b.property⟩
    rw [hempty, homotopicRel_empty]
    exact ⟨{ toFun q := γ.symm q.1
             map_zero_left x := by simp [Subsingleton.elim x x₀]
             map_one_left x := by simp }⟩
  · have h := (TopPair.isNConnected_map_iff (P := TopPair.ofSubset (X := TopCat.of Y) B)
      (n := n + 1)).1 (by rw [TopPair.ofSubset_map]; exact hB.isNConnected _)
    exact exists_homotopicRel_range_subset_of_subsingleton (Y := TopCat.of Y)
      (h.2 n n.lt_add_one) g hg

/-- **The compression lemma for a weakly equivalent subspace.** If the inclusion of `B` in `Y` is a
weak homotopy equivalence and `C` is a relative CW complex with base `D`, every map `C → Y` sending
`D` into `B` is homotopic, relative to `D`, to a map into `B`. -/
theorem IsWeakHomotopyEquivalence.exists_homotopicRel_range_subset
    (hB : (subtypeVal B).IsWeakHomotopyEquivalence)
    {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (f : C(C, Y)) (hf : MapsTo f {x : C | (x : X) ∈ D} B) :
    ∃ g : C(C, Y), f.HomotopicRel g {x : C | (x : X) ∈ D} ∧ range g ⊆ B :=
  TauCeti.exists_homotopicRel_range_subset
    (fun _ _ g hg ↦ hB.exists_homotopicRel_closedBall_range_subset g hg) f hf

/-- **Detecting weakly equivalent subspaces on disks.** The inclusion of `B` in `Y` is a weak
homotopy equivalence if every map from a closed unit ball to `Y` sending the unit sphere into `B` is
homotopic, through such maps, to a map into `B`. -/
theorem isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith
    (h : ∀ (n : ℕ) (g : C(closedBall (0 : Fin n → ℝ) 1, Y)),
      MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B →
        ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
          (g.HomotopicWith g' fun f ↦ MapsTo f {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) ∧
            range g' ⊆ B) :
    (subtypeVal B).IsWeakHomotopyEquivalence := by
  have h₀ (y : Y) : ∃ b : B, Joined (b : Y) y := by
    obtain ⟨g', ⟨H⟩, hg'⟩ := h 0 (.const _ y) fun x hx ↦ by
      simp [sphere_eq_empty_of_subsingleton] at hx
    let x : closedBall (0 : Fin 0 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨⟨g' x, hg' ⟨x, rfl⟩⟩, ⟨(H.toHomotopy.evalAt x).symm⟩⟩
  refine isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦ ?_
  have := (TopPair.isNConnected_map_iff (P := TopPair.ofSubset (X := TopCat.of Y) B)
    (n := n)).2 ⟨h₀, fun k _ b ↦ RelHomotopyGroup.subsingleton_iff.2 fun p ↦ ?_⟩
  · rwa [TopPair.ofSubset_map] at this
  -- Read the relative cube `p` on the ball, and compress it there.
  let e := closedBallHomeomorphProd k
  obtain ⟨g', hg, hg'⟩ := h (k + 1) (p.val.comp e.toContinuousMap) fun x hx ↦
    TopPair.range_ofSubset_map.subset <| RelGenLoop.mapsTo_prodBoundary p.property
      ((closedBallHomeomorphProd_mem_prodBoundary_iff x).2 hx)
  obtain ⟨q, ⟨H⟩, hq⟩ := hg.exists_homotopicRel_range_subset hg'
  refine ⟨q.comp e.symm.toContinuousMap, ⟨?_⟩, fun y ↦ ?_⟩
  · exact
      { toFun z := H (z.1, e.symm z.2)
        map_zero_left z := by simp
        map_one_left z := by simp
        prop' t z hz := by
          simpa using H.eq_fst t (x := e.symm z)
            ((closedBallHomeomorphProd_mem_prodBoundary_iff _).1 (by simpa [e] using hz)) }
  · rw [TopPair.range_ofSubset_map]
    exact hq ⟨_, rfl⟩

end ContinuousMap
