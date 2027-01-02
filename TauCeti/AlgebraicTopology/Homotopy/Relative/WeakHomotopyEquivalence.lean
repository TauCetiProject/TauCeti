/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk

/-!
# Compression into subspaces with connected inclusion

Let `B` be a subspace of `Y`. The inclusion of `B` is `N`-connected if and only if every map of disk
pairs `(Dⁿ, Sⁿ⁻¹) → (Y, B)` with `n ≤ N` is homotopic relative to `Sⁿ⁻¹` to a map into `B`. In that
case the compression lemma applies to all relative CW complexes `(C, D)` with cells of dimension at
most `N`: every map `(C, D) → (Y, B)` is homotopic relative to `D` to a map into `B`. For the
converse it is enough that maps of disk pairs are homotopic, through maps of pairs, to maps into
`B`.

The inclusion of `B` is a weak homotopy equivalence if and only if it is `N`-connected for every
`N`, so the same statements hold for weak homotopy equivalences, without the bounds on the
dimensions. The disks and spheres are the closed unit balls and unit spheres of the sup norm on
`Fin n → ℝ`, which are the domains of the characteristic maps of `Topology.RelCWComplex`.

## Main results

* `ContinuousMap.IsNConnected.exists_homotopicRel_closedBall_range_subset`,
  `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopicRel_closedBall_range_subset`:
  compression of maps of disk pairs.
* `ContinuousMap.IsNConnected.exists_homotopicRel_range_subset`,
  `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopicRel_range_subset`: compression of maps of
  relative CW complexes.
* `ContinuousMap.isNConnected_subtypeVal_of_forall_homotopicWith`,
  `ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith`: the converse, tested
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

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y} {N : ℕ}

/-- **Compressing disks into a subspace with `N`-connected inclusion.** If the inclusion of `B` in
`Y` is `N`-connected and `n ≤ N`, every map from the closed unit ball of `Fin n → ℝ` to `Y` sending
the unit sphere into `B` is homotopic, relative to the sphere, to a map into `B`. -/
theorem IsNConnected.exists_homotopicRel_closedBall_range_subset
    (hB : (subtypeVal B).IsNConnected N) {n : ℕ} (hn : n ≤ N)
    (g : C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) :
    ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
      g.HomotopicRel g' {x | (x : Fin n → ℝ) ∈ sphere 0 1} ∧ range g' ⊆ B :=
  have ⟨h₀, h⟩ := isNConnected_subtypeVal_iff.1 hB
  exists_homotopicRel_closedBall_range_subset_of_relHomotopyGroup (Y := TopCat.of Y)
    (fun _ ↦ h₀) (fun k hk ↦ h k (by lia)) g hg

/-- **Compressing disks into a weakly equivalent subspace.** If the inclusion of `B` in `Y` is a
weak homotopy equivalence, every map from the closed unit ball of `Fin n → ℝ` to `Y` sending the
unit sphere into `B` is homotopic, relative to the sphere, to a map into `B`. -/
theorem IsWeakHomotopyEquivalence.exists_homotopicRel_closedBall_range_subset
    (hB : (subtypeVal B).IsWeakHomotopyEquivalence) {n : ℕ}
    (g : C(closedBall (0 : Fin n → ℝ) 1, Y))
    (hg : MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) :
    ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
      g.HomotopicRel g' {x | (x : Fin n → ℝ) ∈ sphere 0 1} ∧ range g' ⊆ B :=
  (hB.isNConnected n).exists_homotopicRel_closedBall_range_subset le_rfl g hg

section RelCWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **The compression lemma for a subspace with `N`-connected inclusion.** If the inclusion of `B`
in `Y` is `N`-connected and `C` is a relative CW complex with base `D` and cells of dimension at
most `N`, every map `C → Y` sending `D` into `B` is homotopic, relative to `D`, to a map into
`B`. -/
theorem IsNConnected.exists_homotopicRel_range_subset (hB : (subtypeVal B).IsNConnected N)
    (hC : ∀ n, N < n → IsEmpty (cell C n)) (f : C(C, Y))
    (hf : MapsTo f {x : C | (x : X) ∈ D} B) :
    ∃ g : C(C, Y), f.HomotopicRel g {x : C | (x : X) ∈ D} ∧ range g ⊆ B :=
  have ⟨h₀, h⟩ := isNConnected_subtypeVal_iff.1 hB
  exists_homotopicRel_range_subset_of_relHomotopyGroup (Y := TopCat.of Y) (fun _ ↦ h₀)
    (fun n ⟨c⟩ ↦ h n (Nat.succ_le_iff.1 (not_lt.1 fun hn ↦ (hC _ hn).false c))) f hf

/-- **The compression lemma for a weakly equivalent subspace.** If the inclusion of `B` in `Y` is a
weak homotopy equivalence and `C` is a relative CW complex with base `D`, every map `C → Y` sending
`D` into `B` is homotopic, relative to `D`, to a map into `B`. -/
theorem IsWeakHomotopyEquivalence.exists_homotopicRel_range_subset
    (hB : (subtypeVal B).IsWeakHomotopyEquivalence) (f : C(C, Y))
    (hf : MapsTo f {x : C | (x : X) ∈ D} B) :
    ∃ g : C(C, Y), f.HomotopicRel g {x : C | (x : X) ∈ D} ∧ range g ⊆ B :=
  have h n := isNConnected_subtypeVal_iff.1 (hB.isNConnected n)
  exists_homotopicRel_range_subset_of_relHomotopyGroup (Y := TopCat.of Y) (fun _ ↦ (h 0).1)
    (fun n _ ↦ (h (n + 1)).2 n n.lt_add_one) f hf

end RelCWComplex

/-- **Detecting connected inclusions on disks.** The inclusion of `B` in `Y` is `N`-connected if,
for every `n ≤ N`, every map from the closed unit ball of `Fin n → ℝ` to `Y` sending the unit sphere
into `B` is homotopic, through such maps, to a map into `B`. -/
theorem isNConnected_subtypeVal_of_forall_homotopicWith
    (h : ∀ n ≤ N, ∀ g : C(closedBall (0 : Fin n → ℝ) 1, Y),
      MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B →
        ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
          (g.HomotopicWith g' fun f ↦ MapsTo f {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) ∧
            range g' ⊆ B) :
    (subtypeVal B).IsNConnected N := by
  refine isNConnected_subtypeVal_iff.2 ⟨fun y ↦ ?_, fun k hk b ↦
    RelHomotopyGroup.subsingleton_iff.2 fun p ↦ ?_⟩
  · obtain ⟨g', ⟨H⟩, hg'⟩ := h 0 N.zero_le (.const _ y) fun x hx ↦ by
      simp [sphere_eq_empty_of_subsingleton] at hx
    let x : closedBall (0 : Fin 0 → ℝ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨g' x, hg' ⟨x, rfl⟩, ⟨H.toHomotopy.evalAt x⟩⟩
  -- Read the relative cube `p` on the ball, and compress it there.
  let e := closedBallHomeomorphProd k
  obtain ⟨g', hg, hg'⟩ := h (k + 1) hk (p.val.comp e.toContinuousMap) fun x hx ↦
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

/-- **Detecting weakly equivalent subspaces on disks.** The inclusion of `B` in `Y` is a weak
homotopy equivalence if every map from a closed unit ball to `Y` sending the unit sphere into `B` is
homotopic, through such maps, to a map into `B`. -/
theorem isWeakHomotopyEquivalence_subtypeVal_of_forall_homotopicWith
    (h : ∀ (n : ℕ) (g : C(closedBall (0 : Fin n → ℝ) 1, Y)),
      MapsTo g {x | (x : Fin n → ℝ) ∈ sphere 0 1} B →
        ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, Y),
          (g.HomotopicWith g' fun f ↦ MapsTo f {x | (x : Fin n → ℝ) ∈ sphere 0 1} B) ∧
            range g' ⊆ B) :
    (subtypeVal B).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun _ ↦
    isNConnected_subtypeVal_of_forall_homotopicWith fun n _ ↦ h n

end ContinuousMap
