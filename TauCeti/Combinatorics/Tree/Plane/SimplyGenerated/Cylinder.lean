/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.Combinatorics.Tree.Plane.SubtreesAtDepth

import TauCeti.Combinatorics.Tree.Plane.CylinderWeight

/-!
# Truncations of simply generated plane trees

Let `t` be a plane tree of height at most `h`, with `ℓ` vertices of depth less than `h`. This file
computes the probability that a simply generated tree with `ℓ + m` vertices has truncation `t` at
height `h`, multiplied by `m`: it is the total weight of the trees with this size and truncation,
`TauCeti.PlaneTree.mul_tsum_weight_truncate_eq`, divided by the partition function. No assumption
is made on the partition function. At `m = 0` the formula reads `0 = 0` and does not give the
probability.

## Main results

* `TauCeti.PlaneTree.mul_simplyGeneratedLaw_truncate_eq`: the probability that a simply generated
  tree with `ℓ + m` vertices has truncation `t`, multiplied by `m`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 14.9, p. 65.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.PlaneTree

/-- The cylinder probabilities of a simply generated tree (Janson, Lemma 14.9), for `t` of height
at most `h` with `ℓ` vertices of depth less than `h`. Both sides are multiplied by the number `m`
of vertices of depth at least `h`. -/
theorem mul_simplyGeneratedLaw_truncate_eq (w : ℕ → ℝ≥0∞) {t : PlaneTree Unit} {h : ℕ}
    (ht : t.height ≤ h) (m : ℕ) :
    (m : ℝ≥0∞) * simplyGeneratedLaw w ((t.degreesDepthLT h).length + m)
        {s | s.toLocallyFinite.truncate h = t} =
      t.generationSize h * (((t.degreesDepthLT h).map w).prod *
        ∑' x : {x : Fin m → ℕ // (∑ i, x i) + t.generationSize h = m}, ∏ i, w (x.val i)) /
          partitionFunction w ((t.degreesDepthLT h).length + m) := by
  rw [simplyGeneratedLaw_apply, ← mul_div_assoc, mul_tsum_weight_truncate_eq w ht]

end TauCeti.PlaneTree
