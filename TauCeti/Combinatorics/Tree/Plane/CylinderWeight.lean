/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SubtreesAtDepth
public import TauCeti.Combinatorics.Tree.Plane.Weight

/-!
# The total weight of the plane trees with a given truncation

Let `t` be a plane tree of height at most `h`, with `ℓ` vertices of depth less than `h` and `r`
vertices of depth `h`. Cutting an unlabelled plane tree with truncation `t` and `ℓ + m` vertices at
depth `h` leaves a forest of `r` trees with `m` vertices, and every such forest occurs exactly once,
because `t` has height at most `h` and truncating an unlabelled tree loses no labels. So the total
product weight of these trees is the weight of the `ℓ` vertices times the total weight of the
forests, which Kemperman's formula expresses as a sum over words of length `m`.

## Main results

* `TauCeti.PlaneTree.tsum_weight_truncate_eq`: the total weight as a sum over forests.
* `TauCeti.PlaneTree.mul_tsum_weight_truncate_eq`: the total weight, multiplied by `m`, as a sum
  over words.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 14.9, p. 65.
-/

public section

open scoped ENNReal

namespace TauCeti.PlaneTree

/-- Let `t` be a plane tree of height at most `h`, with `ℓ` vertices of depth less than `h`. The
total weight of the plane trees with `ℓ + m` vertices whose truncation at height `h` is `t` is the
product of the weights of these `ℓ` vertices times the total weight of the forests of
`t.generationSize h` trees with `m` vertices. -/
theorem tsum_weight_truncate_eq (w : ℕ → ℝ≥0∞) {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h)
    (m : ℕ) :
    ∑' s : {s : PlaneTree Unit // s.size = (t.degreesDepthLT h).length + m},
        {s | s.toLocallyFinite.truncate h = t}.indicator (weight w) s.val =
      ((t.degreesDepthLT h).map w).prod *
        ∑' f : {f : PlaneForest Unit // f.length = t.generationSize h ∧ f.size = m},
          (f.val.degrees.map w).prod := by
  have hsize (s : PlaneTree Unit) (hs : s.toLocallyFinite.truncate h = t) :
      (t.degreesDepthLT h).length + PlaneForest.size (s.subtreesAtDepth h) = s.size := by
    rw [← hs, degreesDepthLT_truncate, length_degreesDepthLT_add_size]
  have hweight (s : PlaneTree Unit) (hs : s.toLocallyFinite.truncate h = t) :
      s.weight w = ((t.degreesDepthLT h).map w).prod *
        ((PlaneForest.degrees (s.subtreesAtDepth h)).map w).prod := by
    rw [← hs, degreesDepthLT_truncate, weight_def, ← List.prod_append, ← List.map_append]
    exact ((s.degrees_perm_degreesDepthLT_append h).map w).prod_eq
  -- The trees with truncation `t` and `ℓ + m` vertices correspond to the forests of size `m`.
  have hbij : Set.BijOn (fun s : PlaneTree Unit ↦ s.subtreesAtDepth h)
      ({s | s.size = (t.degreesDepthLT h).length + m} ∩ {s | s.toLocallyFinite.truncate h = t})
      {f | f.length = t.generationSize h ∧ f.size = m} := by
    have hcut := bijOn_subtreesAtDepth ht
    convert hcut.subset_right (r := {f | f.length = t.generationSize h ∧ f.size = m})
      fun f hf ↦ hf.1 using 1
    ext s
    rw [Set.inter_comm]
    refine and_congr_right fun hs ↦ ?_
    have hlen := hcut.mapsTo hs
    have := hsize s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hlen ⊢
    omega
  calc
    _ = ∑' s : ↥({s : PlaneTree Unit | s.size = (t.degreesDepthLT h).length + m} ∩
        {s | s.toLocallyFinite.truncate h = t}), s.val.weight w := by
      rw [tsum_subtype _ (weight w), ← Set.indicator_indicator]
      exact tsum_subtype {s : PlaneTree Unit | s.size = (t.degreesDepthLT h).length + m} _
    _ = ((t.degreesDepthLT h).map w).prod *
        ∑' s : ↥({s : PlaneTree Unit | s.size = (t.degreesDepthLT h).length + m} ∩
          {s | s.toLocallyFinite.truncate h = t}),
            ((PlaneForest.degrees (s.val.subtreesAtDepth h)).map w).prod := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun s ↦ hweight _ s.property.2
    _ = _ := by
      rw [← tsum_image (fun f ↦ ((PlaneForest.degrees f).map w).prod) hbij.injOn, hbij.image_eq]
      -- The elements of the set of these forests are the forests with its defining property.
      rfl

/-- **Janson's cylinder formula for weights.** Let `t` be a plane tree of height at most `h`, and
let `ℓ` be the number of its vertices of depth less than `h`. The total weight of the plane trees
with `ℓ + m` vertices whose truncation at height `h` is `t`, multiplied by `m`, is
`t.generationSize h` times the weight of the vertices of `t` of depth less than `h` times the total
weight of the words `x` of length `m` with `(∑ i, x i) + t.generationSize h = m`. -/
theorem mul_tsum_weight_truncate_eq (w : ℕ → ℝ≥0∞) {t : PlaneTree Unit} {h : ℕ}
    (ht : t.height ≤ h) (m : ℕ) :
    (m : ℝ≥0∞) * ∑' s : {s : PlaneTree Unit // s.size = (t.degreesDepthLT h).length + m},
        {s | s.toLocallyFinite.truncate h = t}.indicator (weight w) s.val =
      t.generationSize h * (((t.degreesDepthLT h).map w).prod *
        ∑' x : {x : Fin m → ℕ // (∑ i, x i) + t.generationSize h = m}, ∏ i, w (x.val i)) := by
  rw [tsum_weight_truncate_eq w ht, mul_left_comm,
    PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod, mul_left_comm]

end TauCeti.PlaneTree
