/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.Combinatorics.Tree.Plane.SubtreesAtDepth

/-!
# The total weight of the plane trees with a given truncation

Let `t` be a plane tree of height at most `h`, with `ℓ` vertices of depth less than `h` and `r`
vertices of depth `h`. Cutting a tree with truncation `t` and `ℓ + m` vertices at depth `h` leaves a
forest of `r` trees with `m` vertices, and every such forest occurs exactly once. So the total
product weight of these trees is the weight of the `ℓ` vertices times the total weight of the
forests, which Kemperman's formula expresses as a sum over words of length `m`. Dividing by the
partition function gives the probability that a simply generated tree has truncation `t`.

## Main results

* `TauCeti.PlaneTree.tsum_weight_truncate_eq`: the total weight as a sum over forests.
* `TauCeti.PlaneTree.mul_tsum_weight_truncate_eq`: the total weight, multiplied by `m`, as a sum
  over words.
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
  have hbij := bijOn_subtreesAtDepth ht
  -- The trees with truncation `t` and `ℓ + m` vertices correspond to the forests of size `m`.
  let e : {s : {s : PlaneTree Unit // s.size = (t.degreesDepthLT h).length + m} //
      s.val.toLocallyFinite.truncate h = t} ≃
        {f : PlaneForest Unit // f.length = t.generationSize h ∧ f.size = m} :=
    Equiv.ofBijective (fun s ↦ ⟨s.val.val.subtreesAtDepth h, hbij.mapsTo s.property, by
        have := hsize _ s.property
        have := s.val.property
        omega⟩)
      ⟨fun s s' hss ↦ Subtype.ext (Subtype.ext
          (hbij.injOn s.property s'.property (congrArg Subtype.val hss))),
        fun f ↦ by
          obtain ⟨s, hs, hsf⟩ := hbij.surjOn f.property.1
          have := hsize s hs
          simp only at hsf
          exact ⟨⟨⟨s, by rw [← this, hsf, f.property.2]⟩, hs⟩, Subtype.ext hsf⟩⟩
  -- Read the indicator on the trees of the given size, so that the sum runs over the domain of `e`.
  have hind (s : {s : PlaneTree Unit // s.size = (t.degreesDepthLT h).length + m}) :
      {s | s.toLocallyFinite.truncate h = t}.indicator (weight w) s.val =
        {s : {s : PlaneTree Unit // s.size = (t.degreesDepthLT h).length + m} |
          s.val.toLocallyFinite.truncate h = t}.indicator (fun s ↦ s.val.weight w) s := by
    classical simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← ENNReal.tsum_mul_left, ← e.tsum_eq, tsum_congr hind, ← tsum_subtype]
  refine tsum_congr fun s ↦ ?_
  have he : e s = ⟨s.val.val.subtreesAtDepth h, _⟩ := Equiv.ofBijective_apply _ _ s
  rw [he]
  exact hweight _ s.property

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
