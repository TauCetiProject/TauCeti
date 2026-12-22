/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.FringeSubtree
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Examples: fringe subtrees of size-conditioned Bienaymé–Galton–Watson trees

Worked values for the fringe subtrees of plane trees and for Janson's identity
`MeasureTheory.Measure.lintegral_fringeCount`.

* The tree whose root has two children, the first with one child, has two leaves and one fringe
  subtree with two vertices. The toll functions `1` and `size` give the number of vertices and the
  total number of pairs of a vertex and one of its descendants (itself included).
* A tree `s` with exactly `n` vertices: the identity is the formula for the probability that the
  conditioned tree is `s`.
* Geometric offspring with parameter `½` and `n = 3`: the uniform tree with three vertices has
  `3 / 2` leaves on average.
* The hypothesis that `s` has at most `n` vertices is needed: for `n = 1` and the path with two
  vertices, the count is `0` but the right side of the identity, read with truncated subtraction,
  is `1 / 4`.
* Geometric offspring and `n = 2`: the depth-first word of the conditioned tree is `[1, 0]`, whereas
  two offspring numbers conditioned on adding up to `1` are equal to `(1, 0)` with probability
  `1 / 2` only. The identity compares the two through cyclic rotations.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1 (2013), §§4–5.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples.FringeSubtree

open PlaneTree

/-! ### A tree with four vertices -/

example : (leaf ()).fringeCount (node () [node () [leaf ()], leaf ()]) = 2 := by
  classical
  simp [leaf_def]

example : (node () [leaf ()]).fringeCount (node () [node () [leaf ()], leaf ()]) = 1 := by
  classical
  simp [leaf_def]

example : fringeSum (fun _ ↦ 1) (node () [node () [leaf ()], leaf ()]) = 4 := by
  simp

example : fringeSum size (node () [node () [leaf ()], leaf ()]) = 8 := by
  simp

/-! ### Fringe subtrees of the size of the tree -/

/-- When `s` has `n` vertices, the only fringe subtree of a tree with `n` vertices that can be `s`
is the tree itself, and Janson's identity is the formula for the probability of `s`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (s : PlaneTree Unit) :
    ν.sizeConditionedLaw s.size {s} =
      s.size * bgwLaw ν {s.toLocallyFinite} / ν.convolutionPower s.size {s.size - 1} := by
  classical
  have h : ∫⁻ t, s.fringeCount t ∂ν.sizeConditionedLaw s.size =
      ν.sizeConditionedLaw s.size {s} := by
    rw [← lintegral_indicator_one (MeasurableSet.singleton s)]
    refine lintegral_congr_ae ?_
    rw [sizeConditionedLaw_def]
    filter_upwards [ae_size_eq_simplyGeneratedLaw _ s.size] with t ht
    simp [fringeCount_of_size_le ht.le, Set.indicator_apply]
  rw [← h, lintegral_fringeCount ν le_rfl, Nat.sub_self, convolutionPower_zero, dirac_apply_of_mem
    (Set.mem_singleton 0), mul_one, ENNReal.mul_div_right_comm]

/-! ### Geometric offspring with parameter `½` -/

/-- The parameter `½` as a point of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The geometric law with parameter `½` has mass `2^(-k-1)` at `k`. -/
theorem geometricMeasure_half_singleton (k : ℕ) :
    geometricMeasure half {k} = 2⁻¹ ^ (k + 1) := by
  have h0 : half ≠ 0 := fun h ↦ by simpa [half] using congrArg Subtype.val h
  rw [geometricMeasure_singleton h0]
  have : (1 - (half : ℝ)) ^ k * (half : ℝ) = (2⁻¹ : ℝ) ^ (k + 1) := by
    simp only [half, pow_succ]
    norm_num
  rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The uniform plane tree with three vertices has `3 / 2` leaves on average: it is the path, with
one leaf, or the cherry, with two leaves, each with probability `½`. -/
example : ∫⁻ t, (leaf ()).fringeCount t ∂(geometricMeasure half).sizeConditionedLaw 3 = 3 / 2 := by
  have h2 : (geometricMeasure half).convolutionPower 2 {2} = 3 * 2⁻¹ ^ 4 := by
    simp only [convolutionPower_succ, convolutionPower_zero, dirac_zero_conv,
      conv_apply_singleton_nat, Finset.sum_range_succ, Finset.sum_range_zero,
      geometricMeasure_half_singleton]
    ring
  have h3 : (geometricMeasure half).convolutionPower 3 {2} = 3 * 2⁻¹ ^ 4 := by
    have h : (geometricMeasure half).convolutionPower 3 {2} = 3 * 2⁻¹ ^ 4 * (2 * 2⁻¹) := by
      simp only [convolutionPower_succ, convolutionPower_zero, dirac_zero_conv,
        conv_apply_singleton_nat, Finset.sum_range_succ, Finset.sum_range_zero,
        geometricMeasure_half_singleton]
      ring
    rw [h, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [lintegral_fringeCount _ (by simp), bgwLaw_singleton]
  simp only [size_leaf, degrees_leaf, List.map_cons, List.map_nil, List.prod_singleton,
    Nat.reduceSub, h2, h3, geometricMeasure_half_singleton]
  rw [ENNReal.mul_div_cancel_right (by simp) (by finiteness), zero_add, pow_one,
    div_eq_mul_inv, Nat.cast_ofNat]

/-- Without the hypothesis `s.size ≤ n` the identity fails: for `n = 1` and the path `s` with two
vertices, the expected count is `0`, while the right side is `1 / 4`. -/
example :
    ∫⁻ t, (node () [leaf ()]).fringeCount t ∂(geometricMeasure half).sizeConditionedLaw 1 = 0 ∧
      (1 : ℕ) * (geometricMeasure half).convolutionPower (1 - (node () [leaf ()]).size)
          {1 - (node () [leaf ()]).size} / (geometricMeasure half).convolutionPower 1 {1 - 1} *
        bgwLaw (geometricMeasure half) {(node () [leaf ()]).toLocallyFinite} = 1 / 4 := by
  constructor
  · rw [lintegral_eq_zero_iff measurable_from_top, sizeConditionedLaw_def]
    filter_upwards [ae_size_eq_simplyGeneratedLaw _ 1] with t ht
    simp [fringeCount_eq_zero_of_size_lt (s := node () [leaf ()]) (t := t) (by simp [ht])]
  · rw [bgwLaw_singleton, convolutionPower_one]
    simp only [size_node, leaf_def, degrees_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, PlaneForest.degrees_cons,
      PlaneForest.degrees_nil, List.append_nil, List.prod_cons, List.prod_nil, Nat.sub_self,
      Nat.reduceAdd, Nat.reduceSub, convolutionPower_zero, geometricMeasure_half_singleton,
      dirac_apply_of_mem (Set.mem_singleton 0), Nat.cast_one, mul_one, zero_add, pow_one]
    rw [mul_comm (2⁻¹ ^ 2), ← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), one_mul,
      ← ENNReal.inv_pow, one_div]
    norm_num

/-- The depth-first word of the conditioned tree with two vertices is `[1, 0]`. -/
example (ν : Measure ℕ) : ∀ᵐ t ∂ν.sizeConditionedLaw 2, t.degrees = [1, 0] := by
  rw [sizeConditionedLaw_def]
  filter_upwards [ae_size_eq_simplyGeneratedLaw _ 2] with t ht
  have hcode := t.isForestCode_degrees
  have hsum := t.sum_degrees_add_one
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (t.length_degrees.trans ht)
  rw [hab] at hcode hsum ⊢
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp at hcode
  · simp only [ht, List.sum_cons, List.sum_nil] at hsum
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
    rfl

/-- Two independent geometric numbers with parameter `½` conditioned on adding up to `1` are
`(1, 0)` with probability `½`: they do not have the law of the word of the conditioned tree. -/
example : (Measure.pi fun _ : Fin 2 ↦ geometricMeasure half)[|{x | ∑ i, x i + 1 = 2}] {![1, 0]} =
    2⁻¹ := by
  have hset : {x : Fin 2 → ℕ | ∑ i, x i + 1 = 2} = {![1, 0], ![0, 1]} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hne : (![1, 0] : Fin 2 → ℕ) ∉ ({![0, 1]} : Set (Fin 2 → ℕ)) := by
    simp [funext_iff]
  rw [cond_apply (Set.to_countable _).measurableSet, hset,
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)),
    Set.insert_eq, measure_union (Set.disjoint_singleton_left.2 hne)
      (measurableSet_singleton _),
    pi_singleton, pi_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    geometricMeasure_half_singleton]
  have h : (2⁻¹ : ℝ≥0∞) ^ (1 + 1) * 2⁻¹ ^ (0 + 1) + 2⁻¹ ^ (0 + 1) * 2⁻¹ ^ (1 + 1) =
      2⁻¹ ^ 2 * (2 * 2⁻¹) := by ring
  rw [h, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul, zero_add, pow_one]

end TauCeti.Examples.FringeSubtree
