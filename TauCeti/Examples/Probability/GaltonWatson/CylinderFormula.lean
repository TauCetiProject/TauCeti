/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Cylinder
public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree.Basic
public import TauCeti.Probability.GaltonWatson.CylinderFormula
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.CentralBinomial
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.StarsAndBars
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: truncations of size-conditioned trees

Worked cases of the cylinder formula `MeasureTheory.Measure.sizeConditionedLaw_truncate_eq`.

* The uniform plane tree with `m + 1` vertices has root degree `k` with probability
  `(k / m) C(2m - k - 1, m - k) / catalan m` for `0 < m` and `k ≤ m`, which converges to
  `k 2^(-k-1)`, the size-biased geometric law of parameter `½`. The probability is `0` for `k > m`,
  and at `m = 0` the only tree is the leaf.
* For the offspring law `½ δ₀ + ½ δ₂`, three vertices, height `1` and the one-vertex tree `t`, no
  vertex of `t` has depth `1` and the cylinder has probability `0`. The number of vertices of `t`
  at depth `1` is `D + 1 - ℓ` for `ℓ = 1` vertex of depth `0` with `D = 0` children in total;
  computed as `D - ℓ + 1` with truncated subtraction, it would be `1` and the formula would give
  the value `1`.
* For the offspring law `δ₁`, no finite tree has positive weight and every size-conditioned law is
  zero.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Example 9.1, p. 26, and Lemma 14.9, p. 65.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace TauCeti.Examples.CylinderFormula

open TauCeti.PlaneTree

/-! ### The root degree of a uniform plane tree -/

section RootDegree

/-- The uniform plane tree with `m + 1` vertices, the simply generated tree for the constant weight
one, has root degree `k` with probability `(k / m) C(2m - k - 1, m - k) / catalan m` for `0 < m` and
`k ≤ m`. The identity is multiplied by `m`; at `m = 0` it reads `0 = 0` and does not give the
probability, which is `1` for `k = 0`. -/
theorem mul_simplyGeneratedLaw_one_setOf_length_children_eq {k m : ℕ} (hk : k ≤ m) :
    (m : ℝ≥0∞) * simplyGeneratedLaw (fun _ ↦ 1) (1 + m) {s | s.children.length = k} =
      k * ((2 * m - k - 1).choose (m - k) : ℕ) / (catalan m : ℕ) := by
  have hcount : ENat.card {x : Fin m → ℕ // (∑ i, x i) + k = m} =
      ((2 * m - k - 1).choose (m - k) : ℕ) := by
    have h₁ := List.card_length_sum_eq_choose m (m - k)
    rw [Nat.card_congr (List.lengthSumEquivFinSum m (m - k)),
      show m + (m - k) - 1 = 2 * m - k - 1 by omega] at h₁
    have : Finite {x : Fin m → ℕ // ∑ i, x i = m - k} :=
      Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin m) (m - k))
    rw [← h₁, ← ENat.card_eq_coe_natCard]
    exact ENat.card_congr (Equiv.subtypeEquivRight fun x ↦ by omega)
  -- The tree `t` consists of a root with `k` children, and fixes the root degree at height `1`.
  let t : PlaneTree Unit := node () (List.replicate k (leaf ()))
  have hroot : t.toLocallyFinite.rootDegree = k := by simp [t]
  have htrunc : t.toLocallyFinite.truncate 1 = t := LocallyFiniteTree.truncate_one_eq_iff.2 hroot
  have hheight : t.height ≤ 1 :=
    (congrArg height htrunc).symm.trans_le (LocallyFiniteTree.height_truncate_le 1 _)
  have hset : {s : PlaneTree Unit | s.toLocallyFinite.truncate 1 = t} =
      {s | s.children.length = k} := by
    ext s
    simp [t, LocallyFiniteTree.truncate_one_eq_iff]
  have hdegrees : t.degreesDepthLT 1 = [k] := by simp [t]
  have hgen : t.generationSize 1 = k := by simp [t]
  have hsum : ∑' _ : {x : Fin m → ℕ // (∑ i, x i) + k = m}, (1 : ℝ≥0∞) =
      ((2 * m - k - 1).choose (m - k) : ℕ) := by
    rw [ENNReal.tsum_one, hcount, ENat.toENNReal_coe]
  have h := mul_simplyGeneratedLaw_truncate_eq (fun _ ↦ 1) hheight m
  rw [hset, hdegrees, hgen, List.length_singleton, partitionFunction_one (by omega),
    Nat.add_sub_cancel_left] at h
  simpa only [List.map_singleton, List.prod_singleton, Finset.prod_const_one, one_mul,
    hsum] using h

/-- The root degree of the uniform plane tree converges in law to the size-biased geometric law
`k ↦ k 2^(-k-1)` (Janson, (9.4)), which is the law of the root degree of Kesten's tree for
geometric offspring of parameter `½`. -/
theorem tendsto_simplyGeneratedLaw_one_setOf_length_children_eq (k : ℕ) :
    Tendsto (fun m : ℕ ↦ simplyGeneratedLaw (fun _ ↦ 1) (1 + m) {s | s.children.length = k}) atTop
      (𝓝 (ENNReal.ofReal (k * (1 / 2) ^ (k + 1)))) := by
  have hlim : Tendsto (fun m : ℕ ↦ (k : ℝ) * ((1 + 1 / m) *
      (((2 * m - k - 1).choose (m - k) : ℝ) / m.centralBinom))) atTop
      (𝓝 (k * ((1 + 0) * (1 / 2) ^ (k + 1)))) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)).mul
      (tendsto_choose_div_centralBinom k)).const_mul _
  rw [add_zero, one_mul] at hlim
  refine (ENNReal.tendsto_ofReal hlim).congr' ((eventually_ge_atTop (k + 1)).mono fun m hm ↦ ?_)
  have hm₀ : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm₁ : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hcat : (0 : ℝ) < catalan m := Nat.cast_pos.2 (Nat.catalan_pos m)
  have hbinom : (m.centralBinom : ℝ) = (m + 1) * catalan m := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom m).symm
  rw [← ENNReal.mul_right_inj hm₀ (ENNReal.natCast_ne_top m),
    mul_simplyGeneratedLaw_one_setOf_length_children_eq (by omega)]
  simp only [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hcat, hbinom]
  congr 1
  field_simp

end RootDegree

/-! ### Binary offspring and a cylinder without vertices at its last level -/

section Binary

open GaltonWatsonConditionedTree

/-- For the offspring law `½ δ₀ + ½ δ₂`, the tree conditioned to have three vertices is not
the one-vertex tree: its truncation at height `1` is `leaf` with probability `0`, as the cylinder
formula gives, since `leaf` has no vertex at depth `1`. -/
example : binary.sizeConditionedLaw 3 {s | s.toLocallyFinite.truncate 1 = leaf ()} = 0 := by
  rw [Measure.sizeConditionedLaw_truncate_eq _ (by simp) (by simp)]
  simp [leaf_def]

/-- In the same case, `r n / (n - ℓ)` with `r = D - ℓ + 1` in truncated subtraction, for `ℓ = 1`
vertex of depth `0` with `D = 0` children, would give the value `1` instead of `0`. -/
example :
    ((0 - 1 + 1 : ℕ) : ℝ≥0∞) * ((3 : ℕ) / (3 - 1 : ℕ)) *
      (Measure.infinitePi fun _ : ℕ ↦ binary)[|{x : ℕ → ℕ |
        ∑ i ∈ Finset.range 3, x i + 1 = 3}] (PiNat.wordCylinder [0]) = 1 := by
  -- Two offspring numbers add up to `2` with probability `1/2`, and three with probability `3/8`.
  have h₂ : Measure.infinitePi (fun _ : ℕ ↦ binary) {x | ∑ i ∈ Finset.range 2, x i + 1 = 3} =
      2⁻¹ := by
    let e : {x : Fin 2 → ℕ // (∑ i, x i) + 1 = 3} ≃
        {x // x ∈ Finset.Nat.antidiagonalTuple 2 2} :=
      Equiv.subtypeEquivRight fun x ↦ by rw [Finset.Nat.mem_antidiagonalTuple]; omega
    have hsum := e.tsum_eq fun x ↦ ∏ i, binary {x.val i}
    simp only [e, Equiv.subtypeEquivRight_apply] at hsum
    rw [Measure.infinitePi_setOf_sum_range_add_eq, hsum,
      Finset.tsum_subtype _ fun x : Fin 2 → ℕ ↦ ∏ i, binary {x i},
      show Finset.Nat.antidiagonalTuple 2 2 = {![0, 2], ![1, 1], ![2, 0]} by decide]
    calc
      _ = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ := by simp [unitInterval.toNNReal_half]
      _ = 2⁻¹ := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have h₃ : Measure.infinitePi (fun _ : ℕ ↦ binary) {x | ∑ i ∈ Finset.range 3, x i + 1 = 3} =
      (3 : ℕ) * (2⁻¹ * 2⁻¹ * 2⁻¹) := by
    rw [Measure.infinitePi_setOf_sum_range_add_eq,
      ← mul_partitionFunction_eq_tsum_prod fun k ↦ binary {k}, ← Measure.bgwLaw_vertexCount,
      bgwLaw_binary_vertexCount_three]
  have hinter := Measure.infinitePi_wordCylinder_inter_setOf_sum_range_add_eq binary [0] 2 1 3
  rw [List.sum_singleton, zero_add, h₂] at hinter
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.prod_singleton,
    Nat.reduceAdd] at hinter
  rw [cond_apply (measurableSet_eq_fun (by fun_prop) measurable_const), h₃, Set.inter_comm, hinter,
    ← ENNReal.toReal_eq_one_iff]
  norm_num

end Binary

/-! ### One child at every vertex -/

/-- For the offspring law `δ₁` every size-conditioned law is zero: a finite plane tree has a leaf,
which has weight `0`. -/
example (n : ℕ) : (Measure.dirac 1 : Measure ℕ).sizeConditionedLaw n = 0 := by
  rw [Measure.sizeConditionedLaw_def, simplyGeneratedLaw_eq_zero_iff]
  left
  exact partitionFunction_eq_zero_of_apply_zero_eq_zero (by simp) n

end TauCeti.Examples.CylinderFormula
