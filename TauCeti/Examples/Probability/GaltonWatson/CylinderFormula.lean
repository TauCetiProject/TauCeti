/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.CylinderWeight
public import TauCeti.Probability.GaltonWatson.CylinderFormula
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.StarsAndBars
import TauCeti.Probability.ProductMeasure

/-!
# Examples: truncations of size-conditioned trees

Worked cases of the cylinder formula `MeasureTheory.Measure.sizeConditionedLaw_truncate_eq`.

* The uniform plane tree with `m + 1` vertices has root degree `k` with probability
  `(k / m) C(2m - k - 1, m - k) / catalan m`, which converges to `k 2^(-k-1)`, the size-biased
  geometric law of parameter `½`.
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

/-- The truncation at height `1` of a plane tree is the root with as many leaves as the root has
children. -/
theorem truncate_one_eq_iff {s : PlaneTree Unit} {k : ℕ} :
    s.toLocallyFinite.truncate 1 = node () (List.replicate k (leaf ())) ↔
      s.children.length = k := by
  obtain ⟨⟨⟩, ts⟩ := s
  simp [List.eq_replicate_iff]

/-- The uniform plane tree with `m + 1` vertices, the simply generated tree for the constant weight
one, has root degree `k` with probability `(k / m) C(2m - k - 1, m - k) / catalan m`. -/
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
  have h := mul_simplyGeneratedLaw_truncate_eq (fun _ ↦ 1)
    (t := node () (List.replicate k (leaf ()))) (h := 1)
    (by
      rw [← truncate_one_eq_iff.2 (show (node () (List.replicate k (leaf ()))).children.length = k
        by simp)]
      exact LocallyFiniteTree.height_truncate_le 1 _) m
  simpa [truncate_one_eq_iff, partitionFunction_one, hcount] using h

private theorem tendsto_choose_div_centralBinom (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ((2 * m - k - 1).choose (m - k) : ℝ) / m.centralBinom) atTop
      (𝓝 ((1 / 2) ^ (k + 1))) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h : (q + 1).centralBinom = 2 * (2 * (q + 1) - 0 - 1).choose (q + 1 - 0) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (q + 1) = 2 * q + 1 + 1 by ring,
        Nat.choose_succ_succ, show 2 * q + 1 + 1 - 0 - 1 = 2 * q + 1 by omega, Nat.sub_zero,
        Nat.choose_symm_half]
      ring
    have h₀ : ((2 * (q + 1) - 0 - 1).choose (q + 1 - 0) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    dsimp only
    rw [h, Nat.cast_mul, div_mul_cancel_right₀ h₀]
    norm_num
  | succ k ih =>
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) - k) / (2 * m - k - 1)) atTop (𝓝 (1 / 2)) := by
      have h₁ : Tendsto (fun m : ℕ ↦ 1 - (k : ℝ) / m) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      have h₂ : Tendsto (fun m : ℕ ↦ 2 - (k + 1 : ℝ) / m) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
      have h₃ := h₁.div h₂ (by norm_num)
      rw [sub_zero, sub_zero] at h₃
      refine h₃.congr' ((eventually_ne_atTop 0).mono fun m hm ↦ ?_)
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
      rw [Pi.div_apply, ← mul_div_mul_left _ _ hm', mul_sub, mul_sub, mul_div_cancel₀ _ hm',
        mul_div_cancel₀ _ hm']
      ring_nf
    rw [pow_succ]
    refine (ih.mul hratio).congr' ((eventually_ge_atTop (k + 1)).mono fun m hm ↦ ?_)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := Nat.add_one_mul_choose_eq (2 * q + k) q
    dsimp only
    rw [show 2 * (q + (k + 1)) - k - 1 = 2 * q + k + 1 by omega,
      show q + (k + 1) - k = q + 1 by omega,
      show 2 * (q + (k + 1)) - (k + 1) - 1 = 2 * q + k by omega, Nat.add_sub_cancel]
    have h' : ((2 * q + k + 1 : ℕ) : ℝ) * (2 * q + k).choose q =
        (2 * q + k + 1).choose (q + 1) * (q + 1 : ℕ) := by exact_mod_cast h
    have hpos : (2 * q + k + 1 : ℝ) ≠ 0 := by positivity
    have hden : (2 * ((q + (k + 1) : ℕ) : ℝ) - k - 1) = 2 * q + k + 1 := by push_cast; ring
    have hnum : ((q + (k + 1) : ℕ) : ℝ) - k = q + 1 := by push_cast; ring
    push_cast at h'
    rw [hden, hnum, div_mul_div_comm, ← h', mul_comm (2 * q + k + 1 : ℝ),
      mul_div_mul_right _ _ hpos]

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

private theorem isProbabilityMeasure_binary :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 :
      Measure ℕ) := by
  constructor
  simp [ENNReal.inv_two_add_inv_two]

/-- For the offspring law `½ δ₀ + ½ δ₂`, the tree conditioned to have three vertices is not
the one-vertex tree: its truncation at height `1` is `leaf` with probability `0`, as the cylinder
formula gives, since `leaf` has no vertex at depth `1`. -/
example :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 :
      Measure ℕ).sizeConditionedLaw 3 {s | s.toLocallyFinite.truncate 1 = leaf ()} = 0 := by
  have := isProbabilityMeasure_binary
  rw [Measure.sizeConditionedLaw_truncate_eq _ (by simp) (by simp [leaf_def])]
  simp [leaf_def]

/-- In the same case, `r n / (n - ℓ)` with `r = D - ℓ + 1` in truncated subtraction, for `ℓ = 1`
vertex of depth `0` with `D = 0` children, would give the value `1` instead of `0`. -/
example :
    ((0 - 1 + 1 : ℕ) : ℝ≥0∞) * ((3 : ℕ) / (3 - 1 : ℕ)) *
      (Measure.infinitePi fun _ : ℕ ↦
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 : Measure ℕ))[|{x : ℕ → ℕ |
          ∑ i ∈ Finset.range 3, x i + 1 = 3}] (PiNat.wordCylinder [0]) = 1 := by
  have := isProbabilityMeasure_binary
  set ν : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 with hν
  have hν₀ : ν {0} = 2⁻¹ := by simp [hν]
  have hν₁ : ν {1} = 0 := by simp [hν]
  have hν₂ : ν {2} = 2⁻¹ := by simp [hν]
  have hsum (r m a : ℕ) (hr : a + r = m) :
      Measure.infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range m, x i + r = m} =
        ∑ x ∈ Finset.Nat.antidiagonalTuple m a, ∏ i, ν {x i} := by
    rw [← Finset.tsum_subtype]
    simp only [Finset.sum_range]
    refine (infinitePi_preimage_comp_finVal ν {x : Fin m → ℕ | (∑ i, x i) + r = m}).trans ?_
    exact (Equiv.subtypeEquivRight fun x ↦ by
      simp only [Set.mem_ofPred_eq, Finset.Nat.mem_antidiagonalTuple]
      omega).tsum_eq
        fun x : {x // x ∈ Finset.Nat.antidiagonalTuple m a} ↦ ∏ i, ν {x.val i}
  -- Two offspring numbers add up to `2` with probability `1/2`, and three with probability `3/8`.
  have h₂ : Measure.infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range 2, x i + 0 = 2} = 2⁻¹ := by
    rw [hsum 0 2 2 rfl, show Finset.Nat.antidiagonalTuple 2 2 = {![0, 2], ![1, 1], ![2, 0]} by
      decide]
    calc
      _ = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ := by simp [hν₀, hν₁, hν₂]
      _ = 2⁻¹ := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have h₃ : Measure.infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range 3, x i + 1 = 3} =
      3 * 2⁻¹ ^ 3 := by
    rw [hsum 1 3 2 rfl, show Finset.Nat.antidiagonalTuple 3 2 =
      {![0, 0, 2], ![0, 1, 1], ![0, 2, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 0]} by decide]
    simp [hν₀, hν₁, hν₂, Fin.prod_univ_succ]
    ring
  have hinter := Measure.infinitePi_setOf_sum_range_add_one_inter_wordCylinder ν (d := [0])
    (r := 0) rfl 2
  rw [h₂] at hinter
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.prod_singleton, hν₀,
    show 1 + 2 = 3 from rfl] at hinter
  rw [cond_apply (measurableSet_eq_fun (by fun_prop) measurable_const), h₃, hinter]
  rw [← ENNReal.toReal_eq_one_iff]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  norm_num

end Binary

/-! ### One child at every vertex -/

/-- For the offspring law `δ₁` every size-conditioned law is zero: a finite plane tree has a leaf,
which has weight `0`. -/
example (n : ℕ) : (Measure.dirac 1 : Measure ℕ).sizeConditionedLaw n = 0 := by
  rw [Measure.sizeConditionedLaw_def, simplyGeneratedLaw_eq_zero_iff]
  left
  obtain rfl | hn := eq_or_ne n 0
  · simp
  refine (mul_eq_zero.1 ?_).resolve_left (Nat.cast_ne_zero.2 hn)
  rw [mul_partitionFunction_eq_tsum_prod, tsum_eq_zero_iff]
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 1 := by
    by_contra! h
    simp [h] at hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm])

end TauCeti.Examples.CylinderFormula
