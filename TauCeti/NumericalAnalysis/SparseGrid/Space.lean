/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.SparseGrid.Hierarchical
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Data.Fin.Tuple.NatAntidiagonal
import TauCeti.Data.Nat.Choose.Sum

/-!
# Sparse-grid and full-grid spaces

The sparse-grid space `V_n^{(1)}` of level `n` in `d` dimensions is the sum of the hierarchical
increments `W_l` over the one-based levels `l` with `|l|₁ ≤ n + d − 1`, and the full-grid space
`V_n^{(∞)}` is the sum over the levels with `1 ≤ lⱼ ≤ n` for all `j`. Since the hierarchical hat
functions of all levels are linearly independent, both sums are direct, and their dimensions are
the sums of the dimensions `2^{|l|₁ − d}` of the increments.

## Main definitions

* `TauCeti.sparseLevels d n`: the levels `l ≥ 1` with `|l|₁ ≤ n + d − 1`.
* `TauCeti.fullLevels d n`: the levels with `1 ≤ lⱼ ≤ n` for all `j`.
* `TauCeti.sparseGridSpace d n`: the sparse-grid space `V_n^{(1)} = ⨁_{l ∈ sparseLevels d n} W_l`.
* `TauCeti.fullGridSpace d n`: the full-grid space `V_n^{(∞)} = ⨁_{l ∈ fullLevels d n} W_l`.

## Main results

* `TauCeti.sparseGridSpace_le_iff`, `TauCeti.fullGridSpace_le_iff`: each space is contained in a
  submodule exactly when all its increments are.
* `TauCeti.finrank_sparseGridSpace_eq_sum`: for `d ≥ 1`,
  `dim V_n^{(1)} = ∑_{i < n} 2^i C(d − 1 + i, d − 1)`.
* `TauCeti.finrank_sparseGridSpace`: for `d ≥ 1`, this sum and its closed form
  `(−1)^d + 2^n ∑_{i < d} C(n + d − 1, i) (−2)^{d − 1 − i}`.
* `TauCeti.finrank_fullGridSpace`: `dim V_n^{(∞)} = (2^n − 1)^d`, for all `d` and `n`.

## References

* H.-J. Bungartz, M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269, §3: (3.17),
  p. 158, (3.31), p. 163, (3.61), p. 172, and Lemma 3.6, (3.62), p. 173.
-/

public section

open Finset Module

namespace TauCeti

/-- The sparse-grid levels: the level vectors `l` with all `lⱼ ≥ 1` and `|l|₁ ≤ n + d − 1`. -/
def sparseLevels (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Icc 1 (n + d - 1)).filter fun l ↦ ∑ j, l j ≤ n + d - 1

/-- The full-grid levels: the level vectors `l` with `1 ≤ lⱼ ≤ n` for all `j`. -/
def fullLevels (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Icc 1 n

/-- The sparse-grid space `V_n^{(1)}`: the sum of the hierarchical increments `W_l` over the
sparse-grid levels. -/
noncomputable def sparseGridSpace (d n : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  ⨆ l ∈ sparseLevels d n, incrementSpace l

/-- The full-grid space `V_n^{(∞)}`: the sum of the hierarchical increments `W_l` over the
full-grid levels. -/
noncomputable def fullGridSpace (d n : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  ⨆ l ∈ fullLevels d n, incrementSpace l

variable {d n : ℕ}

/-- The defining formula of the sparse-grid levels. -/
theorem sparseLevels_def (d n : ℕ) : sparseLevels d n =
    (Fintype.piFinset fun _ : Fin d ↦ Icc 1 (n + d - 1)).filter fun l ↦ ∑ j, l j ≤ n + d - 1 :=
  (rfl)

/-- The defining formula of the full-grid levels. -/
theorem fullLevels_def (d n : ℕ) : fullLevels d n = Fintype.piFinset fun _ : Fin d ↦ Icc 1 n :=
  (rfl)

/-- The defining formula of the sparse-grid space. -/
theorem sparseGridSpace_def (d n : ℕ) :
    sparseGridSpace d n = ⨆ l ∈ sparseLevels d n, incrementSpace l := (rfl)

/-- The defining formula of the full-grid space. -/
theorem fullGridSpace_def (d n : ℕ) :
    fullGridSpace d n = ⨆ l ∈ fullLevels d n, incrementSpace l := (rfl)

/-- A level vector is a sparse-grid level exactly when all its entries are at least `1` and their
sum is at most `n + d − 1`. -/
@[simp]
theorem mem_sparseLevels {l : Fin d → ℕ} :
    l ∈ sparseLevels d n ↔ (∀ j, 1 ≤ l j) ∧ ∑ j, l j ≤ n + d - 1 := by
  simp only [sparseLevels_def, mem_filter, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun h ↦ ⟨fun j ↦ (h.1 j).1, h.2⟩, fun h ↦ ⟨fun j ↦ ⟨h.1 j, ?_⟩, h.2⟩⟩
  exact (single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (mem_univ j)).trans h.2

/-- A level vector is a full-grid level exactly when all its entries lie between `1` and `n`. -/
@[simp]
theorem mem_fullLevels {l : Fin d → ℕ} : l ∈ fullLevels d n ↔ ∀ j, 1 ≤ l j ∧ l j ≤ n := by
  simp [fullLevels_def]

/-- A function belongs to the sparse-grid space exactly when it is a linear combination
of the hierarchical hats at sparse-grid levels. -/
theorem mem_sparseGridSpace_iff {f : (Fin d → ℝ) → ℝ} :
    f ∈ sparseGridSpace d n ↔
      ∃ c : (sparseLevels d n).sigma hierarchicalIndices → ℝ,
        ∑ p, c p • tensorHat p.val.fst p.val.snd = f := by
  rw [sparseGridSpace_def, biSup_incrementSpace_eq_span]
  exact Submodule.mem_span_range_iff_exists_fun ℝ

/-- A function belongs to the full-grid space exactly when it is a linear combination
of the hierarchical hats at full-grid levels. -/
theorem mem_fullGridSpace_iff {f : (Fin d → ℝ) → ℝ} :
    f ∈ fullGridSpace d n ↔
      ∃ c : (fullLevels d n).sigma hierarchicalIndices → ℝ,
        ∑ p, c p • tensorHat p.val.fst p.val.snd = f := by
  rw [fullGridSpace_def, biSup_incrementSpace_eq_span]
  exact Submodule.mem_span_range_iff_exists_fun ℝ

/-- The sparse-grid space is contained in a submodule exactly when every increment of a sparse-grid
level is. -/
theorem sparseGridSpace_le_iff {S : Submodule ℝ ((Fin d → ℝ) → ℝ)} :
    sparseGridSpace d n ≤ S ↔ ∀ l ∈ sparseLevels d n, incrementSpace l ≤ S := by
  rw [sparseGridSpace_def, iSup₂_le_iff]

/-- The full-grid space is contained in a submodule exactly when every increment of a full-grid
level is. -/
theorem fullGridSpace_le_iff {S : Submodule ℝ ((Fin d → ℝ) → ℝ)} :
    fullGridSpace d n ≤ S ↔ ∀ l ∈ fullLevels d n, incrementSpace l ≤ S := by
  rw [fullGridSpace_def, iSup₂_le_iff]

/-- The increment of a sparse-grid level is contained in the sparse-grid space. -/
theorem incrementSpace_le_sparseGridSpace {l : Fin d → ℕ} (hl : l ∈ sparseLevels d n) :
    incrementSpace l ≤ sparseGridSpace d n :=
  sparseGridSpace_le_iff.1 le_rfl l hl

/-- The increment of a full-grid level is contained in the full-grid space. -/
theorem incrementSpace_le_fullGridSpace {l : Fin d → ℕ} (hl : l ∈ fullLevels d n) :
    incrementSpace l ≤ fullGridSpace d n :=
  fullGridSpace_le_iff.1 le_rfl l hl

/-- The number of sparse-grid levels with `|l|₁ = d + i` is the number `C(d − 1 + i, d − 1)` of
tuples of length `d` summing to `i`, for `d ≥ 1` and `i < n`. -/
private theorem card_filter_sparseLevels (hd : 1 ≤ d) {i : ℕ} (hi : i < n) :
    #{l ∈ sparseLevels d n | ∑ j, l j - d = i} = (d - 1 + i).choose (d - 1) := by
  have hsub {l : Fin d → ℕ} (hl : ∀ j, 1 ≤ l j) : ∑ j, (l j - 1) = ∑ j, l j - d := by
    rw [sum_tsub_distrib _ fun j _ ↦ hl j]
    simp
  -- subtracting `1` from every entry maps these levels onto the tuples summing to `i`
  have hadd (m : Fin d → ℕ) : ∑ j, (m j + 1) = ∑ j, m j + d := by simp [sum_add_distrib]
  rw [card_nbij' (fun l j ↦ l j - 1) (fun m j ↦ m j + 1) (t := Nat.antidiagonalTuple d i)
    (fun l hl ↦ ?_) (fun m hm ↦ ?_) (fun l hl ↦ ?_) (fun m _ ↦ by simp),
    Nat.card_antidiagonalTuple]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel, Nat.add_right_comm e 1 i, Nat.choose_symm_add]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_sparseLevels] at hl
    simp only [mem_coe, Nat.mem_antidiagonalTuple, hsub hl.1.1, hl.2]
  · simp only [mem_coe, Nat.mem_antidiagonalTuple] at hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_sparseLevels, hadd, hm]
    exact ⟨⟨fun j ↦ Nat.le_add_left 1 (m j), by omega⟩, by omega⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_sparseLevels] at hl
    exact funext fun j ↦ Nat.sub_add_cancel (hl.1.1 j)

/-- **Dimension of the sparse-grid space**: for `d ≥ 1`,
`dim V_n^{(1)} = ∑_{i < n} 2^i C(d − 1 + i, d − 1)`. -/
theorem finrank_sparseGridSpace_eq_sum (hd : 1 ≤ d) (n : ℕ) :
    finrank ℝ (sparseGridSpace d n) = ∑ i ∈ range n, 2 ^ i * (d - 1 + i).choose (d - 1) := by
  rw [sparseGridSpace_def, finrank_biSup_incrementSpace,
    sum_congr rfl fun l hl ↦ finrank_incrementSpace l (mem_sparseLevels.1 hl).1]
  have hmaps : ∀ l ∈ sparseLevels d n, ∑ j, l j - d ∈ range n := fun l hl ↦ by
    have h1 : ∑ _j : Fin d, 1 ≤ ∑ j, l j := sum_le_sum fun j _ ↦ (mem_sparseLevels.1 hl).1 j
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := (mem_sparseLevels.1 hl).2
    rw [mem_range]
    omega
  -- group the levels by `|l|₁ = d + i`
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_congr rfl fun l hl ↦ by rw [(mem_filter.1 hl).2], sum_const, smul_eq_mul, mul_comm,
    card_filter_sparseLevels hd (mem_range.1 hi)]

/-- **Dimension of the sparse-grid space**, in the form of Bungartz and Griebel: for `d ≥ 1`,
`dim V_n^{(1)} = ∑_{i < n} 2^i C(d − 1 + i, d − 1)`, and this equals
`(−1)^d + 2^n ∑_{i < d} C(n + d − 1, i) (−2)^{d − 1 − i}`. -/
theorem finrank_sparseGridSpace (hd : 1 ≤ d) (n : ℕ) :
    finrank ℝ (sparseGridSpace d n) =
        ∑ i ∈ range n, 2 ^ i * (d - 1 + i).choose (d - 1) ∧
      (finrank ℝ (sparseGridSpace d n) : ℤ) =
        (-1) ^ d + 2 ^ n * ∑ i ∈ range d, ((n + d - 1).choose i : ℤ) * (-2) ^ (d - 1 - i) := by
  refine ⟨finrank_sparseGridSpace_eq_sum hd n, ?_⟩
  rw [finrank_sparseGridSpace_eq_sum hd n]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel, ← Nat.add_assoc]
  push_cast
  exact Nat.sum_range_two_pow_mul_choose e n

/-- **Dimension of the full-grid space**: `dim V_n^{(∞)} = (2^n − 1)^d`, for all `d` and `n`;
for `d = 0` both sides are `1`. -/
theorem finrank_fullGridSpace (d n : ℕ) : finrank ℝ (fullGridSpace d n) = (2 ^ n - 1) ^ d := by
  have hgeom (n : ℕ) : ∑ a ∈ Icc 1 n, 2 ^ a / 2 = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, pow_succ, Nat.mul_div_cancel _ two_pos]
      have := Nat.one_le_two_pow (n := n)
      omega
  rw [fullGridSpace_def, finrank_biSup_incrementSpace]
  simp only [finrank_incrementSpace_eq_prod, fullLevels_def]
  rw [← prod_univ_sum (fun _ : Fin d ↦ Icc 1 n) fun _ a ↦ 2 ^ a / 2, hgeom, prod_const,
    card_univ, Fintype.card_fin]

end TauCeti
