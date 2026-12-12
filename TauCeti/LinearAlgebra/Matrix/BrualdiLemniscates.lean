/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.LinearAlgebra.Matrix.BrauerOvals
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.GroupTheory.Perm.Cycle.MapsTo
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm

/-!
# Brualdi's lemniscates

A circuit of the directed graph of a square matrix `A` (arcs `i → j` for `i ≠ j` with
`A i j ≠ 0`) is encoded as a cyclic permutation `c` with `A i (c i) ≠ 0` for every `i` in the
support of `c`. The matrix `A` is *weakly irreducible* when every index lies on such a circuit.

The *Brualdi set* `A.brualdiSet` is the union, over the circuits `c` of `A`, of the lemniscate
regions `{z | ∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, r i}`, where
`r i = ∑ k ∈ Finset.univ.erase i, ‖A i k‖` is the deleted row sum of row `i`.

## Main definitions

* `Matrix.IsWeaklyIrreducible`: every index lies on a circuit of the directed graph of `A`.
* `Matrix.brualdiSet`: the union of Brualdi's lemniscate regions over the circuits of `A`.

## Main statements

* `Matrix.spectrum_subset_brualdiSet`: **Brualdi's theorem**: every eigenvalue of a weakly
  irreducible square matrix over a normed field lies in its Brualdi set.
* `Matrix.brualdiSet_subset_brauerSet`: for every square matrix `A`, the Brualdi set lies in the
  union of Brauer's ovals of Cassini `A.brauerSet`.

## References

* R. S. Varga, *Geršgorin-type eigenvalue inclusion theorems and their sharpness*,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133, Theorem C, (2.7), and Theorem 1, (3.1).
* R. A. Brualdi, *Matrices, eigenvalues, and directed graphs*, Linear Multilinear Algebra 11
  (1982), 143–165.
-/

public section

open Finset Equiv

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

section Zero

variable [Zero K]

/-- A square matrix `A` is *weakly irreducible* when every index lies on a circuit of its
directed graph: every `i` lies in the support of a cyclic permutation `c` with `A j (c j) ≠ 0`
for every `j` in the support of `c`. -/
def IsWeaklyIrreducible (A : Matrix n n K) : Prop :=
  ∀ i, ∃ c : Perm n, c.IsCycle ∧ i ∈ c.supportFinset ∧ ∀ j ∈ c.supportFinset, A j (c j) ≠ 0

/-- Unfolding lemma for `Matrix.IsWeaklyIrreducible`. -/
theorem isWeaklyIrreducible_iff {A : Matrix n n K} :
    A.IsWeaklyIrreducible ↔
      ∀ i, ∃ c : Perm n, c.IsCycle ∧ i ∈ c.supportFinset ∧ ∀ j ∈ c.supportFinset, A j (c j) ≠ 0 :=
  Iff.rfl

/-- In a weakly irreducible matrix, every row has a nonzero entry off the diagonal. -/
theorem IsWeaklyIrreducible.exists_ne_apply_ne_zero {A : Matrix n n K}
    (hA : A.IsWeaklyIrreducible) (i : n) : ∃ k, k ≠ i ∧ A i k ≠ 0 := by
  obtain ⟨c, -, hi, hc⟩ := isWeaklyIrreducible_iff.mp hA i
  exact ⟨c i, Perm.mem_supportFinset_iff.mp hi, hc i hi⟩

end Zero

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup K]

/-- The Brualdi set of a square matrix `A`: the points `z` with
`∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, r i` for some cyclic permutation
`c` with `A i (c i) ≠ 0` on its support (a circuit of the directed graph of `A`), where
`r i = ∑ k ∈ univ.erase i, ‖A i k‖` is the deleted row sum of row `i`. -/
def brualdiSet (A : Matrix n n K) : Set K :=
  {z | ∃ c : Perm n, c.IsCycle ∧ (∀ i ∈ c.supportFinset, A i (c i) ≠ 0) ∧
    ∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, ∑ k ∈ univ.erase i, ‖A i k‖}

/-- A scalar belongs to `A.brualdiSet` iff it lies in the lemniscate region of some circuit
of `A`. -/
theorem mem_brualdiSet {A : Matrix n n K} {z : K} :
    z ∈ A.brualdiSet ↔ ∃ c : Perm n, c.IsCycle ∧ (∀ i ∈ c.supportFinset, A i (c i) ≠ 0) ∧
      ∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, ∑ k ∈ univ.erase i, ‖A i k‖ :=
  Iff.rfl

/-- **Brualdi's lemniscates lie in Brauer's ovals**: for every square matrix `A`, the Brualdi
set of `A` lies in the union of its ovals of Cassini. -/
theorem brualdiSet_subset_brauerSet (A : Matrix n n K) : A.brualdiSet ⊆ A.brauerSet := by
  intro z hz
  obtain ⟨c, hc, -, hz⟩ := mem_brualdiSet.mp hz
  obtain ⟨i, hi, hle⟩ := Finset.exists_mul_le_mul_of_prod_le_prod
    (fun _ ha ↦ Perm.apply_mem_supportFinset.mpr ha) c.injective.injOn hc.nonempty_supportFinset
    (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) hz
  exact mem_brauerSet.mpr ⟨i, c i, (Perm.mem_supportFinset_iff.mp hi).symm, hle⟩

end SeminormedAddCommGroup

section NormedField

variable [NormedField K]

/-- **Brualdi's theorem**: every eigenvalue of a weakly irreducible square matrix `A` over a
normed field lies in the Brualdi set of `A`. The theorem is due to Brualdi (1982), as stated in
Varga 2001, Theorem C. -/
theorem spectrum_subset_brualdiSet {A : Matrix n n K} (hA : A.IsWeaklyIrreducible) :
    spectrum K A ⊆ A.brualdiSet := by
  classical
  intro μ hμ
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  -- `s i` is a neighbour `k ≠ i` of `i` with `A i k ≠ 0` and `‖x k‖` maximal
  have hS (i : n) : {k ∈ univ.erase i | A i k ≠ 0}.Nonempty := by
    obtain ⟨k, hki, hk⟩ := hA.exists_ne_apply_ne_zero i
    exact ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨hki, mem_univ k⟩, hk⟩⟩
  choose s hs hmax using fun i ↦ exists_max_image _ (fun k ↦ ‖x k‖) (hS i)
  have hsi (i : n) : s i ≠ i ∧ A i (s i) ≠ 0 := by
    simpa only [mem_filter, mem_erase, mem_univ, and_true] using hs i
  have hrow (i : n) : ‖μ - A i i‖ * ‖x i‖ ≤ (∑ k ∈ univ.erase i, ‖A i k‖) * ‖x (s i)‖ :=
    norm_sub_diag_mul_le_mul_of_mulVec_eq_smul hx i fun k hki hk ↦
      hmax i k (mem_filter.mpr ⟨mem_erase.mpr ⟨hki, mem_univ k⟩, hk⟩)
  by_cases hB : ∀ i, x i ≠ 0 → x (s i) ≠ 0
  · -- the support of `x` is `s`-invariant, so it contains a circuit along `s`
    obtain ⟨c, hc, hcs⟩ := Set.MapsTo.exists_isCycle (s := {i | x i ≠ 0}) hB
      (fun i _ ↦ (hsi i).1) (Function.ne_iff.mp hx0)
    have hcx : ∏ i ∈ c.supportFinset, ‖x (s i)‖ = ∏ i ∈ c.supportFinset, ‖x i‖ := by
      rw [← c.prod_comp _ (fun i ↦ ‖x i‖) fun _ ha ↦ Perm.mem_supportFinset_iff.mpr ha]
      exact prod_congr rfl fun i hi ↦ by rw [(hcs i hi).2]
    refine mem_brualdiSet.mpr ⟨c, hc, fun i hi ↦ by rw [(hcs i hi).2]; exact (hsi i).2, ?_⟩
    have hprod := prod_le_prod₀ (s := c.supportFinset) (fun i _ ↦ by positivity) fun i _ ↦ hrow i
    rw [prod_mul_distrib, prod_mul_distrib, hcx] at hprod
    exact le_of_mul_le_mul_right hprod
      (prod_pos fun i hi ↦ norm_pos_iff.mpr (hcs i hi).1)
  · -- some row gives `‖μ - A i i‖ = 0`, and a circuit through `i` contains this factor
    push Not at hB
    obtain ⟨i, hxi, hxs⟩ := hB
    have hdi : ‖μ - A i i‖ = 0 := by
      have := hrow i
      rw [hxs, norm_zero, mul_zero] at this
      exact le_antisymm (nonpos_of_mul_nonpos_left this (norm_pos_iff.mpr hxi))
        (norm_nonneg _)
    obtain ⟨c, hc, hic, hAc⟩ := isWeaklyIrreducible_iff.mp hA i
    refine mem_brualdiSet.mpr ⟨c, hc, hAc, ?_⟩
    rw [prod_eq_zero hic hdi]
    exact prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _

end NormedField

end Matrix
