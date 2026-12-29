/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Deuber
public import TauCeti.Combinatorics.Ramsey.Rado.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Ramsey.Rado.LastDigit
import TauCeti.Data.Rat.ZMultiples
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rado's theorem: sufficiency of the columns condition

If a partition of the columns of `A` into `t` blocks witnesses the columns condition, then for
suitable `p, c ≥ 1` every `(t, p, c)`-set contains a solution of `A y = 0`, one entry per column.
Combined with Deuber's theorem this gives a monochromatic positive solution for every finite
colouring, with entries bounded by `mpcNumber t p c κ'`; with the necessity half
(`Rado/LastDigit.lean`) it gives Rado's theorem.

Following Chua (pp. 35–36): the block `s` sums to `∑ q s i • A.col i` over earlier columns; put
`d i s = 1` on block `s` and `-q s i` elsewhere, so that `∑ i, d i s • A.col i = 0`; clear
denominators with `c`, and take `y i = ∑ s, c d i s x s`, which lies in row `b i` of the set.

## Main results

* `Matrix.exists_mpcSet_of_forall_sum_mem_span`: `(t, p, c)`-sets contain solutions, where `t` is
  the number of blocks of a given partition.
* `Matrix.ColumnsCondition.exists_mpc`: the same for some `t`, under the columns condition.
* `Matrix.ColumnsCondition.exists_mono_solution_le`: monochromatic positive solutions with entries
  at most `mpcNumber t p c κ'`.
* `Matrix.isPartitionRegular_of_forall_mpcSet`: a matrix with solutions in all `(t, p, c)`-sets,
  for some `c ≥ 1`, is partition regular.
* `Matrix.isPartitionRegular_iff_columnsCondition`: **Rado's theorem**.
* Checks: `TauCeti.schur_mem_mpcSet` and `TauCeti.schur_mulVec_eq_zero`, the solution of Schur's
  equation in a `(2, 1, 1)`-set, `TauCeti.schur_mulVec_natCast_eq_zero_iff`, Schur's system as the
  equation `x₀ + x₁ = x₂`, and `TauCeti.exists_mono_schur_le`, monochromatic Schur triples
  bounded by `mpcNumber 2 1 1 κ'`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, pp. 29 and 35–36.
* R. Rado, *Studien zur Kombinatorik*, Math. Z. 36 (1933), 424–480.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype κ]

/-- **Solutions in `(t, p, c)`-sets, for given blocks**: if the partition `b` of the columns into
`t` blocks witnesses the columns condition, then for suitable `p, c ≥ 1` every `(t, p, c)`-set
contains a solution of `A y = 0`. -/
theorem exists_mpcSet_of_forall_sum_mem_span {A : Matrix ι κ ℚ} {t : ℕ} {b : κ → Fin t}
    (hb : ∀ s, ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s})) :
    ∃ p c : ℕ, 1 ≤ p ∧ 1 ≤ c ∧ ∀ x : Fin t → ℤ, ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p c x) ∧
      A *ᵥ (fun i ↦ (y i : ℚ)) = 0 := by
  classical
  choose q hqs hq using fun s ↦ Fintype.mem_span_image_iff_exists_fun_support.1 (hb s)
  have hq0 (s : Fin t) (i : κ) (hi : ¬ b i < s) : q s i = 0 := by_contra fun h ↦ hi (hqs s i h)
  -- `d (i, s)` is `1` if column `i` is in block `s`, `-q s i` if it is in an earlier block, and
  -- `0` if it is in a later one.
  let d : κ × Fin t → ℚ := fun is ↦ (if b is.1 = is.2 then 1 else 0) - q is.2 is.1
  have hd (i : κ) (s : Fin t) : d (i, s) = (if b i = s then 1 else 0) - q s i := rfl
  have hsum (s : Fin t) : ∑ i, d (i, s) • A.col i = 0 := by
    simp_rw [hd, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, ← sum_filter, hq s,
      sub_self]
  obtain ⟨c, hc, hmem⟩ := Rat.exists_forall_mem_zmultiples_inv_natCast d
  choose D hD' using fun is ↦ AddSubgroup.mem_zmultiples_iff.1 (hmem is)
  have hD (is) : (D is : ℚ) = c * d is := by
    have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [← hD' is, zsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ this, mul_one]
  refine ⟨1 + ∑ is, (D is).natAbs, c, Nat.le_add_right 1 _, hc, fun x ↦
    ⟨fun i ↦ ∑ s, D (i, s) * x s, fun i ↦ mpcRow_subset_mpcSet x (b i) ?_, ?_⟩⟩
  · refine mem_mpcRow.2 ⟨fun s ↦ D (i, s), fun s hs ↦ ?_, ?_, fun s _ ↦ ?_, rfl⟩
    · have h := hD (i, s)
      simp only [hd, hs.ne', ↓reduceIte, hq0 s i (not_lt.2 hs.le), sub_zero, mul_zero] at h
      exact_mod_cast h
    · have h := hD (i, b i)
      simp only [hd, ↓reduceIte, hq0 _ i (lt_irrefl _), sub_zero, mul_one] at h
      exact_mod_cast h
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (single_le_sum (fun is _ ↦ Nat.zero_le (D is).natAbs)
        (mem_univ (i, s))).trans (Nat.le_add_left _ 1)
  · ext j
    have h0 (s : Fin t) : ∑ i, d (i, s) * A j i = 0 := by
      simpa [Finset.sum_apply] using congrFun (hsum s) j
    simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, hD, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [show ∑ i, A j i * (c * d (i, s) * x s) = (c * x s) * ∑ i, d (i, s) * A j i by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring, h0 s, mul_zero]

/-- **Solutions in `(t, p, c)`-sets**: if `A` satisfies the columns condition, there are `t` and
`p, c ≥ 1` such that every `(t, p, c)`-set contains a solution of `A y = 0`. For a given partition
of the columns, `exists_mpcSet_of_forall_sum_mem_span` gives this with `t` its number of blocks. -/
theorem ColumnsCondition.exists_mpc {A : Matrix ι κ ℚ} (hA : A.ColumnsCondition) :
    ∃ t p c : ℕ, 1 ≤ p ∧ 1 ≤ c ∧ ∀ x : Fin t → ℤ, ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p c x) ∧
      A *ᵥ (fun i ↦ (y i : ℚ)) = 0 := by
  obtain ⟨t, b, hb⟩ := columnsCondition_iff.1 hA
  exact ⟨t, exists_mpcSet_of_forall_sum_mem_span hb⟩

/-- Turning solutions in `(t, p, c)`-sets into monochromatic positive solutions bounded by
`mpcNumber t p c κ'`, by Deuber's theorem. -/
theorem exists_mono_solution_le_of_forall_mpcSet {A : Matrix ι κ ℚ} {t p c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x : Fin t → ℤ, ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p c x) ∧ A *ᵥ (fun i ↦ (y i : ℚ)) = 0)
    {κ' : Type*} [Finite κ'] (χ : ℕ → κ') :
    ∃ x : κ → ℕ, (∀ i, 0 < x i ∧ x i ≤ mpcNumber t p c κ') ∧
      A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j) := by
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 ((isMPCBound_iff_mpcNumber_le hc).2 le_rfl) χ
  obtain ⟨y, hy, hAy⟩ := h x
  have hcast (i : κ) : (((y i).toNat : ℕ) : ℚ) = y i := by
    exact_mod_cast Int.toNat_of_nonneg (by linarith [(hx _ (hy i)).1])
  refine ⟨fun i ↦ (y i).toNat, fun i ↦ ?_, by simpa only [hcast] using hAy,
    fun i j ↦ hχ _ (hy i) _ (hy j)⟩
  have := hx _ (hy i)
  dsimp only
  omega

/-- If every `(t, p, c)`-set with `c ≥ 1` contains a solution of `A y = 0`, then `A` is partition
regular, by Deuber's theorem. -/
theorem isPartitionRegular_of_forall_mpcSet {A : Matrix ι κ ℚ} {t p c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x : Fin t → ℤ, ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p c x) ∧ A *ᵥ (fun i ↦ (y i : ℚ)) = 0) :
    A.IsPartitionRegular :=
  isPartitionRegular_iff.2 fun _ χ ↦
    have ⟨x, hx, hAx, hχ⟩ := exists_mono_solution_le_of_forall_mpcSet hc h χ
    ⟨x, fun i ↦ (hx i).1, hAx, hχ⟩

/-- **Sufficiency with a bound**: under the columns condition, every finite colouring has a
monochromatic positive solution with entries at most a `(t, p, c)` number. For a given partition of
the columns into `t` blocks, combine `exists_mpcSet_of_forall_sum_mem_span` with
`exists_mono_solution_le_of_forall_mpcSet` to get the bound for that `t`. -/
theorem ColumnsCondition.exists_mono_solution_le {A : Matrix ι κ ℚ} (hA : A.ColumnsCondition) :
    ∃ t p c : ℕ, 1 ≤ p ∧ 1 ≤ c ∧ ∀ (κ' : Type*) [Finite κ'] (χ : ℕ → κ'),
      ∃ x : κ → ℕ, (∀ i, 0 < x i ∧ x i ≤ mpcNumber t p c κ') ∧
        A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, χ (x i) = χ (x j) := by
  obtain ⟨t, p, c, hp, hc, h⟩ := hA.exists_mpc
  exact ⟨t, p, c, hp, hc, fun _ _ χ ↦ exists_mono_solution_le_of_forall_mpcSet hc h χ⟩

/-- **Rado's theorem**: a system `A x = 0` with rational coefficients is partition regular exactly
when `A` satisfies the columns condition. -/
theorem isPartitionRegular_iff_columnsCondition (A : Matrix ι κ ℚ) :
    A.IsPartitionRegular ↔ A.ColumnsCondition := by
  refine ⟨IsPartitionRegular.columnsCondition, fun hA ↦ ?_⟩
  obtain ⟨t, p, c, -, hc, h⟩ := hA.exists_mpc
  exact isPartitionRegular_of_forall_mpcSet hc h

end Matrix

namespace TauCeti

open scoped Matrix

/-- Check: the entries of `(x₀ - x₁, x₁, x₀)` lie in the `(2, 1, 1)`-set of `x`. -/
theorem schur_mem_mpcSet (x : Fin 2 → ℤ) (i : Fin 3) :
    ![x 0 - x 1, x 1, x 0] i ∈ mpcSet 1 1 x := by
  fin_cases i
  · refine mpcRow_subset_mpcSet x 0 (mem_mpcRow.2 ⟨![1, -1], by decide, rfl, by decide, ?_⟩)
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · simpa using natCast_mul_mem_mpcRow (p := 1) (c := 1) x 1 |> mpcRow_subset_mpcSet x 1
  · simpa using natCast_mul_mem_mpcRow (p := 1) (c := 1) x 0 |> mpcRow_subset_mpcSet x 0

/-- Check: `(x₀ - x₁, x₁, x₀)` solves Schur's equation `y₀ + y₁ - y₂ = 0`. -/
theorem schur_mulVec_eq_zero (x : Fin 2 → ℤ) :
    (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ) *ᵥ (fun i ↦ ((![x 0 - x 1, x 1, x 0] i : ℤ) : ℚ))
      = 0 := by
  ext j
  fin_cases j
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A vector `x` of natural numbers solves Schur's system `!![1, 1, -1]` exactly when
`x₀ + x₁ = x₂`. -/
theorem schur_mulVec_natCast_eq_zero_iff (x : Fin 3 → ℕ) :
    (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ) *ᵥ (fun i ↦ (x i : ℚ)) = 0 ↔ x 0 + x 1 = x 2 := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.forall_fin_one]
  simp [← sub_eq_add_neg, sub_eq_zero]
  norm_cast

/-- Check: every finite colouring has a monochromatic Schur triple `x₀ + x₁ = x₂` of positive
integers at most `mpcNumber 2 1 1 κ'`. -/
theorem exists_mono_schur_le {κ' : Type*} [Finite κ'] (χ : ℕ → κ') :
    ∃ x : Fin 3 → ℕ, (∀ i, 0 < x i ∧ x i ≤ mpcNumber 2 1 1 κ') ∧ x 0 + x 1 = x 2 ∧
      ∀ i j, χ (x i) = χ (x j) := by
  obtain ⟨x, hx, hAx, hχ⟩ := Matrix.exists_mono_solution_le_of_forall_mpcSet le_rfl
    (fun x ↦ ⟨_, schur_mem_mpcSet x, schur_mulVec_eq_zero x⟩) χ
  exact ⟨x, hx, (schur_mulVec_natCast_eq_zero_iff x).1 hAx, hχ⟩

end TauCeti
