/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The factor `2 h⁻¹` in the difference quotient bound is sharp

In one dimension with one component, the forward difference quotient satisfies
`‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h` (`gridNormSq_fwdQuot_le`). The alternating block
`v(j) = (-1)^j` for `0 ≤ j < L`, cut off to zero elsewhere, has `‖v‖²_h = h L`
(`gridNormSq_altBlock`) and `‖D₊ v‖²_h ≥ h (L - 1) (2 h⁻¹)²` (`le_gridNormSq_fwdQuot_altBlock`),
so the factor `2 h⁻¹` is attained in the limit `L → ∞`: no smaller factor works
(`exists_mul_gridNormSq_lt_gridNormSq_fwdQuot`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The point `j` of the one-dimensional lattice. -/
def pt (j : ℤ) : Fin 1 → ℤ := fun _ ↦ j

/-- The coordinate of a one-dimensional lattice point. -/
@[simp] theorem pt_apply (j : ℤ) (i : Fin 1) : pt j i = j := by
  rw [pt]

/-- The natural numbers as points of the one-dimensional lattice. -/
def ptEmb : ℕ ↪ (Fin 1 → ℤ) :=
  ⟨fun j ↦ pt j, fun a b hab ↦ by simpa using congrFun hab 0⟩

/-- The natural number `j` as a point of the one-dimensional lattice. -/
@[simp] theorem ptEmb_apply (j : ℕ) : ptEmb j = pt j := by
  rw [ptEmb]
  rfl

/-- The alternating block of length `L`: `(-1)^j` for `0 ≤ j < L`, and `0` elsewhere. -/
noncomputable def altBlock (L : ℕ) : State 1 1 :=
  Finsupp.onFinset ((Finset.range L).map ptEmb)
    (fun k ↦ if 0 ≤ k 0 ∧ k 0 < L then (fun _ ↦ (-1 : ℝ) ^ (k 0).toNat : Fin 1 → ℝ) else 0)
    fun k hk ↦ by
      split_ifs at hk with hkL
      · refine Finset.mem_map.2 ⟨(k 0).toNat, Finset.mem_range.2 (by omega), funext fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0, ptEmb_apply, pt_apply, Int.toNat_of_nonneg hkL.left]
      · exact absurd rfl hk

/-- The values of the alternating block. -/
theorem altBlock_apply (L : ℕ) (k : Fin 1 → ℤ) :
    altBlock L k =
      if 0 ≤ k 0 ∧ k 0 < L then (fun _ ↦ (-1 : ℝ) ^ (k 0).toNat : Fin 1 → ℝ) else 0 := by
  rw [altBlock, Finsupp.onFinset_apply]

/-- The alternating block of length `L` is supported in `{0, …, L - 1}`. -/
theorem support_altBlock_subset (L : ℕ) : (altBlock L).support ⊆ (Finset.range L).map ptEmb := by
  rw [altBlock]
  exact Finsupp.support_onFinset_subset

/-- The alternating block of length `L` has `‖v‖²_h = h L`. -/
theorem gridNormSq_altBlock (h : ℝ) (L : ℕ) : gridNormSq h (altBlock L) = h * L := by
  rw [gridNormSq_eq_sum_of_subset h _ (support_altBlock_subset L), Finset.sum_map, pow_one]
  have h1 (j : ℕ) (hj : j ∈ Finset.range L) : altBlock L (ptEmb j) ⬝ᵥ altBlock L (ptEmb j) = 1 := by
    have hjL : (j : ℤ) < L := by exact_mod_cast Finset.mem_range.1 hj
    simp only [altBlock_apply, ptEmb_apply, pt_apply, Nat.cast_nonneg, hjL, and_self, ite_true,
      Int.toNat_natCast, dotProduct, Finset.univ_unique, Finset.sum_singleton, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Inside the block the forward difference quotient of the alternating block is
`-2 h⁻¹ (-1)^j`. -/
theorem fwdQuot_altBlock_apply (h : ℝ) {L j : ℕ} (hj : j + 1 < L) :
    fwdQuot h (pt 1) (altBlock L) (pt j) = fun _ ↦ -(2 * h⁻¹ * (-1 : ℝ) ^ j) := by
  have hadd : pt (j : ℤ) + pt 1 = pt ((j + 1 : ℕ) : ℤ) := by
    funext i
    simp
  have hj' : (j : ℤ) < L := by omega
  have hj'' : ((j + 1 : ℕ) : ℤ) < L := by exact_mod_cast hj
  rw [fwdQuot_apply, hadd, altBlock_apply, altBlock_apply]
  simp only [pt_apply, Nat.cast_nonneg, hj', hj'', and_self, ite_true, Int.toNat_natCast]
  funext c
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_succ]
  ring

/-- Inside the block the forward difference quotient of the alternating block has squared length
`(2 h⁻¹)²`. -/
theorem fwdQuot_altBlock_dotProduct_self (h : ℝ) {L j : ℕ} (hj : j + 1 < L) :
    fwdQuot h (pt 1) (altBlock L) (pt j) ⬝ᵥ fwdQuot h (pt 1) (altBlock L) (pt j) =
      (2 * h⁻¹) ^ 2 := by
  rw [fwdQuot_altBlock_apply h hj]
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
  rw [show -(2 * h⁻¹ * (-1 : ℝ) ^ j) * -(2 * h⁻¹ * (-1) ^ j) =
      (2 * h⁻¹) ^ 2 * ((-1 : ℝ) ^ j) ^ 2 by ring, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq,
    one_pow, mul_one]

/-- The alternating block of length `L` has `‖D₊ v‖²_h ≥ h (L - 1) (2 h⁻¹)²`. -/
theorem le_gridNormSq_fwdQuot_altBlock {h : ℝ} (hh : 0 ≤ h) (L : ℕ) :
    h * ((L - 1 : ℕ) * (2 * h⁻¹) ^ 2) ≤ gridNormSq h (fwdQuot h (pt 1) (altBlock L)) := by
  classical
  set T := (Finset.range (L - 1)).map ptEmb
  set w := fwdQuot h (pt 1) (altBlock L)
  rw [gridNormSq_eq_sum_of_subset h w (Finset.subset_union_left (s₂ := T)), pow_one]
  refine mul_le_mul_of_nonneg_left ?_ hh
  have hT : ∑ k ∈ T, w k ⬝ᵥ w k = ∑ _j ∈ Finset.range (L - 1), (2 * h⁻¹) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ptEmb_apply]
    exact fwdQuot_altBlock_dotProduct_self h (by
      have := Finset.mem_range.1 hj
      omega)
  calc ((L - 1 : ℕ) : ℝ) * (2 * h⁻¹) ^ 2 = ∑ k ∈ T, w k ⬝ᵥ w k := by
        rw [hT, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ w.support ∪ T, w k ⬝ᵥ w k :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun k _ _ ↦
          dotProduct_self_nonneg _

/-- **The factor `2 h⁻¹` is sharp.** For `h > 0` and every `c < (2 h⁻¹)²` there is a state with
`c ‖v‖²_h < ‖D₊ v‖²_h`, so `‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h` holds with no smaller constant. -/
theorem exists_mul_gridNormSq_lt_gridNormSq_fwdQuot {h : ℝ} (hh : 0 < h) {c : ℝ}
    (hc : c < (2 * h⁻¹) ^ 2) :
    ∃ v : State 1 1, c * gridNormSq h v < gridNormSq h (fwdQuot h (pt 1) v) := by
  set a := (2 * h⁻¹) ^ 2
  have hδ : 0 < a - c := sub_pos.2 hc
  set L := ⌈a / (a - c)⌉₊ + 2
  have hL : a / (a - c) < (L : ℝ) - 1 := by
    have := Nat.le_ceil (a / (a - c))
    push_cast [L]
    linarith
  have hL1 : ((L - 1 : ℕ) : ℝ) = L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨altBlock L, lt_of_lt_of_le ?_ (le_gridNormSq_fwdQuot_altBlock hh.le L)⟩
  rw [gridNormSq_altBlock, hL1]
  have ha : a < (a - c) * ((L : ℝ) - 1) := by rwa [div_lt_iff₀' hδ] at hL
  nlinarith

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
