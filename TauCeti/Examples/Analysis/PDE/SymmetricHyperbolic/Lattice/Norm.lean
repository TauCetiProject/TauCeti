/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.LinearCombination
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

/-- The sign `(-1)^j` squares to `1`: `(-1)^j (-1)^j = 1`. -/
private theorem neg_one_pow_mul_self (j : ℕ) : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
  rw [← mul_pow]
  norm_num

/-- The natural number `j` as the point `j` of the one-dimensional lattice. -/
def latticePt : ℕ ↪ (Fin 1 → ℤ) :=
  (Nat.castEmbedding (R := ℤ)).trans ⟨Function.const _, Function.const_injective⟩

/-- The natural number `j` as a lattice point is the constant function `j`. -/
@[simp] theorem latticePt_apply (j : ℕ) : latticePt j = Function.const (Fin 1) (j : ℤ) := by
  simp [latticePt]

/-- The alternating block of length `L`: `(-1)^j` for `0 ≤ j < L`, and `0` elsewhere. -/
noncomputable def altBlock (L : ℕ) : State 1 1 :=
  Finsupp.onFinset ((Finset.range L).map latticePt)
    (fun k ↦ if 0 ≤ k 0 ∧ k 0 < L then (fun _ ↦ (-1 : ℝ) ^ (k 0).toNat : Fin 1 → ℝ) else 0)
    fun k hk ↦ by
      split_ifs at hk with hkL
      · refine Finset.mem_map.2 ⟨(k 0).toNat, Finset.mem_range.2 (by omega), funext fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0, latticePt_apply, Function.const_apply,
          Int.toNat_of_nonneg hkL.left]
      · exact absurd rfl hk

/-- The values of the alternating block. -/
theorem altBlock_apply (L : ℕ) (k : Fin 1 → ℤ) :
    altBlock L k =
      if 0 ≤ k 0 ∧ k 0 < L then (fun _ ↦ (-1 : ℝ) ^ (k 0).toNat : Fin 1 → ℝ) else 0 := by
  rw [altBlock, Finsupp.onFinset_apply]

/-- Inside the block, at the point `j < L`, the alternating block is `(-1)^j`. -/
@[simp] theorem altBlock_const_of_lt {L j : ℕ} (hj : j < L) :
    altBlock L (Function.const (Fin 1) (j : ℤ)) = fun _ ↦ (-1 : ℝ) ^ j := by
  have hjL : (j : ℤ) < L := by exact_mod_cast hj
  rw [altBlock_apply, ite_eq_left ⟨Int.natCast_nonneg j, hjL⟩]
  simp only [Function.const_apply, Int.toNat_natCast]

/-- The alternating block of length `L` is supported in `{0, …, L - 1}`. -/
theorem support_altBlock_subset (L : ℕ) :
    (altBlock L).support ⊆ (Finset.range L).map latticePt := by
  rw [altBlock]
  exact Finsupp.support_onFinset_subset

/-- The alternating block of length `L` has `‖v‖²_h = h L`. -/
theorem gridNormSq_altBlock (h : ℝ) (L : ℕ) : gridNormSq h (altBlock L) = h * L := by
  rw [gridNormSq_eq_sum_of_subset h _ (support_altBlock_subset L), Finset.sum_map, pow_one]
  have h1 (j : ℕ) (hj : j ∈ Finset.range L) :
      altBlock L (Function.const (Fin 1) (j : ℤ)) ⬝ᵥ altBlock L (Function.const (Fin 1) (j : ℤ)) =
        1 := by
    rw [altBlock_const_of_lt (Finset.mem_range.1 hj)]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    exact neg_one_pow_mul_self j
  simp only [latticePt_apply]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Inside the block the forward difference quotient of the alternating block is
`-2 h⁻¹ (-1)^j`. -/
theorem fwdQuot_altBlock_apply (h : ℝ) {L j : ℕ} (hj : j + 1 < L) :
    fwdQuot h (Function.const (Fin 1) 1) (altBlock L) (Function.const (Fin 1) (j : ℤ)) =
      fun _ ↦ -(2 * h⁻¹ * (-1 : ℝ) ^ j) := by
  have hadd : Function.const (Fin 1) (j : ℤ) + Function.const (Fin 1) 1 =
      Function.const (Fin 1) ((j + 1 : ℕ) : ℤ) := by
    funext i
    simp
  rw [fwdQuot_apply, hadd, altBlock_const_of_lt hj, altBlock_const_of_lt (by omega)]
  funext c
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_succ]
  ring

/-- Inside the block the forward difference quotient of the alternating block has squared length
`(2 h⁻¹)²`. -/
theorem fwdQuot_altBlock_dotProduct_self (h : ℝ) {L j : ℕ} (hj : j + 1 < L) :
    fwdQuot h (Function.const (Fin 1) 1) (altBlock L) (Function.const (Fin 1) (j : ℤ)) ⬝ᵥ
        fwdQuot h (Function.const (Fin 1) 1) (altBlock L) (Function.const (Fin 1) (j : ℤ)) =
      (2 * h⁻¹) ^ 2 := by
  rw [fwdQuot_altBlock_apply h hj]
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
  linear_combination (2 * h⁻¹) ^ 2 * neg_one_pow_mul_self j

/-- The alternating block of length `L` has `‖D₊ v‖²_h ≥ h (L - 1) (2 h⁻¹)²`. -/
theorem le_gridNormSq_fwdQuot_altBlock {h : ℝ} (hh : 0 ≤ h) (L : ℕ) :
    h * ((L - 1 : ℕ) * (2 * h⁻¹) ^ 2) ≤
      gridNormSq h (fwdQuot h (Function.const (Fin 1) 1) (altBlock L)) := by
  classical
  set T := (Finset.range (L - 1)).map latticePt
  set w := fwdQuot h (Function.const (Fin 1) 1) (altBlock L)
  rw [gridNormSq_eq_sum_of_subset h w (Finset.subset_union_left (s₂ := T)), pow_one]
  refine mul_le_mul_of_nonneg_left ?_ hh
  have hT : ∑ k ∈ T, w k ⬝ᵥ w k = ∑ _j ∈ Finset.range (L - 1), (2 * h⁻¹) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [latticePt_apply]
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
    ∃ v : State 1 1,
      c * gridNormSq h v < gridNormSq h (fwdQuot h (Function.const (Fin 1) 1) v) := by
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
  -- `c L < (L - 1) a` is linear in the products `c L` and `a L`, since `c < a`.
  have hcL : c * L < ((L : ℝ) - 1) * a := by linarith
  calc c * (h * L) = h * (c * L) := by ring
    _ < h * (((L : ℝ) - 1) * a) := mul_lt_mul_of_pos_left hcL hh

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
