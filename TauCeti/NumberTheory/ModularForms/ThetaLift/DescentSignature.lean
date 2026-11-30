/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ModularForms.ThetaLift.RowGap

/-!
# Signatures of the descent-pair sources

The diagonal signs of a descent-pair source consist of an initial positive block and a
negative tail. On admissible data the negative tail loses exactly one coordinate at each
step and is empty at the last step. The block description retains the numbering of the
original basis, so it can also be used to restrict to either signed coordinate subspace.

The signs and their count are those of `New.Data.signsW` and `New.Data.negCount_signsW` in
`New/UpperBound/Objects/{LabelsAndIndexTypes,Rows}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- On the concatenation of a block of length `k + j - 1` and a tail of length `n`, the
signs of the descent-pair source are constant on each block. -/
theorem descentPairSign_comp_finSumFinEquiv (k j n : ℕ) :
    (fun i : Fin (k + j - 1) ⊕ Fin n ↦ descentPairSign k j (finSumFinEquiv i)) =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  funext i
  cases i with
  | inl i =>
      have hi := i.isLt
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, descentPairSign_apply]
      exact ite_eq_left (by omega)
  | inr i =>
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, descentPairSign_apply]
      exact ite_eq_right (by omega)

/-- The number of negative signs is the rank minus the positive cutoff, truncated at zero. -/
theorem card_filter_descentPairSign_eq_neg_one (r k j : ℕ) :
    (univ.filter (fun i : Fin r ↦ descentPairSign k j i = -1)).card = r - (k + j - 1) := by
  have hneg (i : Fin r) :
      descentPairSign k j i = -1 ↔ ¬ (i : ℕ) < k + j - 1 := by
    rw [descentPairSign_apply]
    split_ifs with hi <;> simp <;> omega
  simp_rw [hneg]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun i : Fin r ↦ (i : ℕ) < k + j - 1)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

namespace AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ}

/-- The source of descent pair `j` has `m - j` negative signs for the admissible chain
of length `m`. No stage bound is needed for the formula with truncated subtraction. -/
theorem card_filter_descentPairSign_eq_neg_one (D : AdmissibleData P C x) (j : ℕ) :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    (univ.filter (fun i : Fin r ↦ descentPairSign (r + 1 - m) j i = -1)).card = m - j := by
  intro m r
  have hxr : x ≤ r := (Nat.le_self_pow (by decide) x).trans D.rank_mem.1
  have hr : 1 < r := one_lt_pow₀ (by decide) D.e'_pos.ne'
  have hm : (m : ℝ) ≤ 2 * √(x : ℝ) := by
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
  have hs : 2 * √(x : ℝ) < (r : ℝ) + 1 := by
    have hxr' : (x : ℝ) ≤ r := by exact_mod_cast hxr
    have hr' : (1 : ℝ) < r := by exact_mod_cast hr
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]
    nlinarith only [hxr', sq_pos_of_pos (sub_pos.mpr hr')]
  have hmr : m < r + 1 := by exact_mod_cast hm.trans_lt hs
  rw [OneSidedBound.card_filter_descentPairSign_eq_neg_one]
  omega

/-- All diagonal signs are positive exactly at or beyond the final step. In particular the
last descent-pair source is standard. -/
theorem forall_descentPairSign_eq_one_iff (D : AdmissibleData P C x) (j : ℕ) :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    (∀ i : Fin r, descentPairSign (r + 1 - m) j i = 1) ↔ m ≤ j := by
  intro m r
  have hcount : (univ.filter (fun i : Fin r ↦ descentPairSign (r + 1 - m) j i = -1)).card =
      m - j := D.card_filter_descentPairSign_eq_neg_one j
  rw [← Nat.sub_eq_zero_iff_le, ← hcount, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ, true_implies]
  exact forall_congr' fun i ↦ (Int.units_eq_one_or (descentPairSign (r + 1 - m) j i)).elim
    (fun h ↦ by rw [h]; decide) (fun h ↦ by rw [h]; decide)

end AdmissibleData
end TauCeti.OneSidedBound
