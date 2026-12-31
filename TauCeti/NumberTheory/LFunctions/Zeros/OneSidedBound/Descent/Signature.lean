/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Gap

/-!
# Signatures of the descent-pair sources on admissible data

The negative block loses one coordinate at each step of the chain and is empty at the last
step, so the last descent-pair source has the standard signs. This file also records the
negative-sign count (`AdmissibleData.negCount_descentPair`) and positive-sign count
(`AdmissibleData.card_signs_eq_one_descentPair`) of the `j`-th descent pair `D.descentPair ξ W j`.

The signs and their count are those of `New.Data.signsW` and `New.Data.negCount_signsW` in
`New/UpperBound/Objects/{LabelsAndIndexTypes,Rows}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Finset NumberField TauCeti.GlobalNumberFields

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ}

/-- The source of descent pair `j` has `m - j` negative signs for the admissible chain
of length `m`. No stage bound is needed for the formula with truncated subtraction. -/
theorem card_filter_descent_cut_eq_neg_one (D : AdmissibleData P C x) (j : ℕ) :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    let c := (r + 1 - m) + j - 1
    (univ.filter (fun i : Fin r ↦ (if i.val < c then (1 : ℤˣ) else -1) = -1)).card = m - j := by
  intro m r c
  have hmr : m ≤ r := D.chainLength_le_rank
  rw [OneSidedBound.card_filter_descent_cut_eq_neg_one]
  omega

/-- All diagonal signs are positive exactly at or beyond the final step. In particular the
last descent-pair source has the standard signs. -/
theorem forall_descent_cut_eq_one_iff (D : AdmissibleData P C x) (j : ℕ) :
    let m := (2 : ℕ) ^ D.e
    let r := (3 : ℕ) ^ D.e'
    (∀ i : Fin r, (if i.val < (r + 1 - m) + j - 1 then (1 : ℤˣ) else -1) = 1) ↔ m ≤ j := by
  intro m r
  rw [← Nat.sub_eq_zero_iff_le, ← D.card_filter_descent_cut_eq_neg_one j, card_eq_zero,
    filter_eq_empty_iff]
  simp only [mem_univ, true_implies]
  exact forall_congr' fun i ↦
    (Int.units_eq_one_or (if i.val < (r + 1 - m) + j - 1 then (1 : ℤˣ) else -1)).elim
      (fun h ↦ by rw [h]; decide) (fun h ↦ by rw [h]; decide)

section DescentPair

variable (D : AdmissibleData P C x) [IsCMField (P.hostField (22 * D.e))] {m : ℕ}
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

/-- The `j`-th descent pair of `D` has `2 ^ D.e - j` negative signs. -/
@[simp]
theorem negCount_descentPair (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.descentPair ξ W j).negCount = 2 ^ D.e - j := by
  rw [ThetaLift.DescentPair.negCount_def, Fintype.card_subtype,
    ← D.card_filter_descent_cut_eq_neg_one j]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, descentPair_signs,
    descentCutSign_eq_neg_one_iff]
  split_ifs with h <;> simp <;> omega

/-- The `j`-th descent pair of `D` has `(3 ^ D.e' + 1 - 2 ^ D.e) + j - 1` positive signs when
`j ≤ 2 ^ D.e`. -/
theorem card_signs_eq_one_descentPair (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) :
    Fintype.card {c // (D.descentPair ξ W j).signs c = 1} =
      (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 := by
  have hsum := (D.descentPair ξ W j).card_signs_eq_one_add_negCount
  rw [D.negCount_descentPair ξ W j, Fintype.card_fin] at hsum
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  omega

end DescentPair

end TauCeti.OneSidedBound.AdmissibleData
