/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Fin

/-!
# The gap of the target discrete-series parameter

The undoubled target row has a consecutive stem and a tail with step `2g`. If the first tail
entry is at least `2g` below the stem, a choice of signs that is constant on the stem makes the
*doubled* row a parameter with gap `2g` in odd rank. This covers both the alternating signs of
the base space and the single-cut signs of the descent spaces, so that the same row can be
used for their discrete-series types.

The sign patterns, descent sign count and gap assertions follow `New.Data.signsW`,
`New.Data.negCount_signsW`, `New.Data.hasGap_signsY_paramW` and `New.Data.hasGap_paramW` in
`grh/src/New/UpperBound/Objects/{LabelsAndIndexTypes,Rows}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

namespace TauCeti.OneSidedBound

open DiscreteSeries Finset

/-- In odd rank the doubled target row has gap `2g` for every choice of signs that is
constant on the stem, provided the stem is separated from the tail. -/
theorem hasGap_targetParameter {r k κ g : ℕ} (hr : Odd r) (hg : 0 < g)
    (hκ : k ≤ k / 2 + κ + 1) {s : Fin r → ℤˣ}
    (hstem : ∀ i j : Fin r, i.val + 1 < k → j.val + 1 < k → s i = s j) :
    HasGap (2 * g) s (fun i ↦ 2 * targetParameter k κ g i.val) := by
  have hanti : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨hg, fun _ ↦ by omega⟩
  have hordered (i j : Fin r) (hij : i < j) (hne : s i ≠ s j) :
      (2 : ℤ) * ↑(2 * g) ≤ |2 * targetParameter k κ g i.val - 2 * targetParameter k κ g j.val| := by
    have hj : k ≤ j.val + 1 := by
      by_contra! hj
      exact hne (hstem i j (lt_trans (Nat.succ_lt_succ hij) hj) hj)
    have hstep := two_mul_le_targetParameter_sub (g := g) hκ (Fin.lt_def.mp hij) hj
    refine le_trans ?_ (le_abs_self _)
    omega
  refine ⟨fun i j hij ↦ Fin.ext (hanti.injective ?_), fun i ↦ ?_, fun i j hne ↦ ?_⟩
  · exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hij
  · obtain ⟨a, ha⟩ := hr
    refine ⟨targetParameter k κ g i.val + a, ?_⟩
    simp only [Fintype.card_fin]
    omega
  · rcases lt_trichotomy i j with h | rfl | h
    · exact hordered i j h hne
    · exact (hne rfl).elim
    · rw [abs_sub_comm]
      exact hordered j i h hne.symm

/-- The base space has alternating signs after the stem; its doubled parameter has gap `2g`. -/
theorem hasGap_targetParameter_alternating {r k κ g : ℕ} (hr : Odd r) (hg : 0 < g)
    (hκ : k ≤ k / 2 + κ + 1) :
    HasGap (2 * g) (fun i : Fin r ↦ (-1 : ℤˣ) ^ (i.val + 1 - k))
      (fun i ↦ 2 * targetParameter k κ g i.val) := by
  apply hasGap_targetParameter hr hg hκ
  intro i j hi hj
  simp [Nat.sub_eq_zero_of_le hi.le, Nat.sub_eq_zero_of_le hj.le]

/-- The sign at coordinate `i` of a descent space with cut `c`: positive strictly before the
cut and negative from the cut onwards. -/
def descentCutSign (c i : ℕ) : ℤˣ :=
  if i < c then 1 else -1

/-- Coordinates strictly before the descent cut have positive sign. -/
@[simp] theorem descentCutSign_of_lt {c i : ℕ} (h : i < c) : descentCutSign c i = 1 :=
  ite_eq_left h

/-- Coordinates at or beyond the descent cut have negative sign. -/
@[simp] theorem descentCutSign_of_le {c i : ℕ} (h : c ≤ i) : descentCutSign c i = -1 :=
  ite_eq_right (not_lt.mpr h)

/-- A descent coordinate has positive sign exactly when it lies strictly before the cut. -/
theorem descentCutSign_eq_one_iff {c i : ℕ} : descentCutSign c i = 1 ↔ i < c := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [descentCutSign, ite_eq_left_iff, hne, imp_false, not_not]

/-- A descent coordinate has negative sign exactly when it lies at or beyond the cut. -/
theorem descentCutSign_eq_neg_one_iff {c i : ℕ} : descentCutSign c i = -1 ↔ c ≤ i := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  simp only [descentCutSign, ite_eq_right_iff, hne, imp_false, not_lt]

/-- At stage `m` the cut `(r + 1 - m) + m - 1` covers all `r` coordinates. -/
theorem descentCutSign_last (r m : ℕ) (i : Fin r) :
    descentCutSign ((r + 1 - m) + m - 1) i = 1 :=
  descentCutSign_of_lt (by omega)

/-- Reindexing the descent signs along `finSumFinEquiv` gives a positive block of length `c`
followed by a negative block of length `n`, preserving the original coordinate order. -/
theorem descent_cut_sign_comp_finSumFinEquiv (c n : ℕ) :
    (fun i : Fin c ⊕ Fin n ↦ if (finSumFinEquiv i).val < c then (1 : ℤˣ) else -1) =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  funext i
  cases i with
  | inl i => simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i.isLt, ite_true, Sum.elim_inl]
  | inr i =>
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.elim_inr]
      exact ite_eq_right (by omega)

/-- The number of negative signs after the descent cut is the rank minus the cut, truncated
at zero. -/
theorem card_filter_descent_cut_eq_neg_one (r c : ℕ) :
    (univ.filter (fun i : Fin r ↦ (if i.val < c then (1 : ℤˣ) else -1) = -1)).card = r - c := by
  have hneg (i : Fin r) : (if i.val < c then (1 : ℤˣ) else -1) = -1 ↔ ¬ i.val < c := by
    by_cases hi : i.val < c <;> simp [hi, (by decide : (1 : ℤˣ) ≠ -1)]
  simp_rw [hneg]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun i ↦ i.val < c)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

/-- The descent spaces assign positive signs up to a cut and negative signs thereafter. If the
cut includes the stem, their doubled parameter has gap `2g`. -/
theorem hasGap_targetParameter_cut {r k κ g c : ℕ} (hr : Odd r) (hg : 0 < g)
    (hκ : k ≤ k / 2 + κ + 1) (hc : k - 1 ≤ c) :
    HasGap (2 * g) (fun i : Fin r ↦ descentCutSign c i)
      (fun i ↦ 2 * targetParameter k κ g i.val) := by
  apply hasGap_targetParameter hr hg hκ
  intro i j hi hj
  rw [descentCutSign_of_lt (by omega : i.val < c), descentCutSign_of_lt (by omega : j.val < c)]

end TauCeti.OneSidedBound
