/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Basis indices for the two chains of theta lifts

The upper chain starts at rank `r + 1 - m` and grows by `t + 1` at each step;
the lower chain starts at rank `r` and grows by `t`. Before the last step the lower
basis consists of the upper basis followed by a string. At the last step it is
instead the upper basis that has one extra index. The equivalences preserve the
ordering within each block and fix the embedding of the last lower basis into the
last upper basis.

The block sizes follow `New.Data.indexEquivY` and `New.Data.lastIndexEquiv` in
`New/UpperBound/Objects/Rows.lean` and `New/UpperBound/Objects/Columns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

namespace TauCeti.OneSidedBound

/-- The rank inequalities at cutoff `x` ensure that subtracting the chain length from
`r + 1` does not truncate. This does not require a lower threshold on `x`. -/
theorem chainLength_le_targetRank_succ {x m r : ℕ} (hm : m ^ 2 ≤ 4 * x) (hr : x ^ 5 ≤ r) :
    m ≤ r + 1 := by
  have hsq : (4 : ℤ) * (x : ℤ) ≤ ((x : ℤ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℤ) - 1)]
  have hmx : m ≤ x + 1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) <|
    hm.trans (by exact_mod_cast hsq)
  have hxr : x ≤ r := (Nat.le_self_pow (by decide : 5 ≠ 0) x).trans hr
  exact hmx.trans (Nat.succ_le_succ hxr)

/-- Before the last lift, the lower rank is the upper rank plus the length of the string. -/
theorem lowerRank_eq_upperRank_add_string {r m j t : ℕ} (hm : m ≤ r + 1) (hj : j < m) :
    r + j * t = (r + 1 - m + j * (t + 1)) + (m - 1 - j) := by
  rw [Nat.mul_succ]
  omega

/-- After the last lift, the upper rank exceeds the lower rank by exactly one. -/
theorem lastUpperRank_eq_lowerRank_add_one {r m t : ℕ} (hm : m ≤ r + 1) :
    r + 1 - m + m * (t + 1) = r + m * t + 1 := by
  rw [Nat.mul_succ]
  omega

/-- Lower-chain basis labels before the last lift, with the upper-chain labels first
and the string last. -/
def lowerBasisEquiv {r m j t : ℕ} (hm : m ≤ r + 1) (hj : j < m) :
    Fin (r + 1 - m + j * (t + 1)) ⊕ Fin (m - 1 - j) ≃ Fin (r + j * t) :=
  finSumFinEquiv.trans (finCongr (lowerRank_eq_upperRank_add_string (t := t) hm hj).symm)

/-- Upper-chain labels keep their numerical index in the lower basis. -/
@[simp] theorem val_lowerBasisEquiv_inl {r m j t : ℕ} (hm : m ≤ r + 1) (hj : j < m)
    (i : Fin (r + 1 - m + j * (t + 1))) :
    (lowerBasisEquiv (t := t) hm hj (Sum.inl i)).val = i.val := by
  simp [lowerBasisEquiv]

/-- The string starts immediately after the upper-chain labels. -/
@[simp] theorem val_lowerBasisEquiv_inr {r m j t : ℕ} (hm : m ≤ r + 1) (hj : j < m)
    (i : Fin (m - 1 - j)) :
    (lowerBasisEquiv (t := t) hm hj (Sum.inr i)).val = r + 1 - m + j * (t + 1) + i.val := by
  simp [lowerBasisEquiv]

/-- At the last lift, enumerate the upper labels by the lower labels and one extra label. -/
def lastUpperBasisEquiv {r m t : ℕ} (hm : m ≤ r + 1) :
    Fin (r + m * t) ⊕ Fin 1 ≃ Fin (r + 1 - m + m * (t + 1)) :=
  finSumFinEquiv.trans (finCongr (lastUpperRank_eq_lowerRank_add_one (t := t) hm).symm)

/-- The final lower-chain labels are the initial segment of the final upper basis. -/
@[simp] theorem val_lastUpperBasisEquiv_inl {r m t : ℕ} (hm : m ≤ r + 1)
    (i : Fin (r + m * t)) : (lastUpperBasisEquiv (t := t) hm (Sum.inl i)).val = i.val := by
  simp [lastUpperBasisEquiv]

/-- The extra label at the last lift is the last upper-chain label. -/
@[simp] theorem val_lastUpperBasisEquiv_inr {r m t : ℕ} (hm : m ≤ r + 1) (i : Fin 1) :
    (lastUpperBasisEquiv (t := t) hm (Sum.inr i)).val = r + m * t := by
  simp [lastUpperBasisEquiv, Fin.fin_one_eq_zero i]

end TauCeti.OneSidedBound
