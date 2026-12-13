/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.LogCalabiYau.CycleTropicalization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order

/-!
# Corner blow-ups of cycle pairs

This module formalises corner blow-ups of cycle pairs (`cornerBlowup`, `cornerBlowupEquiv`,
`cornerBlowupHomeomorph`) and proves:
* Every corner blow-up (for all `n ≥ 1`, including `n = 1` where the strict transform square drops
  by `4`) preserves `monodromy` up to conjugacy in `SL(2, ℤ)` (`isConj_monodromy_cornerBlowup`).
* `cornerBlowupEquiv` identifies the two split cones with the lower `{b ≤ a}` and upper `{a ≤ b}`
  half-cone sectors of the blown-up cone (`cornerBlowupEquiv_image_cone_self`,
  `cornerBlowupEquiv_image_cone_succ`), and upgrades to a homeomorphism `cornerBlowupHomeomorph`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, Lemma 1.6.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section CornerBlowup

/-- Index map from the subdivided cycle `ZMod (n + 1)` to `ZMod n`, collapsing the new ray
`k + 1` onto `k`. -/
@[expose] def cornerShiftDown {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) : ZMod n :=
  if j.val ≤ k.val then (j.val : ZMod n) else ((j.val - 1 : ℕ) : ZMod n)

/-- Index inclusion from `ZMod n` into `ZMod (n + 1)`, skipping the new ray `k + 1`. -/
@[expose] def cornerShiftUp {n : ℕ} (k : Fin n) (i : ZMod n) : ZMod (n + 1) :=
  if i.val ≤ k.val then (i.val : ZMod (n + 1)) else ((i.val + 1 : ℕ) : ZMod (n + 1))

theorem cornerShiftDown_val {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) :
    (cornerShiftDown k j).val = if j.val ≤ k.val then j.val else j.val - 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hj := ZMod.val_lt j
  dsimp only [cornerShiftDown]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

theorem cornerShiftUp_val {n : ℕ} (k : Fin n) (i : ZMod n) :
    (cornerShiftUp k i).val = if i.val ≤ k.val then i.val else i.val + 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hi := ZMod.val_lt i
  dsimp only [cornerShiftUp]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

@[simp]
theorem cornerShiftUp_cornerShiftDown {n : ℕ} (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val ≠ k.val + 1) : cornerShiftUp k (cornerShiftDown k j) = j := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  apply ZMod.val_injective; rw [cornerShiftUp_val, cornerShiftDown_val]; split_ifs <;> omega

@[simp]
theorem cornerShiftDown_cornerShiftUp {n : ℕ} (k : Fin n) (i : ZMod n) :
    cornerShiftDown k (cornerShiftUp k i) = i := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  apply ZMod.val_injective; rw [cornerShiftDown_val, cornerShiftUp_val]; split_ifs <;> omega

theorem cornerShiftUp_val_ne {n : ℕ} (k : Fin n) (i : ZMod n) :
    (cornerShiftUp k i).val ≠ k.val + 1 := by
  rw [cornerShiftUp_val]; split_ifs <;> omega

/-- The self-intersection sequence obtained by blowing up the node between components `k` and
`k + 1` in a cycle of length `n ≥ 1`. For an irreducible nodal curve (`n = 1`), the strict
transform has self-intersection `d 0 - 4` and the exceptional curve has `-1`. -/
@[expose] def cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) (j : ZMod (n + 1)) : ℤ :=
  if n = 1 then
    if j.val = 1 then -1 else d 0 - 4
  else if j.val = k.val + 1 then -1
  else
    let base := d (cornerShiftDown k j)
    if j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2 then base - 1 else base

@[simp] theorem cornerBlowup_one_zero (d : ZMod 1 → ℤ) (k : Fin 1) :
    cornerBlowup d k 0 = d 0 - 4 := by simp [cornerBlowup]
@[simp] theorem cornerBlowup_one_one (d : ZMod 1 → ℤ) (k : Fin 1) :
    cornerBlowup d k 1 = -1 := by simp [cornerBlowup, ZMod.val_one]

theorem cornerBlowup_of_ne {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val ≠ k.val + 1) (h1 : j ≠ (k.val : ZMod (n + 1)))
    (h2 : j ≠ (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (cornerShiftDown k j) := by
  simp [cornerBlowup, show n ≠ 1 by omega, hj, h1, h2]

private lemma cornerBlowup_of_mem {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {j : ZMod (n + 1)} (hj : j.val ≠ k.val + 1)
    (h : j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (cornerShiftDown k j) - 1 := by
  simp [cornerBlowup, show n ≠ 1 by omega, hj, h]

@[simp]
theorem cornerBlowup_apply_self {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k (k.val : ZMod (n + 1)) = d (k.val : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  rw [cornerBlowup_of_mem hn d k (by rw [h0]; omega) (Or.inl rfl), cornerShiftDown, h0]
  split_ifs <;> [rfl; omega]

@[simp]
theorem cornerBlowup_apply_add_one {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k ((k.val : ZMod (n + 1)) + 1) = -1 := by
  have hk1 : (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) := by
    rw [Nat.cast_add, Nat.cast_one]
  have h1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [hk1, ZMod.val_natCast_of_lt (by omega)]
  simp [cornerBlowup, show n ≠ 1 by omega, h1]

@[simp]
theorem cornerBlowup_apply_add_two {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k ((k.val : ZMod (n + 1)) + 2) = d ((k.val : ZMod n) + 1) - 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
  · have hcast2 : (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.cast_add, Nat.cast_ofNat]
    have h2 : ((k.val : ZMod (n + 1)) + 2).val = k.val + 2 := by
      rw [hcast2, ZMod.val_natCast_of_lt (by omega)]
    have hcast : ((k.val + 2 - 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by
      rw [show k.val + 2 - 1 = k.val + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [cornerBlowup_of_mem hn d k (by rw [h2]; omega) (Or.inr rfl), cornerShiftDown, h2]
    split_ifs <;> [omega; rw [hcast]]
  · have heq : (k.val : ZMod (n + 1)) + 2 = 0 := by
      rw [hk, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      calc (n : ZMod (n + 1)) - 1 + 2 = (n + 1 : ℕ) := by rw [Nat.cast_add, Nat.cast_one]; ring
        _ = 0 := ZMod.natCast_self (n + 1)
    have hk0 : (k.val : ZMod n) + 1 = 0 := by
      rw [hk]; simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [cornerBlowup_of_mem hn d k (by rw [heq, ZMod.val_zero]; omega) (Or.inr rfl), heq, hk0,
      cornerShiftDown, ZMod.val_zero]
    split_ifs <;> [simp; omega]

theorem cornerBlowup_eq_lt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 < n)
    {m : ℕ} (hm : m < k.val) : cornerBlowup d k m = d m := by
  have hm1 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) := fun h => by
    have := (ZMod.natCast_eq_natCast_iff' m k.val (n + 1)).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have hm2 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) + 2 := fun h => by
    rw [show (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) by norm_cast] at h
    have := (ZMod.natCast_eq_natCast_iff' m (k.val + 2) (n + 1)).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  rw [cornerBlowup_of_ne hn d k (by rw [ZMod.val_natCast_of_lt (by omega)]; omega) hm1 hm2,
    cornerShiftDown, ZMod.val_natCast_of_lt (by omega)]
  split_ifs <;> [rfl; omega]

theorem cornerBlowup_eq_gt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 < n)
    {m : ℕ} (hm₁ : k.val + 2 < m) (hm₂ : m < n + 1) :
    cornerBlowup d k m = d ((m - 1 : ℕ) : ZMod n) := by
  have hm1 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) := fun h => by
    have := (ZMod.natCast_eq_natCast_iff' m k.val (n + 1)).mp h
    rw [Nat.mod_eq_of_lt hm₂, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hm2 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) + 2 := fun h => by
    rw [show (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) by norm_cast] at h
    have := (ZMod.natCast_eq_natCast_iff' m (k.val + 2) (n + 1)).mp h
    rw [Nat.mod_eq_of_lt hm₂, Nat.mod_eq_of_lt (by omega)] at this; omega
  rw [cornerBlowup_of_ne hn d k (by rw [ZMod.val_natCast_of_lt hm₂]; omega) hm1 hm2,
    cornerShiftDown, ZMod.val_natCast_of_lt hm₂]
  split_ifs <;> [omega; rfl]

/-- Corner blow-up at a non-final index `k` preserves `monodromy` literally. -/
theorem monodromy_cornerBlowup_of_lt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) : monodromy (cornerBlowup d k) = monodromy d := by
  have hwt (f : ZMod n → ℤ) (i : ZMod n) : affineWeight f i = f i :=
    affineWeight_of_ne_one (by omega) f i
  have hwt' (j : ZMod (n + 1)) : affineWeight (cornerBlowup d k) j = cornerBlowup d k j :=
    affineWeight_of_ne_one (by omega) _ j
  have hleft : devMatrix (cornerBlowup d k) k.val = devMatrix d k.val :=
    devMatrix_congr k.val fun m hm => by rw [hwt', hwt]; exact cornerBlowup_eq_lt hn d hk hm
  have htail :
      devMatrix (fun j => cornerBlowup d k (j + ((k.val + 3 : ℕ) : ZMod (n + 1))))
          (n - (k.val + 2)) =
        devMatrix (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
    refine devMatrix_congr (n - (k.val + 2)) fun m hm => ?_
    rw [affineWeight_shift, affineWeight_shift, hwt', hwt]
    have hsub : k.val + 3 + m - 1 = k.val + 2 + m := by omega
    simpa [Nat.cast_add, hsub] using
      cornerBlowup_eq_gt hn d hk (m := k.val + 3 + m) (by omega) (by omega)
  have hk1 : ((k.val + 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by norm_cast
  have hk2 : ((k.val + 2 : ℕ) : ZMod (n + 1)) = (k.val : ZMod (n + 1)) + 2 := by norm_cast
  calc monodromy (cornerBlowup d k)
      = devMatrix (cornerBlowup d k) (k.val + 3 + (n - (k.val + 2))) :=
        (monodromy_def _).trans (congrArg (devMatrix _) (by omega))
    _ = devMatrix d k.val * (stepMatrix (d k.val - 1) * stepMatrix (-1) *
          stepMatrix (d ((k.val : ZMod n) + 1) - 1)) *
          devMatrix (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
        rw [devMatrix_add, htail, show k.val + 3 = (k.val + 2) + 1 by omega, devMatrix_succ,
          show k.val + 2 = (k.val + 1) + 1 by omega, devMatrix_succ, devMatrix_succ, hleft]
        simp only [hwt', Nat.cast_add, Nat.cast_one, cornerBlowup_apply_self hn,
          cornerBlowup_apply_add_one hn, hk2, cornerBlowup_apply_add_two hn, mul_assoc]
    _ = devMatrix d k.val * (stepMatrix (d k.val) * stepMatrix (d ((k.val : ZMod n) + 1))) *
          devMatrix (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
        rw [stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one]
    _ = monodromy d := by
        rw [(monodromy_def _).trans
          (congrArg (devMatrix d) (by omega : n = k.val + 2 + (n - (k.val + 2)))),
          devMatrix_add, show k.val + 2 = (k.val + 1) + 1 by omega, devMatrix_succ, devMatrix_succ]
        simp only [hwt, mul_assoc, hk1]

private lemma cornerBlowup_add_one_last_lt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) (hk_eq : (k.val : ZMod (n + 1)) + 2 = 0) {j : ZMod (n + 1)}
    (hlt : j.val < n - 2) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have : NeZero n := ⟨by omega⟩
  have hj1 : (j + 1).val = j.val + 1 :=
    Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
  have hjc : j = (j.val : ZMod (n + 1)) := (ZMod.natCast_zmod_val j).symm
  have hj1c : j + 1 = ((j.val + 1 : ℕ) : ZMod (n + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hcast_ne {a b : ℕ} (ha : a < n + 1) (hb : b < n + 1) (hab : a ≠ b) :
      (a : ZMod (n + 1)) ≠ (b : ZMod (n + 1)) := fun h => by
    have he := (ZMod.natCast_eq_natCast_iff' a b (n + 1)).mp h
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he; exact hab he
  have hn1 : j + 1 ≠ (k.val : ZMod (n + 1)) := by
    rw [hj1c, hk]; exact hcast_ne (by omega) (by omega) (by omega)
  have hn2 : j + 1 ≠ (k.val : ZMod (n + 1)) + 2 := by
    rw [hk_eq, ← Nat.cast_zero, hj1c]; exact hcast_ne (by omega) (by omega) (by omega)
  have hn3 : j ≠ ((n - 2 : ℕ) : ZMod (n + 1)) := by
    rw [hjc]; exact hcast_ne (by omega) (by omega) (by omega)
  have hn4 : j ≠ ((n - 2 : ℕ) : ZMod (n + 1)) + 2 := by
    rw [show ((n - 2 : ℕ) : ZMod (n + 1)) + 2 = (n : ZMod (n + 1)) by
      rw [Nat.cast_sub hn]; push_cast; ring, hjc]
    exact hcast_ne (by omega) (by omega) (by omega)
  have hsd1 : cornerShiftDown k (j + 1) = ((j.val + 1 : ℕ) : ZMod n) := by
    dsimp only [cornerShiftDown]; rw [hj1]; split_ifs <;> [rfl; omega]
  have hsd2 : cornerShiftDown ⟨n - 2, by omega⟩ j = (j.val : ZMod n) := by
    dsimp only [cornerShiftDown]; split_ifs <;> [rfl; omega]
  rw [cornerBlowup_of_ne hn d k (by omega) hn1 hn2,
    cornerBlowup_of_ne hn _ ⟨n - 2, by omega⟩ (by dsimp; omega) hn3 hn4, hsd1, hsd2]; norm_cast

private lemma cornerBlowup_add_one_last {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) (j : ZMod (n + 1)) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have : NeZero n := ⟨by omega⟩
  have hj : j.val < n + 1 := ZMod.val_lt j
  have hk_eq : (k.val : ZMod (n + 1)) + 2 = 0 := by
    rw [hk, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
    rw [show (n : ZMod (n + 1)) - 1 + 2 = ((n + 1 : ℕ) : ZMod (n + 1)) by push_cast; ring,
      ZMod.natCast_self]
  by_cases hjn : j.val = n
  · have hj0 : j + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val j, hjn, ← Nat.cast_succ, ZMod.natCast_self]
    have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) + 2 := by
      rw [← ZMod.natCast_zmod_val j, hjn, Nat.cast_sub hn]; ring
    have hn10 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have hL : cornerBlowup d k (j + 1) = d 0 - 1 := by
      rw [hj0, cornerBlowup_of_mem hn d k (by rw [ZMod.val_zero]; omega) (Or.inr hk_eq.symm),
        cornerShiftDown, ZMod.val_zero]; split_ifs <;> simp
    have hR : cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j = d 0 - 1 := by
      rw [cornerBlowup_of_mem hn _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inr hj_eq),
        cornerShiftDown]; dsimp only; split_ifs <;> [omega; simp [hjn, hn10]]
    exact hL.trans hR.symm
  · have hj1 : (j + 1).val = j.val + 1 :=
      Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
    by_cases hjm1 : j.val = n - 1
    · dsimp only [cornerBlowup]; split_ifs <;> omega
    · by_cases hjm2 : j.val = n - 2
      · have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) := by
          simpa [hjm2] using (ZMod.natCast_zmod_val j).symm
        have hj1_eq : j + 1 = (k.val : ZMod (n + 1)) := by
          rw [hj_eq, hk, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]; ring
        have hcast : ((n - 2 : ℕ) : ZMod n) + 1 = ((n - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]; ring
        have hL : cornerBlowup d k (j + 1) = d ((n - 1 : ℕ) : ZMod n) - 1 := by
          rw [cornerBlowup_of_mem hn d k (by omega) (Or.inl hj1_eq), cornerShiftDown]
          split_ifs <;> [simp [hj1, hjm2, show n - 2 + 1 = n - 1 by omega]; omega]
        have hR : cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j =
            d ((n - 1 : ℕ) : ZMod n) - 1 := by
          rw [cornerBlowup_of_mem hn _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inl hj_eq),
            cornerShiftDown]; dsimp only; split_ifs <;> [simp [hjm2, hcast]; omega]
        exact hL.trans hR.symm
      · exact cornerBlowup_add_one_last_lt hn d k hk hk_eq (by omega)

/-- Corner blow-up of a self-nodal curve (`n = 1`) conjugates the monodromy by
`cornerLowerMatrix`. -/
theorem monodromy_cornerBlowup_one (d : ZMod 1 → ℤ) (k : Fin 1) :
    cornerLowerMatrix * monodromy (cornerBlowup d k) * cornerLowerMatrix⁻¹ = monodromy d := by
  simp only [monodromy_def, devMatrix_succ, devMatrix_zero, one_mul, affineWeight_of_ne_one
    (by decide : (2 : ℕ) ≠ 1), affineWeight_one, cornerBlowup_one_zero, cornerBlowup_one_one,
    Nat.cast_zero, Nat.cast_one]
  exact cornerLowerMatrix_mul_stepMatrix_sub_four_mul_stepMatrix_neg_one (d 0)

/-- Corner blow-up preserves the monodromy up to conjugacy in `SL(2, ℤ)` for every `n ≥ 1`. -/
theorem isConj_monodromy_cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    IsConj (monodromy (cornerBlowup d k)) (monodromy d) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact absurd k.pos (by omega)
  · exact isConj_iff.mpr ⟨cornerLowerMatrix, monodromy_cornerBlowup_one d k⟩
  · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
    · rw [monodromy_cornerBlowup_of_lt hn2 d (by omega)]
    · let dRot : ZMod n → ℤ := fun i => d (i + 1)
      let k' : Fin n := ⟨n - 2, by omega⟩
      have hrot : (fun j => cornerBlowup d k (j + 1)) = cornerBlowup dRot k' :=
        funext (cornerBlowup_add_one_last hn2 d k hk)
      have hc1 := isConj_monodromy_rotate (cornerBlowup d k)
      rw [hrot, monodromy_cornerBlowup_of_lt hn2 dRot (by dsimp [k']; omega)] at hc1
      exact hc1.trans (isConj_monodromy_rotate d).symm

section Equiv

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private def cornerBlowupFwd (k : Fin n) : CycleConePoint (n + 1) R → CycleConePoint n R
  | .origin => .origin
  | .ray j r =>
    if j.val = k.val + 1 then .interior (k.val : ZMod n) r r else .ray (cornerShiftDown k j) r
  | .interior j a b =>
    if j.val = k.val then
      .interior (k.val : ZMod n) ⟨a.val + b.val, add_pos a.property b.property⟩ b
    else if j.val = k.val + 1 then
      .interior (k.val : ZMod n) a ⟨a.val + b.val, add_pos a.property b.property⟩
    else .interior (cornerShiftDown k j) a b

private def cornerBlowupInv (k : Fin n) : CycleConePoint n R → CycleConePoint (n + 1) R
  | .origin => .origin
  | .ray i r => .ray (cornerShiftUp k i) r
  | .interior i x y =>
    if i.val = k.val then
      if hxy : x.val < y.val then
        .interior ((k.val : ZMod (n + 1)) + 1) x ⟨y.val - x.val, sub_pos.mpr hxy⟩
      else if hyx : y.val < x.val then
        .interior (k.val : ZMod (n + 1)) ⟨x.val - y.val, sub_pos.mpr hyx⟩ y
      else .ray ((k.val : ZMod (n + 1)) + 1) x
    else .interior (cornerShiftUp k i) x y

private lemma cornerBlowupInv_cornerBlowupFwd (k : Fin n) (p : CycleConePoint (n + 1) R) :
    cornerBlowupInv k (cornerBlowupFwd k p) = p := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hkval : (k.val : ZMod n).val = k.val := ZMod.val_natCast_of_lt k.isLt
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  have hcast1 : (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) := by norm_cast
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [hcast1, ZMod.val_natCast_of_lt (by omega)]
  cases p with
  | origin => rfl
  | ray j r =>
    dsimp only [cornerBlowupFwd]; split_ifs with h1
    · have hjv : (k.val : ZMod (n + 1)) + 1 = j := ZMod.val_injective (n + 1) (by rw [hk1, h1])
      simp [cornerBlowupInv, hkval, hjv]
    · simp only [cornerBlowupInv, cornerShiftUp_cornerShiftDown k h1]
  | interior j a b =>
    dsimp only [cornerBlowupFwd]; split_ifs with h1 h2
    · have hgt : b.val < a.val + b.val := by linarith [a.property]
      have hlt : ¬ a.val + b.val < b.val := not_lt.mpr hgt.le
      have hjv : (k.val : ZMod (n + 1)) = j := ZMod.val_injective (n + 1) (by rw [hk0, h1])
      simp [cornerBlowupInv, hkval, hlt, hgt, hjv]
    · have hlt : a.val < a.val + b.val := by linarith [b.property]
      have hjv : (k.val : ZMod (n + 1)) + 1 = j := ZMod.val_injective (n + 1) (by rw [hk1, h2])
      simp [cornerBlowupInv, hkval, hlt, hjv]
    · have hne : (cornerShiftDown k j).val ≠ k.val := by
        rw [cornerShiftDown_val]; split_ifs <;> omega
      simp [cornerBlowupInv, hne, cornerShiftUp_cornerShiftDown k h2]

private lemma cornerBlowupFwd_cornerBlowupInv (k : Fin n) (p : CycleConePoint n R) :
    cornerBlowupFwd k (cornerBlowupInv k p) = p := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  cases p with
  | origin => rfl
  | ray i r => simp [cornerBlowupInv, cornerBlowupFwd, cornerShiftUp_val_ne k i]
  | interior i x y =>
    have hki (h : i.val = k.val) : (k.val : ZMod n) = i := by rw [← h, ZMod.natCast_zmod_val]
    have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
    have hcast1 : (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) := by norm_cast
    have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
      rw [hcast1, ZMod.val_natCast_of_lt (by omega)]
    dsimp only [cornerBlowupInv]; split_ifs with h1 h2 h3
    · simp [cornerBlowupFwd, hk1, hki h1]
    · simp [cornerBlowupFwd, hk0, hki h1]
    · have hxy : x = y := Subtype.ext (le_antisymm (not_lt.mp h3) (not_lt.mp h2))
      simp [cornerBlowupFwd, hk1, hki h1, hxy]
    · have hne0 : (cornerShiftUp k i).val ≠ k.val := by
        rw [cornerShiftUp_val]; split_ifs <;> omega
      simp [cornerBlowupFwd, hne0, cornerShiftUp_val_ne k i]

/-- A corner blow-up identifies the subdivided cone complex bijectively with the original one. -/
noncomputable def cornerBlowupEquiv (k : Fin n) :
    CycleConePoint (n + 1) R ≃ CycleConePoint n R where
  toFun := cornerBlowupFwd k
  invFun := cornerBlowupInv k
  left_inv := cornerBlowupInv_cornerBlowupFwd k
  right_inv := cornerBlowupFwd_cornerBlowupInv k

@[simp] theorem cornerBlowupEquiv_origin (k : Fin n) :
    cornerBlowupEquiv (R := R) k .origin = .origin := (rfl)
@[simp] theorem cornerBlowupEquiv_symm_origin (k : Fin n) :
    (cornerBlowupEquiv (R := R) k).symm .origin = .origin := (rfl)
@[simp] theorem cornerBlowupEquiv_symm_ray (k : Fin n) (i : ZMod n) (r : {x : R // 0 < x}) :
    (cornerBlowupEquiv (R := R) k).symm (.ray i r) = .ray (cornerShiftUp k i) r := (rfl)
@[simp] theorem cornerBlowupEquiv_ray_succ (k : Fin n) (r : {x : R // 0 < x}) :
    cornerBlowupEquiv (R := R) k (.ray ((k.val : ZMod (n + 1)) + 1) r) =
      .interior (k.val : ZMod n) r r := by
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [show (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  simp [cornerBlowupEquiv, cornerBlowupFwd, hk1]
@[simp] theorem cornerBlowupEquiv_ray_of_ne (k : Fin n) {j : ZMod (n + 1)} (hj : j.val ≠ k.val + 1)
    (r : {x : R // 0 < x}) :
    cornerBlowupEquiv (R := R) k (.ray j r) = .ray (cornerShiftDown k j) r := by
  simp [cornerBlowupEquiv, cornerBlowupFwd, hj]
@[simp] theorem cornerBlowupEquiv_interior_self (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val = k.val) (a b : {x : R // 0 < x}) :
    cornerBlowupEquiv k (.interior j a b) =
      .interior (k.val : ZMod n) ⟨a.val + b.val, add_pos a.property b.property⟩ b := by
  simp [cornerBlowupEquiv, cornerBlowupFwd, hj]
@[simp] theorem cornerBlowupEquiv_interior_succ (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val = k.val + 1) (a b : {x : R // 0 < x}) :
    cornerBlowupEquiv k (.interior j a b) =
      .interior (k.val : ZMod n) a ⟨a.val + b.val, add_pos a.property b.property⟩ := by
  simp [cornerBlowupEquiv, cornerBlowupFwd, hj]
@[simp] theorem cornerBlowupEquiv_interior_of_ne (k : Fin n) {j : ZMod (n + 1)}
    (hj0 : j.val ≠ k.val) (hj1 : j.val ≠ k.val + 1) (a b : {x : R // 0 < x}) :
    cornerBlowupEquiv k (.interior j a b) = .interior (cornerShiftDown k j) a b := by
  simp [cornerBlowupEquiv, cornerBlowupFwd, hj0, hj1]

theorem cornerBlowupEquiv_coneMk_of_ne (k : Fin n) {j : ZMod (n + 1)}
    (hj0 : j.val ≠ k.val) (hj1 : j.val ≠ k.val + 1) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (cornerShiftDown k j) a b ha hb := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hjlt := ZMod.val_lt j
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, hj0, hj1]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, hj1]
  · have hsucc_ne : (j + 1).val ≠ k.val + 1 := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hjn | hjn
      · have hj1v : (j + 1).val = j.val + 1 :=
          Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
        omega
      · have hj0' : j + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val j, hjn, ← Nat.cast_succ, ZMod.natCast_self]
        rw [hj0', ZMod.val_zero]; omega
    have hsucc_shift : cornerShiftDown k (j + 1) = cornerShiftDown k j + 1 := by
      dsimp only [cornerShiftDown]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hjn | hjn
      · have hj1v : (j + 1).val = j.val + 1 :=
          Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
        rw [hj1v]; split_ifs <;> try omega
        · rw [Nat.cast_add, Nat.cast_one]
        · rw [show j.val + 1 - 1 = j.val by omega, Nat.cast_sub (by omega : 1 ≤ j.val),
            Nat.cast_one]; ring
      · have hj0' : j + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val j, hjn, ← Nat.cast_succ, ZMod.natCast_self]
        rw [hj0', ZMod.val_zero]; split_ifs <;> try omega
        rw [hjn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel,
          ZMod.natCast_self, Nat.cast_zero]
    simp [CycleConePoint.coneMk_zero_pos _ hb0, hsucc_ne, hsucc_shift]
  · simp

@[simp] theorem cornerBlowupEquiv_coneMk_self (k : Fin n) {j : ZMod (n + 1)} (hj : j.val = k.val)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (k.val : ZMod n) (a + b) b (add_nonneg ha hb) hb := by
  have hj1 : (j + 1).val = k.val + 1 := by
    have hjv : (j + 1).val = j.val + 1 :=
      Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
    rw [hjv, hj]
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0,
      CycleConePoint.coneMk_pos_pos _ (add_pos ha0 hb0) hb0, hj]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, hj, cornerShiftDown]
  · have hj1eq : j + 1 = (k.val : ZMod (n + 1)) + 1 := by
      have hk1 : (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) := by norm_cast
      exact ZMod.val_injective (n + 1) (by rw [hj1, hk1, ZMod.val_natCast_of_lt (by omega)])
    simp [CycleConePoint.coneMk_zero_pos _ hb0, CycleConePoint.coneMk_pos_pos _ hb0 hb0, hj1eq]
  · simp

@[simp] theorem cornerBlowupEquiv_coneMk_succ (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val = k.val + 1) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (k.val : ZMod n) a (a + b) ha (add_nonneg ha hb) := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0,
      CycleConePoint.coneMk_pos_pos _ ha0 (add_pos ha0 hb0), hj]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, CycleConePoint.coneMk_pos_pos _ ha0 ha0,
      cornerBlowupEquiv, cornerBlowupFwd, hj]
  · simp only [CycleConePoint.coneMk_zero_pos _ hb0, zero_add]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
    · have hj1 : (j + 1).val = k.val + 2 := by
        have hjv : (j + 1).val = j.val + 1 :=
          Fin.val_add_one_of_lt' (n := n + 1) (i := j) (by change j.val + 1 < n + 1; omega)
        rw [hjv, hj]
      have hsd : cornerShiftDown k (j + 1) = (k.val : ZMod n) + 1 := by
        dsimp only [cornerShiftDown]; rw [hj1]; split_ifs
        · omega
        · rw [show k.val + 2 - 1 = k.val + 1 by omega, Nat.cast_add, Nat.cast_one]
      simp [hj1, hsd]
    · have hj1 : j + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val j, hj, hk, show n - 1 + 1 = n by omega, ← Nat.cast_succ,
          ZMod.natCast_self]
      have hk1 : (k.val : ZMod n) + 1 = 0 := by
        rw [hk, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
      simp [hj1, hk1, cornerShiftDown]
  · simp

theorem cornerBlowupEquiv_symm_coneMk_of_ne (k : Fin n) {i : ZMod n} (hi : i.val ≠ k.val)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cornerBlowupEquiv k).symm (CycleConePoint.coneMk i a b ha hb) =
      CycleConePoint.coneMk (cornerShiftUp k i) a b ha hb := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hlt : (cornerShiftUp k i).val ≠ k.val := by rw [cornerShiftUp_val]; split_ifs <;> omega
  exact (cornerBlowupEquiv k).symm_apply_eq.mpr
    (cornerBlowupEquiv_coneMk_of_ne k hlt (cornerShiftUp_val_ne k i) ha hb |>.trans
      (by rw [cornerShiftDown_cornerShiftUp])).symm

theorem cornerBlowupEquiv_symm_coneMk_self_of_ge (k : Fin n) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : b ≤ a) :
    (cornerBlowupEquiv k).symm (CycleConePoint.coneMk (k.val : ZMod n) a b ha hb) =
      CycleConePoint.coneMk (k.val : ZMod (n + 1)) (a - b) b (sub_nonneg.mpr hle) hb := by
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  apply (cornerBlowupEquiv k).symm_apply_eq.mpr
  rw [cornerBlowupEquiv_coneMk_self k hk0 (sub_nonneg.mpr hle) hb]; simp only [sub_add_cancel]

theorem cornerBlowupEquiv_symm_coneMk_self_of_le (k : Fin n) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : a ≤ b) :
    (cornerBlowupEquiv k).symm (CycleConePoint.coneMk (k.val : ZMod n) a b ha hb) =
      CycleConePoint.coneMk ((k.val : ZMod (n + 1)) + 1) a (b - a) ha (sub_nonneg.mpr hle) := by
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [show (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  apply (cornerBlowupEquiv k).symm_apply_eq.mpr
  rw [cornerBlowupEquiv_coneMk_succ k hk1 ha (sub_nonneg.mpr hle)]; simp only [add_sub_cancel]

/-- The image of the split cone `cone (k : ZMod (n + 1))` under `cornerBlowupEquiv k` is the
lower half-sector `{b ≤ a}` of `cone k`. -/
theorem cornerBlowupEquiv_image_cone_self (k : Fin n) :
    cornerBlowupEquiv k '' CycleConePoint.cone (R := R) (k.val : ZMod (n + 1)) =
      {p | ∃ a b ha hb, b ≤ a ∧ p = CycleConePoint.coneMk (k.val : ZMod n) a b ha hb} := by
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; rw [CycleConePoint.mem_cone_iff_exists_coneMk] at hq
    rcases hq with ⟨a, b, ha, hb, rfl⟩
    exact ⟨a + b, b, add_nonneg ha hb, hb, by linarith, cornerBlowupEquiv_coneMk_self k hk0 ha hb⟩
  · rintro ⟨a, b, ha, hb, hba, rfl⟩
    refine ⟨CycleConePoint.coneMk (k.val : ZMod (n + 1)) (a - b) b (sub_nonneg.mpr hba) hb,
      CycleConePoint.mem_cone_iff_exists_coneMk.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
    rw [cornerBlowupEquiv_coneMk_self k hk0 (sub_nonneg.mpr hba) hb]; simp only [sub_add_cancel]

/-- The image of the split cone `cone ((k : ZMod (n + 1)) + 1)` under `cornerBlowupEquiv k` is
the upper half-sector `{a ≤ b}` of `cone k`. -/
theorem cornerBlowupEquiv_image_cone_succ (k : Fin n) :
    cornerBlowupEquiv k '' CycleConePoint.cone (R := R) ((k.val : ZMod (n + 1)) + 1) =
      {p | ∃ a b ha hb, a ≤ b ∧ p = CycleConePoint.coneMk (k.val : ZMod n) a b ha hb} := by
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [show (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; rw [CycleConePoint.mem_cone_iff_exists_coneMk] at hq
    rcases hq with ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, a + b, ha, add_nonneg ha hb, by linarith, cornerBlowupEquiv_coneMk_succ k hk1 ha hb⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨CycleConePoint.coneMk ((k.val : ZMod (n + 1)) + 1) a (b - a) ha (sub_nonneg.mpr hab),
      CycleConePoint.mem_cone_iff_exists_coneMk.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
    rw [cornerBlowupEquiv_coneMk_succ k hk1 ha (sub_nonneg.mpr hab)]; simp only [add_sub_cancel]

section Homeomorph

variable [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]

omit [OrderClosedTopology R] in
private lemma continuous_cornerBlowupEquiv_coneMkPair (k : Fin n) (j : ZMod (n + 1)) :
    Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} =>
      cornerBlowupEquiv k (CycleConePoint.coneMkPair j x)) := by
  have hfst : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hsnd : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  by_cases hj0 : j.val = k.val
  · convert (CycleConePoint.continuous_coneMkPair (R := R) (k.val : ZMod n)).comp
      (Continuous.prodMk ((hfst.add hsnd).subtype_mk fun x => add_nonneg x.1.property x.2.property)
        continuous_snd) using 1
    ext x; simp [CycleConePoint.coneMkPair_apply, cornerBlowupEquiv_coneMk_self k hj0]
  · by_cases hj1 : j.val = k.val + 1
    · convert (CycleConePoint.continuous_coneMkPair (R := R) (k.val : ZMod n)).comp
        (Continuous.prodMk continuous_fst
          ((hfst.add hsnd).subtype_mk fun x => add_nonneg x.1.property x.2.property)) using 1
      ext x; simp [CycleConePoint.coneMkPair_apply, cornerBlowupEquiv_coneMk_succ k hj1]
    · convert CycleConePoint.continuous_coneMkPair (R := R) (cornerShiftDown k j) using 1
      ext x; simp [CycleConePoint.coneMkPair_apply, cornerBlowupEquiv_coneMk_of_ne k hj0 hj1]

private lemma continuous_cornerBlowupEquiv_symm_self (k : Fin n) :
    Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} =>
      (cornerBlowupEquiv k).symm (CycleConePoint.coneMkPair (k.val : ZMod n) x)) := by
  have hfst : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hsnd : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  let g₁ : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} → CycleConePoint (n + 1) R := fun x =>
    CycleConePoint.coneMkPair ((k.val : ZMod (n + 1)) + 1)
      (x.1, ⟨max (x.2.val - x.1.val) 0, le_max_right _ _⟩)
  let g₂ : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} → CycleConePoint (n + 1) R := fun x =>
    CycleConePoint.coneMkPair (k.val : ZMod (n + 1))
      (⟨max (x.1.val - x.2.val) 0, le_max_right _ _⟩, x.2)
  have hg₁ : Continuous g₁ := (CycleConePoint.continuous_coneMkPair _).comp
    (Continuous.prodMk continuous_fst (((hsnd.sub hfst).max continuous_const).subtype_mk _))
  have hg₂ : Continuous g₂ := (CycleConePoint.continuous_coneMkPair _).comp
    (Continuous.prodMk (((hfst.sub hsnd).max continuous_const).subtype_mk _) continuous_snd)
  rw [show (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} =>
      (cornerBlowupEquiv k).symm (CycleConePoint.coneMkPair (k.val : ZMod n) x)) =
      fun x => if x.1.val ≤ x.2.val then g₁ x else g₂ x from funext fun x => by
    simp only [CycleConePoint.coneMkPair_apply]; split_ifs with hle
    · simp [cornerBlowupEquiv_symm_coneMk_self_of_le k x.1.property x.2.property hle, g₁,
        max_eq_left (sub_nonneg.mpr hle)]
    · simp [cornerBlowupEquiv_symm_coneMk_self_of_ge k x.1.property x.2.property (le_of_not_ge hle),
        g₂, max_eq_left (sub_nonneg.mpr (le_of_not_ge hle))]]
  refine continuous_if_le hfst hsnd hg₁.continuousOn hg₂.continuousOn fun x hx => ?_
  simp only [g₁, g₂, CycleConePoint.coneMkPair_apply, show x.1.val = x.2.val from hx, sub_self,
    max_self]
  rw [CycleConePoint.coneMk_zero_left (k.val : ZMod (n + 1)) x.2.property, add_comm]

/-- A corner blow-up induces a homeomorphism between the subdivided and original cone
complexes. -/
noncomputable def cornerBlowupHomeomorph (k : Fin n) :
    CycleConePoint (n + 1) R ≃ₜ CycleConePoint n R where
  toEquiv := cornerBlowupEquiv k
  continuous_toFun :=
    CycleConePoint.continuous_iff_coneMkPair.mpr (continuous_cornerBlowupEquiv_coneMkPair k)
  continuous_invFun := by
    have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
    rw [CycleConePoint.continuous_iff_coneMkPair]; intro i
    by_cases hi : i.val = k.val
    · have hki : i = (k.val : ZMod n) := by rw [← hi, ZMod.natCast_zmod_val]
      subst hki; exact continuous_cornerBlowupEquiv_symm_self k
    · convert CycleConePoint.continuous_coneMkPair (R := R) (cornerShiftUp k i) using 1
      ext x; simp [CycleConePoint.coneMkPair_apply, cornerBlowupEquiv_symm_coneMk_of_ne k hi]

@[simp] theorem cornerBlowupHomeomorph_apply (k : Fin n) (p : CycleConePoint (n + 1) R) :
    cornerBlowupHomeomorph k p = cornerBlowupEquiv k p := (rfl)
@[simp] theorem cornerBlowupHomeomorph_symm_apply (k : Fin n) (p : CycleConePoint n R) :
    (cornerBlowupHomeomorph k).symm p = (cornerBlowupEquiv k).symm p := (rfl)

end Homeomorph

end Equiv

end CornerBlowup

end TauCeti.LogCalabiYau
