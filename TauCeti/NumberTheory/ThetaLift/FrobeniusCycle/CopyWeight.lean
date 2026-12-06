/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import TauCeti.Data.ZMod.Periodic
import TauCeti.Data.ZMod.Representative

/-!
# Copy weights along Frobenius products

The weight on generic matrix variables is a row charge at one distinguished copy and a scaled
row-minus-column charge at the other copies. In an entry of a product of entrywise Frobenius
powers, the weight of a path telescopes. When the path crosses the distinguished copy, only the
potential at that crossing and the initial and final potentials survive. For cofactors the final
potentials sum to the negative of the deleted row's potential. This explains the opposite sign
of the defect at the odd letters.

The weights are those of `New.FrobeniusCycle.copyWeight` in
[grh-lean], file `New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean`, whose
weight-versus-defect comparison uses this endpoint calculation.

[grh-lean]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public noncomputable section

open Finset

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N : ℕ}
  (T : FrobeniusCycle W R N) {ι : Type*}

/-- The weight of a generic matrix entry in copy `j`, relative to copy `i`. The charge is on
rows at `i`, and on the difference between row and column elsewhere. -/
def copyEntryWeight (ρ : ι → ℝ) (i : ZMod N) (ℓ : ℕ) (j : ZMod N) (a b : ι) : ℝ :=
  (if j = i then ρ a else (T.P : ℝ) ^ (j - i).val / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ

/-- In the reference copy, only the row is charged. -/
@[simp]
theorem copyEntryWeight_self (ρ : ι → ℝ) (i : ZMod N) (ℓ : ℕ) (a b : ι) :
    T.copyEntryWeight ρ i ℓ i a b = ρ a / (T.P : ℝ) ^ ℓ := by
  simp [copyEntryWeight]

/-- In every other copy the charge is the scaled difference of row and column charges. -/
theorem copyEntryWeight_of_ne (ρ : ι → ℝ) {i j : ZMod N} (hji : j ≠ i) (ℓ : ℕ) (a b : ι) :
    T.copyEntryWeight ρ i ℓ j a b =
      ((T.P : ℝ) ^ (j - i).val / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ := by
  simp [copyEntryWeight, hji]

/-- One step contributes the change of a potential, with one correction when it is at the
reference copy. A Frobenius power of order `d` multiplies the weight by `P ^ d`. -/
private theorem copyEntryWeight_step (ρ : ι → ℝ) (i s : ZMod N) (ℓ : ℕ)
    {d : ℕ} (hd : d < N) (a b : ι) :
    let t := (s - i).val
    let L := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ / T.q
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    (T.P : ℝ) ^ d * T.copyEntryWeight ρ i ℓ (s - (d : ZMod N)) a b =
      (if t < d + 1 then H else L) * ρ a - (if t < d then H else L) * ρ b +
        if d = t then L * ρ b else 0 := by
  dsimp only
  have := T.neZero
  let t := (s - i).val
  have hP : (T.P : ℝ) ≠ 0 := by exact_mod_cast T.P_pos.ne'
  have hq : (T.q : ℝ) = (T.P : ℝ) ^ N := by rw [T.q_def, Nat.cast_pow]
  have hv : (s - (d : ZMod N) - i).val = if d ≤ t then t - d else N + t - d := by
    rw [sub_right_comm, ZMod.val_sub_eq_ite, ZMod.val_natCast_of_lt hd]
  have heq : s - (d : ZMod N) = i ↔ d = t := by
    rw [← sub_eq_zero, ← ZMod.val_eq_zero, hv]
    have : t < N := ZMod.val_lt _
    split_ifs <;> omega
  rcases lt_trichotomy d t with h | h | h
  · rw [T.copyEntryWeight_of_ne ρ (mt heq.mp h.ne), hv]
    rw [ite_eq_left h.le, ite_eq_right (by omega : ¬ t < d + 1), ite_eq_right h.not_gt,
      ite_eq_right h.ne]
    have he : d + (t - d) = t := Nat.add_sub_of_le h.le
    calc
      _ = ((T.P : ℝ) ^ (d + (t - d)) / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ := by
        rw [pow_add]; ring
      _ = _ := by rw [he]; ring
  · subst d
    rw [heq.mpr rfl, T.copyEntryWeight_self]
    dsimp only [t]
    simp only [lt_add_iff_pos_right, zero_lt_one, ite_true, lt_irrefl, ite_false]
    ring
  · rw [T.copyEntryWeight_of_ne ρ (mt heq.mp h.ne'), hv]
    rw [ite_eq_right h.not_ge, ite_eq_left (by omega : t < d + 1),
      ite_eq_left h, ite_eq_right h.ne']
    have he : d + (N + t - d) = N + t := by omega
    calc
      _ = ((T.P : ℝ) ^ (d + (N + t - d)) / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ := by
        rw [pow_add]; ring
      _ = _ := by
        rw [he, pow_add, hq]
        field_simp [hP]
        ring

/-- The weight of a path of length `m` through the product at letter `s`. The vertices `u d`
are numbered from the input column to the output row; step `d` is in copy `s - d` and its
matrix entry is raised to `P ^ d`. -/
def copyPathWeight (ρ : ι → ℝ) (i s : ZMod N) (ℓ m : ℕ) (u : ℕ → ι) : ℝ :=
  ∑ d ∈ range m, (T.P : ℝ) ^ d * T.copyEntryWeight ρ i ℓ (s - (d : ZMod N)) (u (d + 1)) (u d)

/-- Expand the path weight as the sum of its step weights. -/
theorem copyPathWeight_def (ρ : ι → ℝ) (i s : ZMod N) (ℓ m : ℕ) (u : ℕ → ι) :
    T.copyPathWeight ρ i s ℓ m u =
      ∑ d ∈ range m, (T.P : ℝ) ^ d * T.copyEntryWeight ρ i ℓ (s - (d : ZMod N)) (u (d + 1)) (u d) :=
  (rfl)

/-- The empty path has weight zero. -/
@[simp]
theorem copyPathWeight_zero (ρ : ι → ℝ) (i s : ZMod N) (ℓ : ℕ) (u : ℕ → ι) :
    T.copyPathWeight ρ i s ℓ 0 u = 0 := by
  simp [copyPathWeight_def]

/-- The exact weight of a path of length `m` in the ordered product at letter `s`, read from the
rightmost factor. If `t = (s - i).val` lies in the path, the row potential at the final vertex
has coefficient `P ^ t / P ^ ℓ`; otherwise its coefficient is `L = P ^ t / P ^ ℓ / q`. The
remaining difference subtracts `L` times the initial charge and adds `L` times the charge at
vertex `t` only when the path reaches the distinguished copy. -/
theorem copyPathWeight_eq (ρ : ι → ℝ) (i s : ZMod N) (ℓ : ℕ) {m : ℕ} (hm : m ≤ N)
    (u : ℕ → ι) :
    let t := (s - i).val
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    let L := H / T.q
    T.copyPathWeight ρ i s ℓ m u =
      (if t < m then H else L) * ρ (u m) - L * ρ (u 0) + if t < m then L * ρ (u t) else 0 := by
  dsimp only
  rw [copyPathWeight_def]
  let t := (s - i).val
  let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
  let L := H / T.q
  let F (d : ℕ) := (if t < d then H else L) * ρ (u d)
  calc
    _ = ∑ d ∈ range m, ((F (d + 1) - F d) + if d = t then L * ρ (u d) else 0) := by
      refine sum_congr rfl fun d hd ↦ ?_
      exact T.copyEntryWeight_step ρ i s ℓ ((mem_range.mp hd).trans_le hm) _ _
    _ = _ := by
      classical
      rw [sum_add_distrib, sum_range_sub, sum_ite_eq']
      simp [F, t, H, L]

/-- The weight of a Frobenius product path differs from its final row potential by at most
`2 / (5 P ^ ℓ)` when all row charges have absolute value at most one. -/
theorem abs_copyPathWeight_sub_le (ρ : ι → ℝ) (hρ : ∀ a, |ρ a| ≤ 1)
    (i s : ZMod N) (ℓ : ℕ) {m : ℕ} (hm : m ≤ N) (u : ℕ → ι) :
    let t := (s - i).val
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    let L := H / T.q
    |T.copyPathWeight ρ i s ℓ m u - (if t < m then H else L) * ρ (u m)| ≤
      2 / (5 * (T.P : ℝ) ^ ℓ) := by
  dsimp only
  rw [T.copyPathWeight_eq ρ i s ℓ hm]
  let L := (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : (0 : ℝ) < T.P := by exact_mod_cast T.P_pos
  have hq : (0 : ℝ) < T.q := by exact_mod_cast (zero_lt_one.trans T.one_lt_q)
  have hsmall : L ≤ 1 / (5 * (T.P : ℝ) ^ ℓ) := by
    have hb : (5 : ℝ) * (T.P : ℝ) ^ (s - i).val ≤ T.q := by
      exact_mod_cast T.five_mul_P_pow_le_q (s - i)
    dsimp [L]
    rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hP _) hq) (by positivity)]
    convert mul_le_mul_of_nonneg_left hb (pow_nonneg hP.le ℓ) using 1 <;> ring
  have hone (a : ι) : |L * ρ a| ≤ L := by
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_of_le_one_right hL (hρ a)
  have hbound : L + L ≤ 2 / (5 * (T.P : ℝ) ^ ℓ) := by
    simpa only [← add_div, one_add_one_eq_two] using add_le_add hsmall hsmall
  split_ifs
  · convert ((abs_sub (L * ρ (u (s - i).val)) (L * ρ (u 0))).trans
      ((add_le_add (hone _) (hone _)).trans hbound)) using 1
    congr 1
    dsimp only [L]
    ring
  · convert (hone (u 0)).trans ((le_add_of_nonneg_right hL).trans hbound) using 1
    rw [← abs_neg]
    congr 1
    dsimp only [L]
    ring

private theorem copyRowPotential_eq (i s : ZMod N) {ℓ : ℕ} (hℓ : ℓ < N) (deep : Bool) :
    let t := (s - i).val
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    (if t < ℓ + (if deep then 1 else 0) then H else H / T.q) =
      (T.P : ℝ) ^ (if deep then 1 + (s - 1 - (i + (ℓ : ZMod N))).val
        else (s - (i + (ℓ : ZMod N))).val) / T.q := by
  dsimp only
  have := T.neZero
  let t := (s - i).val
  let z := s - (i + (ℓ : ZMod N))
  have hv : z.val = if ℓ ≤ t then t - ℓ else N + t - ℓ := by
    dsimp only [z]
    rw [sub_add_eq_sub_sub, ZMod.val_sub_eq_ite, ZMod.val_natCast_of_lt hℓ]
  have hz : z = 0 ↔ t = ℓ := by
    rw [← ZMod.val_eq_zero, hv]
    split_ifs <;> omega
  have hP : (T.P : ℝ) ≠ 0 := by exact_mod_cast T.P_pos.ne'
  have hq : (T.q : ℝ) = (T.P : ℝ) ^ N := by rw [T.q_def, Nat.cast_pow]
  have hshift : s - 1 - (i + (ℓ : ZMod N)) = z - 1 := sub_right_comm ..
  rw [hshift, ZMod.one_add_val_sub_one]
  have : t < N := ZMod.val_lt _
  have hq₀ : (T.q : ℝ) ≠ 0 := by rw [hq]; exact pow_ne_zero _ hP
  rcases lt_trichotomy t ℓ with h | h | h
  · have he : ℓ + (N + t - ℓ) = t + N := by omega
    rw [hv, ite_eq_right h.not_ge, ite_eq_right (mt hz.mp h.ne)]
    have h' : (s - i).val < ℓ := h
    cases deep <;> simp only [Bool.false_eq_true, ite_false, Nat.add_zero, ite_true,
      ite_eq_left h', ite_eq_left (Nat.lt_succ_of_lt h')] <;>
      rw [hq] <;> field_simp [hP] <;> rw [← pow_add (T.P : ℝ) ℓ, he, pow_add]
  · rw [hv, ite_eq_left h.ge, Nat.sub_eq_zero_of_le h.le, ite_eq_left (hz.mpr h)]
    dsimp only [t] at h
    rw [h, div_self (pow_ne_zero _ hP)]
    cases deep <;> simp [hq, hP]
  · have he : t - ℓ + ℓ = t := Nat.sub_add_cancel h.le
    rw [hv, ite_eq_left h.le, ite_eq_right (mt hz.mp h.ne')]
    dsimp only [t] at h he
    cases deep <;> simp only [Bool.false_eq_true, ite_false, Nat.add_zero, ite_true,
      ite_eq_right h.not_gt, ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt h))] <;>
      rw [div_left_inj₀ hq₀, div_eq_iff (pow_ne_zero _ hP), ← pow_add, he]

/-- The final-row potential at the two charged indices is the actual defect weight multiplied
by `(q - 1) / q` (and by the parity sign). The longer product is used on the deep rows. -/
theorem copyRowPotential_mul_eq_defectWeight {k : ℕ} {a a' : Fin k} (haa' : a < a')
    (i s : ZMod N) {ℓ : ℕ} (hℓ : ℓ < N) (b : Fin k) :
    let t := (s - i).val
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    (if t < m then H else H / T.q) * (if T.isEven s then ρ b else -ρ b) =
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s) := by
  classical
  dsimp only
  have hshallow := T.copyRowPotential_eq i s hℓ false
  have hdeep := T.copyRowPotential_eq i s hℓ true
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hshallow
  simp only [ite_true, Nat.lt_succ_iff] at hdeep
  have hq : (T.q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < T.q := by exact_mod_cast T.one_lt_q
    exact (sub_pos.mpr this).ne'
  have hcancel (x : ℝ) : ((T.q : ℝ) - 1) / T.q * (x / ((T.q : ℝ) - 1)) = x / T.q := by
    rw [div_mul_div_comm, mul_comm _ x, mul_div_mul_right _ _ hq]
  by_cases hb' : b = a'
  · subst b
    cases hs : T.isEven s
    · simp [hs, haa'.ne', defectWeight_def, mul_neg, hcancel, hshallow]
    · simp [hs, haa'.ne', defectWeight_def, hcancel, hdeep]
  by_cases hb : b = a
  · subst b
    have hl : a.val < a'.val := haa'
    cases hs : T.isEven s
    · simp [hs, haa'.ne, hl, defectWeight_def, hcancel, hdeep]
    · simp [hs, haa'.ne, hl.not_ge, defectWeight_def, mul_neg, hcancel, hshallow]
  · cases hs : T.isEven s <;> simp [hb, hb', hs, defectWeight_def]

/-- At an even letter, a path ending in row `b` has weight within `2 / (5 P ^ ℓ)` of the
scaled defect weight of the variable in that row. -/
theorem abs_copyPathWeight_sub_defectWeight_le {k : ℕ} {a a' : Fin k} (haa' : a < a')
    (i s : ZMod N) (hs : T.isEven s = true) {ℓ : ℕ} (hℓ : ℓ < N) (b : Fin k) (u : ℕ → Fin k)
    (hu : u (ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)) = b) :
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    |T.copyPathWeight ρ i s ℓ m u -
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s)| ≤
      2 / (5 * (T.P : ℝ) ^ ℓ) := by
  dsimp only
  let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
  let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
  have hm : m ≤ N := by dsimp only [m]; split_ifs <;> omega
  have hρ (j : Fin k) : |ρ j| ≤ 1 := by
    by_cases hj : j = a <;> by_cases hj' : j = a' <;>
      simp [ρ, hj, hj', haa'.ne, haa'.ne']
  have he := T.copyRowPotential_mul_eq_defectWeight haa' i s hℓ b
  simp only [hs, ite_true] at he
  rw [← he]
  simpa only [m, hu] using T.abs_copyPathWeight_sub_le ρ hρ i s ℓ hm u

/-- At an odd letter, a cofactor term uses one path ending in each row other than `b`, all of
the length chosen for row `b`. Its weight is centered at the scaled defect of `b` rather than
its negative: the charges of the surviving rows sum to the opposite of the deleted charge. -/
theorem abs_sum_copyPathWeight_sub_defectWeight_le {k : ℕ} {a a' : Fin k} (haa' : a < a')
    (i s : ZMod N) (hs : T.isEven s = false) {ℓ : ℕ} (hℓ : ℓ < N) (b : Fin k)
    (u : Fin k → ℕ → Fin k)
    (hu : ∀ j ≠ b, u j (ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)) = j) :
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    |(∑ j ∈ univ.erase b, T.copyPathWeight ρ i s ℓ m (u j)) -
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s)| ≤
      (k - 1 : ℕ) * (2 / (5 * (T.P : ℝ) ^ ℓ)) := by
  dsimp only
  let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
  let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
  let H := (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ
  let L' := if (s - i).val < m then H else H / T.q
  have hm : m ≤ N := by dsimp only [m]; split_ifs <;> omega
  have hρ (j : Fin k) : |ρ j| ≤ 1 := by
    by_cases hj : j = a <;> by_cases hj' : j = a' <;>
      simp [ρ, hj, hj', haa'.ne, haa'.ne']
  have hsum : ∑ j ∈ univ.erase b, ρ j = -ρ b := by
    apply eq_neg_of_add_eq_zero_left
    rw [sum_erase_add _ _ (mem_univ b)]
    simp [ρ, Pi.single_apply, sum_sub_distrib]
  have he := T.copyRowPotential_mul_eq_defectWeight haa' i s hℓ b
  simp only [hs, Bool.false_eq_true, ite_false] at he
  have he' : (∑ j ∈ univ.erase b, L' * ρ j) =
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s) := by
    rw [← mul_sum, hsum]
    exact he
  rw [← he', ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ univ.erase b, (2 / (5 * (T.P : ℝ) ^ ℓ)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj' := hu j (ne_of_mem_erase hj)
      simpa only [m, hj'] using T.abs_copyPathWeight_sub_le ρ hρ i s ℓ hm (u j)
    _ = _ := by simp

end TauCeti.FrobeniusCycle
