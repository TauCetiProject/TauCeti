/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Periodic

/-!
# Copy weights along Frobenius products

The weight on generic matrix variables is a row charge at one distinguished copy and a scaled
row-minus-column charge at the other copies. In an entry of a product of entrywise Frobenius
powers, the weight of a path of at most `N` steps telescopes. The path reaches the distinguished
copy precisely when `t = (s - i).val` is less than the path length `m`, and only the potential at
that crossing and the initial and final potentials survive. For cofactors the final
potentials sum to the negative of the deleted row's potential. This explains the opposite sign
of the defect at the odd letters. The offset `ℓ` both normalises the weights by `P ^ ℓ` and
sets the comparison letter `i + ℓ` for the defect weight when `i` is the distinguished copy.

The single steps (`TauCeti.FrobeniusCycle.pow_mul_copyEntryWeight_eq`), the size of the entry
weights (`TauCeti.FrobeniusCycle.abs_copyEntryWeight_le`) and of the coefficient `L = H / q` of
the potentials (`TauCeti.FrobeniusCycle.pow_div_pow_div_q_mem_Icc`) also serve the
Gauss-filtration bounds for the whole substitution operator. Those use the weights
`TauCeti.FrobeniusCycle.copyWeight` on the variables `X (j, b, c)` of the generic matrices, with
the charges `ρ = e_{a'} - e_a` of a root `(a, a')`.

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
rows at `i`, and on the difference between row and column elsewhere. The weight is divided by
`P ^ ℓ`, and the endpoint comparison uses the defect weight at letter `i + ℓ`. -/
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

/-- If all charges have absolute value at most one, every entry weight has absolute value at
most `2 / P ^ ℓ`. -/
theorem abs_copyEntryWeight_le (ρ : ι → ℝ) (hρ : ∀ a, |ρ a| ≤ 1) (i : ZMod N) (ℓ : ℕ)
    (j : ZMod N) (a b : ι) : |T.copyEntryWeight ρ i ℓ j a b| ≤ 2 / (T.P : ℝ) ^ ℓ := by
  have := T.neZero
  rw [copyEntryWeight, abs_div, abs_of_pos (a := (T.P : ℝ) ^ ℓ) (pow_pos T.cast_P_pos ℓ)]
  gcongr
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 (hρ a)
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 (hρ b)
  split_ifs
  · exact (hρ a).trans one_le_two
  · have hscale : 0 ≤ (T.P : ℝ) ^ (j - i).val / T.q := by positivity
    have hle : (T.P : ℝ) ^ (j - i).val / T.q ≤ 1 := by
      rw [div_le_one T.cast_q_pos, T.natCast_q]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr T.P_pos) (j - i).val_lt.le
    rw [abs_mul, abs_of_nonneg hscale]
    exact (mul_le_mul hle (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 2)

/-- The charges `ρ = e_{a'} - e_a` of a pair of indices have absolute value at most one. -/
theorem abs_single_sub_single_apply_le_one [DecidableEq ι] (a a' x : ι) :
    |(Pi.single a' 1 - Pi.single a 1 : ι → ℝ) x| ≤ 1 := by
  have h (c : ι) : (Pi.single c 1 : ι → ℝ) x ∈ Set.Icc 0 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  exact abs_sub_le_of_nonneg_of_le (h a').1 (h a').2 (h a).1 (h a).2

/-- The weight at the copy `i` of the entry `X (j, b, c)` of the generic matrices, for the root
`(a, a')` and the normalisation `P ^ ℓ`: `T.copyEntryWeight` with the charges `ρ = e_{a'} - e_a`.
It is `ρ b / P ^ ℓ` if `j = i` and `P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ` otherwise. -/
def copyWeight {k : ℕ} (a a' : Fin k) (i : ZMod N) (ℓ : ℕ) (v : ZMod N × Fin k × Fin k) : ℝ :=
  T.copyEntryWeight (Pi.single a' 1 - Pi.single a 1) i ℓ v.1 v.2.1 v.2.2

/-- Unfolding `copyWeight` at a variable. -/
@[simp]
theorem copyWeight_apply {k : ℕ} (a a' : Fin k) (i : ZMod N) (ℓ : ℕ) (j : ZMod N) (b c : Fin k) :
    T.copyWeight a a' i ℓ (j, b, c) =
      T.copyEntryWeight (Pi.single a' 1 - Pi.single a 1) i ℓ j b c :=
  (rfl)

/-- Every copy weight has absolute value at most `2 / P ^ ℓ`. -/
theorem abs_copyWeight_le {k : ℕ} (a a' : Fin k) (i : ZMod N) (ℓ : ℕ)
    (v : ZMod N × Fin k × Fin k) : |T.copyWeight a a' i ℓ v| ≤ 2 / (T.P : ℝ) ^ ℓ := by
  obtain ⟨j, b, c⟩ := v
  rw [copyWeight_apply]
  exact T.abs_copyEntryWeight_le _ (abs_single_sub_single_apply_le_one a a') i ℓ j b c

/-- One step contributes the change of a potential, with one correction when it is at the
reference copy. A Frobenius power of order `d` multiplies the weight by `P ^ d`. The potential of
an index `a` after `d` steps is `ρ a` times `H = P ^ t / P ^ ℓ` once `d` exceeds `t = (s - i).val`,
and times `L = H / q` before. -/
theorem pow_mul_copyEntryWeight_eq (ρ : ι → ℝ) (i s : ZMod N) (ℓ : ℕ)
    {d : ℕ} (hd : d < N) (a b : ι) :
    let t := (s - i).val
    let L := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ / T.q
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    (T.P : ℝ) ^ d * T.copyEntryWeight ρ i ℓ (s - (d : ZMod N)) a b =
      (if t < d + 1 then H else L) * ρ a - (if t < d then H else L) * ρ b +
        if d = t then L * ρ b else 0 := by
  dsimp only
  have := T.neZero
  set t := (s - i).val
  have hP : (T.P : ℝ) ≠ 0 := (T.cast_P_pos (S := ℝ)).ne'
  have hv : (s - (d : ZMod N) - i).val = if d ≤ t then t - d else N + t - d := by
    rw [sub_right_comm, ZMod.val_sub_eq_ite, ZMod.val_natCast_of_lt hd]
  have heq : s - (d : ZMod N) = i ↔ d = t := by
    rw [← sub_eq_zero, sub_right_comm, sub_eq_zero, eq_comm]
    rw [← (ZMod.val_injective N).eq_iff, ZMod.val_natCast_of_lt hd]
  rcases lt_trichotomy d t with h | h | h
  · have hstep : ¬ t < d + 1 := Nat.not_lt.mpr h
    simp only [T.copyEntryWeight_of_ne ρ (mt heq.mp h.ne), hv, h.le, hstep, h.not_gt, h.ne,
      ite_true, ite_false]
    have he : d + (t - d) = t := Nat.add_sub_of_le h.le
    calc
      _ = ((T.P : ℝ) ^ (d + (t - d)) / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ := by
        rw [pow_add]; ring
      _ = _ := by rw [he]; ring
  · subst d
    rw [heq.mpr rfl, T.copyEntryWeight_self]
    simp only [lt_add_iff_pos_right, zero_lt_one, ite_true, lt_irrefl, ite_false]
    ring
  · have hstep : t < d + 1 := Nat.lt_succ_of_lt h
    simp only [T.copyEntryWeight_of_ne ρ (mt heq.mp h.ne'), hv, h.not_ge, hstep, h, h.ne',
      ite_true, ite_false]
    have he : d + (N + t - d) = N + t := by omega
    calc
      _ = ((T.P : ℝ) ^ (d + (N + t - d)) / T.q * (ρ a - ρ b)) / (T.P : ℝ) ^ ℓ := by
        rw [pow_add]; ring
      _ = _ := by
        rw [he, pow_add, T.natCast_q]
        field_simp [hP]
        ring

/-- The coefficient `L = P ^ t / P ^ ℓ / q`, `t = (s - i).val`, of the potentials before the
distinguished copy is reached lies in `[0, 1 / (5 P ^ ℓ)]`. -/
theorem pow_div_pow_div_q_mem_Icc (i s : ZMod N) (ℓ : ℕ) :
    (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ / T.q ∈ Set.Icc 0 (1 / (5 * (T.P : ℝ) ^ ℓ)) := by
  have := T.neZero
  have hP : (0 : ℝ) < T.P := T.cast_P_pos
  have hq : (0 : ℝ) < T.q := T.cast_q_pos
  refine ⟨by positivity, ?_⟩
  have hb : (5 : ℝ) * (T.P : ℝ) ^ (s - i).val ≤ T.q := by
    exact_mod_cast T.five_mul_P_pow_le_q (s - i)
  rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hP _) hq) (by positivity)]
  nlinarith [pow_pos hP ℓ]

/-- The weight of a path of length `m` through the product at letter `s`. The vertices `u d`
are numbered from the input column to the output row; step `d` is in copy `s - d` and its
matrix entry is raised to `P ^ d`. The offset `ℓ` is passed to `copyEntryWeight` for the
normalisation by `P ^ ℓ` and the comparison with the defect weight at `i + ℓ`. -/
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

/-- The exact weight of a path of length `m ≤ N` in the ordered product at letter `s`, read from
the rightmost factor. If `t = (s - i).val` satisfies `t < m`, the path reaches the distinguished
copy and the final row potential has coefficient `P ^ t / P ^ ℓ`; otherwise its coefficient is
`L = P ^ t / P ^ ℓ / q`. The remaining difference subtracts `L` times the initial charge and
adds `L` times the charge at vertex `t` only when `t < m`. -/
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
      exact T.pow_mul_copyEntryWeight_eq ρ i s ℓ ((mem_range.mp hd).trans_le hm) _ _
    _ = _ := by
      classical
      rw [sum_add_distrib, sum_range_sub, sum_ite_eq']
      simp [F, t, H, L]

/-- For a Frobenius product path of length `m ≤ N`, the weight differs from its final row
potential by at most `2 / (5 P ^ ℓ)` when all row charges have absolute value at most one.
The final coefficient is `H` if the path reaches the distinguished copy (`t < m`), and `L`
otherwise, as in `copyPathWeight_eq`. -/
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
  have hL : 0 ≤ L := (T.pow_div_pow_div_q_mem_Icc i s ℓ).1
  have hsmall : L ≤ 1 / (5 * (T.P : ℝ) ^ ℓ) := (T.pow_div_pow_div_q_mem_Icc i s ℓ).2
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
  set t := (s - i).val
  set z := s - (i + (ℓ : ZMod N))
  have hv : z.val = if ℓ ≤ t then t - ℓ else N + t - ℓ := by
    dsimp only [z]
    rw [sub_add_eq_sub_sub, ZMod.val_sub_eq_ite, ZMod.val_natCast_of_lt hℓ]
  have hz : z = 0 ↔ t = ℓ := by
    dsimp only [z]
    rw [sub_add_eq_sub_sub, sub_eq_zero, ← (ZMod.val_injective N).eq_iff,
      ZMod.val_natCast_of_lt hℓ]
  have hP : (T.P : ℝ) ≠ 0 := (T.cast_P_pos (S := ℝ)).ne'
  have hshift : s - 1 - (i + (ℓ : ZMod N)) = z - 1 := sub_right_comm ..
  rw [hshift, ZMod.one_add_val_sub_one]
  rcases lt_trichotomy t ℓ with h | h | h
  · have hm : t < ℓ + (if deep then 1 else 0) :=
      h.trans_le (Nat.le_add_right ..)
    have he : N + t - ℓ + ℓ = t + N := by omega
    have hpow : (T.P : ℝ) ^ t * (T.P : ℝ) ^ N = (T.P : ℝ) ^ (N + t - ℓ) * (T.P : ℝ) ^ ℓ := by
      rw [← pow_add, ← pow_add, he]
    have hz' : z ≠ 0 := mt hz.mp h.ne
    simp only [hv, h.not_ge, hz', hm, ite_true, ite_false, ite_self, T.natCast_q]
    exact (div_eq_div_iff (pow_ne_zero _ hP) (pow_ne_zero _ hP)).2 hpow
  · have hz' : z = 0 := hz.mpr h
    cases deep <;> simp [hz', h, T.natCast_q, hP]
  · have hm : ¬ t < ℓ + (if deep then 1 else 0) :=
      not_lt_of_ge ((Nat.add_le_add_left (ite_le_one le_rfl zero_le_one) ℓ).trans h)
    have hpow : (T.P : ℝ) ^ t = (T.P : ℝ) ^ (t - ℓ) * (T.P : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel h.le]
    have hz' : z ≠ 0 := mt hz.mp h.ne'
    simp only [hv, h.le, hz', hm, ite_true, ite_false, ite_self]
    exact congrArg (fun x : ℝ ↦ x / T.q) ((div_eq_iff (pow_ne_zero _ hP)).2 hpow)

/-- After applying the parity sign to the final row charge, the resulting potential equals
`(q - 1) / q` times the defect weight. The longer product is used on rows deep for `a'`. -/
theorem ite_mul_ite_eq_div_mul_defectWeight {k : ℕ} {a a' : Fin k} (haa' : a < a')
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
  have hcancel (x : ℝ) : ((T.q : ℝ) - 1) / T.q * (x / ((T.q : ℝ) - 1)) = x / T.q := by
    rw [div_mul_div_comm, mul_comm _ x, mul_div_mul_right _ _ T.q_sub_one_pos.ne']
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

private theorem abs_copyPathWeight_sub_ite_mul_le {k : ℕ} (a a' b : Fin k) (i s : ZMod N)
    {ℓ : ℕ} (hℓ : ℓ < N) (u : ℕ → Fin k) :
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    let t := (s - i).val
    let H := (T.P : ℝ) ^ t / (T.P : ℝ) ^ ℓ
    |T.copyPathWeight ρ i s ℓ m u - (if t < m then H else H / T.q) * ρ (u m)| ≤
      2 / (5 * (T.P : ℝ) ^ ℓ) := by
  intro ρ m
  have hm : m ≤ N := (Nat.add_le_add_left (ite_le_one le_rfl zero_le_one) ℓ).trans hℓ
  exact T.abs_copyPathWeight_sub_le ρ (abs_single_sub_single_apply_le_one a a') i s ℓ hm u

/-- At an even letter, a path ending in row `b` of length `ℓ` (`ℓ + 1` if `b` is deep at `s`)
has weight within `2 / (5 P ^ ℓ)` of the scaled defect weight of that variable at `i + ℓ`. -/
theorem abs_copyPathWeight_sub_mul_defectWeight_le {k : ℕ} {a a' : Fin k} (haa' : a < a')
    (i s : ZMod N) (hs : T.isEven s = true) {ℓ : ℕ} (hℓ : ℓ < N) (b : Fin k) (u : ℕ → Fin k)
    (hu : u (ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)) = b) :
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    |T.copyPathWeight ρ i s ℓ m u -
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s)| ≤
      2 / (5 * (T.P : ℝ) ^ ℓ) := by
  dsimp only
  have he := T.ite_mul_ite_eq_div_mul_defectWeight haa' i s hℓ b
  simp only [hs, ite_true] at he
  rw [← he]
  simpa only [hu] using T.abs_copyPathWeight_sub_ite_mul_le a a' b i s hℓ u

/-- At an odd letter, a cofactor term uses one path ending in each row other than `b`, all of
the length chosen for row `b`. Its weight is centered at the scaled defect of `b` rather than
its negative: the charges of the surviving rows sum to the opposite of the deleted charge. -/
theorem abs_sum_copyPathWeight_sub_mul_defectWeight_le {k : ℕ} {a a' : Fin k} (haa' : a < a')
    (i s : ZMod N) (hs : T.isEven s = false) {ℓ : ℕ} (hℓ : ℓ < N) (b : Fin k)
    (u : Fin k → ℕ → Fin k)
    (hu : ∀ j ≠ b, u j (ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)) = j) :
    let ρ : Fin k → ℝ := Pi.single a' 1 - Pi.single a 1
    let m := ℓ + (if T.IsDeep a'.val (b, s) then 1 else 0)
    |(∑ j ∈ univ.erase b, T.copyPathWeight ρ i s ℓ m (u j)) -
      ((T.q : ℝ) - 1) / T.q * T.defectWeight a a' (i + (ℓ : ZMod N)) (b, s)| ≤
      (k - 1 : ℕ) * (2 / (5 * (T.P : ℝ) ^ ℓ)) := by
  intro ρ m
  let H := (T.P : ℝ) ^ (s - i).val / (T.P : ℝ) ^ ℓ
  let L' := if (s - i).val < m then H else H / T.q
  have hsum : ∑ j ∈ univ.erase b, ρ j = -ρ b := by
    apply eq_neg_of_add_eq_zero_left
    rw [sum_erase_add _ _ (mem_univ b)]
    simp [ρ, Pi.single_apply, sum_sub_distrib]
  have he := T.ite_mul_ite_eq_div_mul_defectWeight haa' i s hℓ b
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
      simpa only [m, hj'] using T.abs_copyPathWeight_sub_ite_mul_le a a' b i s hℓ (u j)
    _ = _ := by simp

end TauCeti.FrobeniusCycle
