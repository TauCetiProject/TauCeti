/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CostModel
public import TauCeti.Analysis.Fourier.ZMod.RadixTwo
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Arithmetic costs of radix-2 Fourier transforms

We count real multiplications and additions, in that order, for sparse matrix-vector
products. Permutations are free. Each butterfly row needs one complex addition, and each
twiddle block has a half-block of roots of unity whose cost depends on their orders.
`TauCeti.factorizationCost_sandeTukeyFactors` gives the exact counts for lengths at least
four, while `TauCeti.factorizationCost_sandeTukeyFactors_zero` and
`TauCeti.factorizationCost_sandeTukeyFactors_one` cover lengths one and two. By
`TauCeti.factorizationCost_cooleyTukeyFactors` the transposed algorithm costs the same at
every length.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser,
  2018, §5.2.5, Remark 5.10 and Example 5.11, pp. 250–253.
-/

public section

open Finset Matrix Complex
open scoped Real

noncomputable section

namespace TauCeti

/-- Exactly two columns in each butterfly row share its high block and low digits. -/
private theorem card_butterfly (n r : ℕ) (i : ZMod (2 ^ (n + 1 + r))) :
    #{j | butterflyMatrix (n + 1 + r) (n + 1) i j ≠ 0} = 2 := by
  let e := (Equiv.prodCongr (bitReversalPack n 1) (Equiv.refl (ZMod (2 ^ r)))).trans
    (bitReversalPack (n + 1) r)
  obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := e.surjective i
  have hd (x : ZMod (2 ^ n)) (y : ZMod (2 ^ 1)) (z : ZMod (2 ^ r)) :
      (e ((x, y), z)).val / 2 ^ (n + 1) = z.val ∧
        (e ((x, y), z)).val % 2 ^ n = x.val := by
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      val_bitReversalPack (n + 1) r]
    constructor
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]
    · rw [val_bitReversalPack, pow_succ 2 n, mul_assoc, Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt]
  rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [butterflyMatrix_apply, (hd _ _ _).1, (hd _ _ _).2, (ZMod.val_injective _).eq_iff,
    ZMod.card, ite_and, apply_ite (· ≠ (0 : ℂ))]

/-- Each butterfly stage uses two real additions per output and no multiplications. -/
@[simp] theorem mulVecCost_butterflyMatrix {t n : ℕ} (hn : n < t) :
    (butterflyMatrix t (n + 1)).mulVecCost = (0, 2 * 2 ^ t) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [mulVecCost_def]
  have h (i : ZMod (2 ^ (n + 1 + r))) :
      (∑ j with butterflyMatrix (n + 1 + r) (n + 1) i j ≠ 0,
        (butterflyMatrix (n + 1 + r) (n + 1) i j).constMulCost) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' := (mem_filter.mp hj).2
    rw [butterflyMatrix_apply] at hj' ⊢
    split_ifs at * <;> simp_all
  simp [h, card_butterfly, ZMod.card, Prod.smul_mk, mul_comm]

/-- All repetitions of a twiddle block have the same cost. Only the second half
of the block contributes. -/
theorem mulVecCost_twiddleMatrix {t n : ℕ} (hn : n < t) :
    (twiddleMatrix t (n + 1)).mulVecCost = 2 ^ (t - (n + 1)) •
      ∑ j : ZMod (2 ^ n), (cexp (-(2 * π * I * j.val / (2 ^ (n + 1) : ℕ)))).constMulCost := by
  let f (j : ℕ) := cexp (-(2 * π * I * j / (2 ^ (n + 1) : ℕ)))
  let g (j : ℕ) := if 2 ^ n ≤ j then f (j - 2 ^ n) else 1
  have hg (j : ℕ) : g j ≠ 0 := by
    unfold g
    split
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  have hb : ∑ i : ZMod (2 ^ (n + 1)), (g i.val).constMulCost =
      ∑ j : ZMod (2 ^ n), (f j.val).constMulCost := by
    rw [ZMod.sum_val_eq_sum_range (fun j => (g j).constMulCost),
      ZMod.sum_val_eq_sum_range (fun j => (f j).constMulCost),
      pow_succ 2 n, mul_two, sum_range_add]
    have hz : ∑ j ∈ range (2 ^ n), (g j).constMulCost = 0 :=
      sum_eq_zero fun j hj => by simp [g, not_le.mpr (mem_range.mp hj)]
    rw [hz, zero_add]
    simp [g]
  have hsum := ZMod.sum_comp_natCast_val (Nat.pow_dvd_pow 2 hn)
    (fun y : ZMod (2 ^ (n + 1)) => (g y.val).constMulCost)
  simp only [ZMod.val_natCast, Nat.pow_div hn two_pos, hb] at hsum
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal]
  simp only [Nat.add_sub_cancel]
  rw [filter_true_of_mem fun i _ => hg (i.val % 2 ^ (n + 1))]
  exact hsum

/-- The first two stages only use fourth roots of unity. -/
@[simp] theorem mulVecCost_twiddleMatrix_eq_zero {t n : ℕ} (h : n ≤ 1) :
    (twiddleMatrix t (n + 1)).mulVecCost = 0 := by
  have hd : 2 ^ (n + 1) ∣ 4 := by simpa using Nat.pow_dvd_pow 2 (Nat.succ_le_succ h)
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal]
  refine sum_eq_zero fun i _ => ?_
  split
  · rw [constMulCost_exp_neg (by positivity), ite_eq_left (dvd_mul_of_dvd_right hd _)]
  · exact constMulCost_one

/-- In a half-block of length `4d`, two fourth roots save three multiplications and three
additions each, and two primitive eighth roots save one multiplication and one addition each,
compared with general constants. -/
private theorem twiddle_half_cost (d : ℕ) {N : ℕ} [NeZero N] (hN : N = 4 * d) :
    (∑ j : ZMod N, (cexp (-(2 * π * I * j.val / (8 * d : ℕ)))).constMulCost) +
      (8, 8) = (3 * N, 3 * N) := by
  have : NeZero d := ⟨fun h => NeZero.ne N (by simp [hN, h])⟩
  subst N
  have h₂ := ZMod.sum_ite_dvd_val (m := 2) (n := 4 * d) (by omega)
    (fun _ => (2, 2) : ℕ → ℕ × ℕ)
  have h₄ := ZMod.sum_ite_dvd_val (m := 4) (n := 4 * d) (by omega)
    (fun _ => (1, 1) : ℕ → ℕ × ℕ)
  have hd₂ : 4 * d / 2 = 2 * d := by omega
  have hd₄ : 4 * d / 4 = d := by omega
  rw [hd₂, sum_const, card_univ, ZMod.card] at h₂
  rw [hd₄, sum_const, card_univ, ZMod.card] at h₄
  have h8 : ((8, 8) : ℕ × ℕ) = 2 • ((2, 2) : ℕ × ℕ) + 4 • ((1, 1) : ℕ × ℕ) := by decide
  rw [h8, ← h₂, ← h₄, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _j : ZMod (4 * d), ((3, 3) : ℕ × ℕ) := by
      refine sum_congr rfl fun j _ => ?_
      have h8d : 8 * d = 2 * d * 4 := by ring
      have e₄ : 8 * d ∣ j.val * 4 ↔ 2 * d ∣ j.val := by
        rw [h8d, Nat.mul_dvd_mul_iff_right (by positivity)]
      have e₈ : 8 * d ∣ j.val * 8 ↔ d ∣ j.val := by
        rw [mul_comm 8, Nat.mul_dvd_mul_iff_right (by positivity)]
      simp only [constMulCost_exp_neg (NeZero.ne (8 * d)), e₄, e₈]
      by_cases h : 2 * d ∣ j.val
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (dvd_of_mul_left_dvd h)]
        decide
      · rw [ite_eq_right h, ite_eq_right h]
        split <;> decide
    _ = _ := by simp [ZMod.card, Prod.smul_mk, mul_comm]

/-- From stage three on, each block saves eight multiplications and eight additions
relative to three of each per entry of the active half. -/
theorem mulVecCost_twiddleMatrix_add {t n : ℕ} (hn : n + 3 ≤ t) :
    (twiddleMatrix t (n + 3)).mulVecCost +
      (8 * 2 ^ (t - (n + 3)), 8 * 2 ^ (t - (n + 3))) =
        (3 * 2 ^ (t - 1), 3 * 2 ^ (t - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [mulVecCost_twiddleMatrix (n := n + 2) (by omega), Nat.add_sub_cancel_left]
  have h : (∑ j : ZMod (2 ^ (n + 2)),
      (cexp (-(2 * π * I * j.val / (2 ^ (n + 2 + 1) : ℕ)))).constMulCost) +
      (8, 8) = (3 * 2 ^ (n + 2), 3 * 2 ^ (n + 2)) := by
    have h8 : 2 ^ (n + 2 + 1) = 8 * 2 ^ n := by ring
    rw [h8]
    exact twiddle_half_cost (2 ^ n) (by ring)
  have he : (8 * 2 ^ r, 8 * 2 ^ r) = (2 ^ r : ℕ) • ((8, 8) : ℕ × ℕ) := by
    simp [Prod.smul_mk, mul_comm]
  have hsub : n + 3 + r - 1 = n + 2 + r := by omega
  rw [he, ← smul_add, h, hsub, pow_add 2 (n + 2)]
  simp [Prod.smul_mk, mul_assoc, mul_comm]

/-- The arithmetic cost through stage `n` at fixed transform length `2 ^ t`. -/
private def partialCost (t n : ℕ) : ℕ × ℕ :=
  ((List.range n).flatMap fun i =>
    [twiddleMatrix t (i + 1), butterflyMatrix t (i + 1)]).factorizationCost

private theorem partialCost_succ {t n : ℕ} (hn : n < t) :
    partialCost t (n + 1) = partialCost t n + (twiddleMatrix t (n + 1)).mulVecCost +
      (0, 2 * 2 ^ t) := by
  simp [partialCost, List.range_succ, hn, add_assoc]

/-- Cumulative arithmetic cost through stage `n + 2` for `n + 2 ≤ t`, written in additive form in
`ℕ`: relative to `(3 * 2 ^ (t - 1), 7 * 2 ^ (t - 1))` per stage, the total savings through stage
`n + 2` are `5 * 2 ^ t - 8 * 2 ^ (t - (n + 2))` of each operation (for stages numbered at least
three, the per-stage twiddle savings halve at each step). -/
private theorem partialCost_add {t n : ℕ} (hn : n + 2 ≤ t) :
    partialCost t (n + 2) + (5 * 2 ^ t, 5 * 2 ^ t) =
      (3 * 2 ^ (t - 1) * (n + 2) + 8 * 2 ^ (t - (n + 2)),
       7 * 2 ^ (t - 1) * (n + 2) + 8 * 2 ^ (t - (n + 2))) := by
  have ht : 2 ^ t = 2 ^ (t - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  induction n with
  | zero =>
    have hsub : t - 2 + 1 = t - 1 := by omega
    have h : 2 ^ (t - 1) = 2 ^ (t - 2) * 2 := by
      rw [← pow_succ, hsub]
    rw [partialCost_succ hn, partialCost_succ (by omega),
      mulVecCost_twiddleMatrix_eq_zero (by omega),
      mulVecCost_twiddleMatrix_eq_zero (by omega)]
    ext <;> simp [partialCost, ht, h] <;> ring
  | succ n ih =>
    have hsub : t - (n + 3) + 1 = t - (n + 2) := by omega
    have h : 2 ^ (t - (n + 2)) = 2 ^ (t - (n + 3)) * 2 := by
      rw [← pow_succ, hsub]
    have hp := ih (by omega)
    have hw := mulVecCost_twiddleMatrix_add (n := n) hn
    have hadd : n + 1 + 2 = n + 3 := by omega
    rw [partialCost_succ (n := n + 2) hn]
    rw [h] at hp
    rw [hadd]
    apply Prod.ext
    · have h₁ := congrArg Prod.fst hp
      have h₂ := congrArg Prod.fst hw
      simp only [Prod.fst_add, mul_add] at h₁ h₂ ⊢
      omega
    · have h₁ := congrArg Prod.snd hp
      have h₂ := congrArg Prod.snd hw
      simp only [Prod.snd_add, mul_add] at h₁ h₂ ⊢
      omega

/-- For `t ≥ 2` the Sande–Tukey FFT of length `N = 2 ^ t` uses
`3Nt/2 - 5N + 8` real multiplications and `7Nt/2 - 5N + 8` real additions. -/
theorem factorizationCost_sandeTukeyFactors {t : ℕ} (ht : 2 ≤ t) :
    ((sandeTukeyFactors t).factorizationCost.1 : ℤ) = 3 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 ∧
    ((sandeTukeyFactors t).factorizationCost.2 : ℤ) = 7 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 := by
  have hp := partialCost_add (n := t - 2) (t := t) (by omega)
  rw [Nat.sub_add_cancel ht, Nat.sub_self, pow_zero, mul_one] at hp
  have he : (sandeTukeyFactors t).factorizationCost = partialCost t t := by
    simp [sandeTukeyFactors_def, partialCost]
  rw [he]
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
  zify at h₁ h₂
  constructor <;> linarith

/-- The length-one Sande–Tukey FFT performs no arithmetic operations. -/
@[simp] theorem factorizationCost_sandeTukeyFactors_zero :
    (sandeTukeyFactors 0).factorizationCost = 0 := by
  simp [sandeTukeyFactors_def]

/-- The length-two Sande–Tukey FFT performs no real multiplications and four real additions. -/
@[simp] theorem factorizationCost_sandeTukeyFactors_one :
    (sandeTukeyFactors 1).factorizationCost = (0, 4) := by
  have h : (sandeTukeyFactors 1).factorizationCost = partialCost 1 1 := by
    simp [sandeTukeyFactors_def, partialCost]
  rw [h, partialCost_succ (by omega), mulVecCost_twiddleMatrix_eq_zero (by omega)]
  simp [partialCost]

/-- Cooley–Tukey has the same cost as Sande–Tukey, including lengths one and two. -/
@[simp] theorem factorizationCost_cooleyTukeyFactors (t : ℕ) :
    (cooleyTukeyFactors t).factorizationCost = (sandeTukeyFactors t).factorizationCost := by
  rw [cooleyTukeyFactors_eq_reverse, List.factorizationCost_reverse]

end TauCeti
