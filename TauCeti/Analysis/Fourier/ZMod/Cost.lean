/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod.RadixTwo
public import TauCeti.LinearAlgebra.Matrix.MulVec.Cost
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Arithmetic costs of radix-2 Fourier transforms

We count real multiplications and additions, in that order, for sparse matrix-vector
products. Permutations are free. Each butterfly row needs one complex addition, and each
twiddle block has a half-block of roots of unity whose cost depends on their orders.
`TauCeti.factorizationCost_sandeTukeyFactors` gives the exact counts for lengths at least
four. By `TauCeti.factorizationCost_cooleyTukeyFactors` the transposed algorithm costs
the same at every length.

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
theorem mulVecCost_butterflyMatrix {t n : ℕ} (hn : n < t) :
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

/-- The arithmetic cost of a Fourier phase can be read off from divisibility
of its exponent, without evaluating the complex exponential. -/
theorem _root_.Complex.constMulCost_exp_neg {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    (cexp (-(2 * π * I * j / N))).constMulCost =
      if N ∣ j * 4 then 0 else if N ∣ j * 8 then (2, 2) else (3, 3) := by
  have he : cexp (2 * π * I * j / N) = cexp (2 * π * I / N) ^ j := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have h (k : ℕ) : cexp (-(2 * π * I * j / N)) ^ k = 1 ↔ N ∣ j * k := by
    rw [Complex.exp_neg, inv_pow, inv_eq_one, he, ← pow_mul,
      (Complex.isPrimitiveRoot_exp N hN).pow_eq_one_iff_dvd]
  simp only [constMulCost_eq_ite, h]

/-- All repetitions of a twiddle block have the same cost. Only the second half
of the block contributes. -/
theorem mulVecCost_twiddleMatrix {t n : ℕ} (hn : n < t) :
    (twiddleMatrix t (n + 1)).mulVecCost = 2 ^ (t - (n + 1)) •
      ∑ j : ZMod (2 ^ n), (cexp (-(2 * π * I * j.val / (2 ^ (n + 1) : ℕ)))).constMulCost := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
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
    have hz : ∑ j ∈ range (2 ^ n), (g j).constMulCost = 0 := by
      exact sum_eq_zero fun j hj => by simp [g, not_le.mpr (mem_range.mp hj)]
    rw [hz, zero_add]
    simp [g]
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal, Nat.add_sub_cancel_left]
  simp only [Nat.add_sub_cancel]
  -- Name the diagonal function so that the block sum applies before expanding the cases.
  change (∑ i : ZMod (2 ^ (n + 1 + r)) with g (i.val % 2 ^ (n + 1)) ≠ 0,
    (g (i.val % 2 ^ (n + 1))).constMulCost) = 2 ^ r • ∑ j : ZMod (2 ^ n), (f j.val).constMulCost
  rw [filter_true_of_mem fun _ _ => hg _]
  rw [← (bitReversalPack (n + 1) r).sum_comp, Fintype.sum_prod_type_right]
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), hb, ZMod.card]

/-- The first two stages only use fourth roots of unity. -/
theorem mulVecCost_twiddleMatrix_eq_zero {t n : ℕ} (h : n ≤ 1) :
    (twiddleMatrix t (n + 1)).mulVecCost = 0 := by
  have hd : 2 ^ (n + 1) ∣ 4 := pow_dvd_pow 2 (show n + 1 ≤ 2 by omega)
  rw [twiddleMatrix_eq_diagonal, mulVecCost_diagonal]
  refine sum_eq_zero fun i _ => ?_
  split
  · rw [constMulCost_exp_neg (by positivity), ite_eq_left (dvd_mul_of_dvd_right hd _)]
  · exact constMulCost_one

/-- In a half-block of length `4d`, two fourth roots save three operations each
and two more eighth roots save one each, compared with general constants. -/
private theorem twiddle_half_cost (d : ℕ) {N : ℕ} [NeZero N] (hN : N = 4 * d) :
    (∑ j : ZMod N, (cexp (-(2 * π * I * j.val / (8 * d : ℕ)))).constMulCost) +
      (8, 8) = (3 * N, 3 * N) := by
  have : NeZero d := ⟨fun h => NeZero.ne N (by simp [hN, h])⟩
  subst N
  have h₂ := ZMod.sum_ite_dvd_val (m := 2) (n := 4 * d) (by omega)
    (fun _ => (2, 2) : ℕ → ℕ × ℕ)
  have h₄ := ZMod.sum_ite_dvd_val (m := 4) (n := 4 * d) (by omega)
    (fun _ => (1, 1) : ℕ → ℕ × ℕ)
  rw [show 4 * d / 2 = 2 * d by omega, sum_const, card_univ, ZMod.card] at h₂
  rw [show 4 * d / 4 = d by omega, sum_const, card_univ, ZMod.card] at h₄
  have h8 : ((8, 8) : ℕ × ℕ) = 2 • ((2, 2) : ℕ × ℕ) + 4 • ((1, 1) : ℕ × ℕ) := by decide
  rw [h8, ← h₂, ← h₄, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _j : ZMod (4 * d), ((3, 3) : ℕ × ℕ) := by
      refine sum_congr rfl fun j _ => ?_
      have e₄ : 8 * d ∣ j.val * 4 ↔ 2 * d ∣ j.val := by
        rw [show 8 * d = 2 * d * 4 by ring, Nat.mul_dvd_mul_iff_right (by decide : 0 < 4)]
      have e₈ : 8 * d ∣ j.val * 8 ↔ d ∣ j.val := by
        rw [mul_comm 8, Nat.mul_dvd_mul_iff_right (by decide : 0 < 8)]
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
    rw [show 2 ^ (n + 2 + 1) = 8 * 2 ^ n by ring]
    exact twiddle_half_cost (2 ^ n) (by ring)
  have he : (8 * 2 ^ r, 8 * 2 ^ r) = (2 ^ r : ℕ) • ((8, 8) : ℕ × ℕ) := by
    simp [Prod.smul_mk, mul_comm]
  rw [he, ← smul_add, h, show n + 3 + r - 1 = n + 2 + r by omega, pow_add 2 (n + 2)]
  simp [Prod.smul_mk, mul_assoc, mul_comm]

/-- The arithmetic cost through stage `n` at fixed transform length `2 ^ t`. -/
private def partialCost (t n : ℕ) : ℕ × ℕ :=
  factorizationCost ((List.range n).flatMap fun i =>
    [twiddleMatrix t (i + 1), butterflyMatrix t (i + 1)])

private theorem partialCost_succ {t n : ℕ} (hn : n < t) :
    partialCost t (n + 1) = partialCost t n + (twiddleMatrix t (n + 1)).mulVecCost +
      (0, 2 * 2 ^ t) := by
  simp [partialCost, List.range_succ, mulVecCost_butterflyMatrix hn, add_assoc]

/-- The savings for the last included stage double when we step back one stage.
Keep the subtraction on the left to avoid truncated natural subtraction. -/
private theorem partialCost_add {t n : ℕ} (hn : n + 2 ≤ t) :
    partialCost t (n + 2) + (5 * 2 ^ t, 5 * 2 ^ t) =
      (3 * 2 ^ (t - 1) * (n + 2) + 8 * 2 ^ (t - (n + 2)),
       7 * 2 ^ (t - 1) * (n + 2) + 8 * 2 ^ (t - (n + 2))) := by
  have ht : 2 ^ t = 2 ^ (t - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  induction n with
  | zero =>
    have h : 2 ^ (t - 1) = 2 ^ (t - 2) * 2 := by
      rw [← pow_succ, show t - 2 + 1 = t - 1 by omega]
    rw [partialCost_succ hn, partialCost_succ (by omega),
      mulVecCost_twiddleMatrix_eq_zero (by omega),
      mulVecCost_twiddleMatrix_eq_zero (by omega)]
    ext <;> simp [partialCost, ht, h] <;> ring
  | succ n ih =>
    have h : 2 ^ (t - (n + 2)) = 2 ^ (t - (n + 3)) * 2 := by
      rw [← pow_succ, show t - (n + 3) + 1 = t - (n + 2) by omega]
    have hp := ih (by omega)
    have hw := mulVecCost_twiddleMatrix_add (n := n) hn
    rw [partialCost_succ (n := n + 2) hn]
    rw [h] at hp
    rw [show n + 1 + 2 = n + 3 by omega]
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
    ((factorizationCost (sandeTukeyFactors t)).1 : ℤ) = 3 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 ∧
    ((factorizationCost (sandeTukeyFactors t)).2 : ℤ) = 7 * 2 ^ (t - 1) * t - 5 * 2 ^ t + 8 := by
  have hp := partialCost_add (n := t - 2) (t := t) (by omega)
  rw [Nat.sub_add_cancel ht, Nat.sub_self, pow_zero, mul_one] at hp
  have he : factorizationCost (sandeTukeyFactors t) = partialCost t t := by
    simp [sandeTukeyFactors_def, partialCost]
  rw [he]
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
  zify at h₁ h₂
  constructor <;> linarith

/-- Cooley–Tukey has the same cost as Sande–Tukey, including lengths one and two. -/
@[simp] theorem factorizationCost_cooleyTukeyFactors (t : ℕ) :
    factorizationCost (cooleyTukeyFactors t) = factorizationCost (sandeTukeyFactors t) := by
  rw [cooleyTukeyFactors_eq_reverse, factorizationCost_reverse]

end TauCeti
