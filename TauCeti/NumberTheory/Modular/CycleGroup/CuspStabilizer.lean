/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.CycleGroup
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# The translation stabilizer of a modular cycle group

A nonempty reduced word of half-turns sends a point high in the upper half-plane into a unit
half-disc.
The translations in the cycle group therefore come from powers of the period translation.
-/

open scoped MatrixGroups

namespace TauCeti.ModularGroup

private abbrev modularT : PSL(2, ℤ) := ModularGroup.T

private def periodicCenter (n : List ℕ) (i : Fin n.length × ℤ) : ℤ :=
  (n.take i.1.val).sum + i.2 * (n.sum : ℤ)

private theorem periodicCenter_separated {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a)
    {i j : Fin n.length × ℤ} (hij : i ≠ j) :
    periodicCenter n i + 2 ≤ periodicCenter n j ∨
      periodicCenter n j + 2 ≤ periodicCenter n i := by
  let a (k : ℕ) : ℤ := (n.take k).sum
  have hmono : Monotone a := by
    intro k l hkl
    have htake : n.take k <+: n.take l := List.take_isPrefix_take.mpr (Or.inl hkl)
    dsimp only [a]
    exact_mod_cast htake.sublist.sum_le_sum (fun b _ => Nat.zero_le b)
  have hgap {k l : ℕ} (hkl : k < l) (hl : l ≤ n.length) : a k + 2 ≤ a l := by
    have hk := hkl.trans_le hl
    calc
      a k + 2 ≤ a (k + 1) := by
        dsimp only [a]
        rw [List.sum_take_succ _ _ hk]
        exact_mod_cast Nat.add_le_add_left (hdigits _ (List.getElem_mem hk)) (n.take k).sum
      _ ≤ a l := hmono hkl
  have hcross (i j : Fin n.length) (p q : ℤ) (hpq : p < q) :
      periodicCenter n (i, p) + 2 ≤ periodicCenter n (j, q) := by
    have hp : (p + 1) * (n.sum : ℤ) ≤ q * (n.sum : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hi : a i.val + 2 ≤ (n.sum : ℤ) := by
      simpa only [a, List.take_length] using hgap i.isLt le_rfl
    have hj : 0 ≤ a j.val := Int.natCast_nonneg _
    change a i.val + p * (n.sum : ℤ) + 2 ≤ a j.val + q * (n.sum : ℤ)
    linarith only [hp, hi, hj]
  have hsame (i j : Fin n.length) (p : ℤ) (hij : i < j) :
      periodicCenter n (i, p) + 2 ≤ periodicCenter n (j, p) := by
    change a i.val + p * (n.sum : ℤ) + 2 ≤ a j.val + p * (n.sum : ℤ)
    linarith only [hgap hij j.isLt.le]
  rcases i with ⟨i, p⟩
  rcases j with ⟨j, q⟩
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact Or.inl (hcross i j p q hpq)
  · have hne : i ≠ j := fun h => hij (by rw [h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (hsame i j _ h)
    · exact Or.inr (hsame j i _ h)
  · exact Or.inr (hcross j i q p hqp)

private theorem periodTranslation_zpow (n : List ℕ) (m : ℤ) :
    (modularT ^ n.sum) ^ m = modularT ^ (m * (n.sum : ℤ)) := by
  rw [mul_comm, zpow_mul, zpow_natCast]

private def halfTurnWord (n : List ℕ) (l : List (Fin n.length × ℤ)) : PSL(2, ℤ) :=
  (l.map fun i => halfTurn (periodicCenter n i)).prod

private theorem exists_reduced_cons {n : List ℕ} (i : Fin n.length × ℤ)
    (l : List (Fin n.length × ℤ)) (hl : l.IsChain (· ≠ ·)) :
    ∃ l', l'.IsChain (· ≠ ·) ∧ halfTurn (periodicCenter n i) * halfTurnWord n l =
      halfTurnWord n l' := by
  cases l with
  | nil => exact ⟨[i], List.isChain_singleton _, rfl⟩
  | cons j l =>
    by_cases hij : i = j
    · subst j
      refine ⟨l, hl.tail, ?_⟩
      change halfTurn (periodicCenter n i) *
        (halfTurn (periodicCenter n i) * halfTurnWord n l) = halfTurnWord n l
      rw [← mul_assoc, halfTurn_mul_self, one_mul]
    · exact ⟨i :: j :: l, List.isChain_cons_cons.mpr ⟨hij, hl⟩, rfl⟩

-- Move the period translation to the left and cancel adjacent equal half-turns.
private theorem exists_reduced_halfTurnWord {n : List ℕ} {g : PSL(2, ℤ)} (hg : g ∈ cycleGroup n) :
    ∃ (m : ℤ) (l : List (Fin n.length × ℤ)), l.IsChain (· ≠ ·) ∧
      g = (modularT ^ n.sum) ^ m * halfTurnWord n l := by
  let P := modularT ^ n.sum
  let Reduced (x : PSL(2, ℤ)) :=
    ∃ (m : ℤ) (l : List (Fin n.length × ℤ)), l.IsChain (· ≠ ·) ∧ x = P ^ m * halfTurnWord n l
  have hleftP (j : ℤ) {x : PSL(2, ℤ)} : Reduced x → Reduced (P ^ j * x) := by
    rintro ⟨m, l, hl, rfl⟩
    exact ⟨j + m, l, hl, by rw [zpow_add, mul_assoc]⟩
  have hleftR (k : Fin n.length) {x : PSL(2, ℤ)} :
      Reduced x → Reduced (halfTurn (periodicCenter n (k, 0)) * x) := by
    rintro ⟨m, l, hl, rfl⟩
    have hcenter : periodicCenter n (k, 0) =
        m * (n.sum : ℤ) + periodicCenter n (k, -m) := by
      simp only [periodicCenter, zero_mul, add_zero, neg_mul]
      ring
    have hshift : halfTurn (periodicCenter n (k, 0)) * P ^ m =
        P ^ m * halfTurn (periodicCenter n (k, -m)) := by
      dsimp only [P]
      rw [periodTranslation_zpow, hcenter, halfTurn_add, zpow_neg, mul_assoc, mul_assoc,
        inv_mul_cancel, mul_one]
    obtain ⟨l', hl', heq⟩ := exists_reduced_cons (k, -m) l hl
    exact ⟨m, l', hl', by rw [← mul_assoc, hshift, mul_assoc, heq]⟩
  have hg' : g ∈ Subgroup.closure
      ({P} ∪ Set.range (fun k : Fin n.length => halfTurn (periodicCenter n (k, 0)))) := by
    simpa only [cycleGroup_def, periodicCenter, zero_mul, add_zero] using hg
  refine Subgroup.closure_induction_left (p := fun x _ => Reduced x) ?_ ?_ ?_ hg'
  · exact ⟨0, [], List.isChain_nil, by simp [halfTurnWord]⟩
  · intro x hx y _ hy
    rcases hx with hx | ⟨k, rfl⟩
    · obtain rfl : x = P := hx
      simpa only [zpow_one] using hleftP 1 hy
    · exact hleftR k hy
  · intro x hx y _ hy
    rcases hx with hx | ⟨k, rfl⟩
    · obtain rfl : x = P := hx
      simpa only [zpow_neg_one] using hleftP (-1) hy
    · rw [halfTurn_inv]
      exact hleftR k hy

private theorem im_modularT_zpow_smul (m : ℤ) (z : UpperHalfPlane) :
    (modularT ^ m • z).im = z.im := by
  change ((ModularGroup.T : PSL(2, ℤ)) ^ m • z).im = z.im
  rw [← QuotientGroup.mk_zpow, UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul,
    UpperHalfPlane.vadd_im]

private def centerNormSq (a : ℤ) (z : UpperHalfPlane) : ℝ :=
  Complex.normSq ((z : ℂ) - (a : ℂ))

private theorem centerNormSq_eq (a : ℤ) (z : UpperHalfPlane) :
    centerNormSq a z = (z.re - (a : ℝ)) ^ 2 + z.im ^ 2 := by
  simp [centerNormSq, Complex.normSq_apply, pow_two]

private theorem centerNormSq_halfTurn_lt_one (a : ℤ) (z : UpperHalfPlane)
    (hz : 1 < centerNormSq a z) : centerNormSq a (halfTurn a • z) < 1 := by
  rw [centerNormSq, coe_halfTurn_smul, sub_right_comm, sub_self, zero_sub, one_div,
    Complex.normSq_neg, Complex.normSq_inv]
  exact inv_lt_one_of_one_lt₀ hz

private theorem one_lt_centerNormSq_of_one_lt_im (a : ℤ) {z : UpperHalfPlane} (hz : 1 < z.im) :
    1 < centerNormSq a z := by
  rw [centerNormSq_eq]
  exact ((one_lt_sq_iff_one_lt_abs _).mpr (hz.trans_le (le_abs_self _))).trans_le
    (le_add_of_nonneg_left (sq_nonneg _))

private theorem one_lt_centerNormSq_of_separated {a b : ℤ} {z : UpperHalfPlane}
    (hsep : a + 2 ≤ b ∨ b + 2 ≤ a) (hz : centerNormSq b z < 1) : 1 < centerNormSq a z := by
  rw [centerNormSq_eq] at hz ⊢
  have hre := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp
    ((le_add_of_nonneg_right (sq_nonneg z.im)).trans_lt hz))
  have hdist : 1 < |z.re - (a : ℝ)| := by
    rcases hsep with hab | hba
    · have hs : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
      exact (show 1 < z.re - (a : ℝ) by linarith only [hs, hre.1]).trans_le (le_abs_self _)
    · have hs : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hba
      exact (show 1 < -(z.re - (a : ℝ)) by linarith only [hs, hre.2]).trans_le (neg_le_abs _)
  exact ((one_lt_sq_iff_one_lt_abs _).mpr hdist).trans_le (le_add_of_nonneg_right (sq_nonneg _))

-- A nonempty reduced word takes a point of height greater than one into its first disk.
private theorem centerNormSq_halfTurnWord_lt_one {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a)
    {z : UpperHalfPlane} (hz : 1 < z.im) (i : Fin n.length × ℤ)
    (l : List (Fin n.length × ℤ)) (hl : (i :: l).IsChain (· ≠ ·)) :
    centerNormSq (periodicCenter n i) (halfTurnWord n (i :: l) • z) < 1 := by
  induction l generalizing i with
  | nil =>
    simpa only [halfTurnWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using centerNormSq_halfTurn_lt_one _ _ (one_lt_centerNormSq_of_one_lt_im _ hz)
  | cons j l ih =>
    obtain ⟨hij, hjl⟩ := List.isChain_cons_cons.mp hl
    change centerNormSq (periodicCenter n i)
      ((halfTurn (periodicCenter n i) * halfTurnWord n (j :: l)) • z) < 1
    rw [mul_smul]
    exact centerNormSq_halfTurn_lt_one _ _
      (one_lt_centerNormSq_of_separated (periodicCenter_separated hdigits hij) (ih j hjl))

/-- For a cycle with all digits at least two, the translations in its cycle group are exactly
the powers of the translation by its digit sum. -/
public theorem cycleGroup_cuspStabilizer (n : List ℕ) (hdigits : ∀ a ∈ n, 2 ≤ a) :
    cycleGroup n ⊓ Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ)) =
      Subgroup.zpowers ((ModularGroup.T : PSL(2, ℤ)) ^ n.sum) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨m, l, hl, rfl⟩ := exists_reduced_halfTurnWord hg.1
    cases l with
    | nil =>
      simpa only [halfTurnWord, List.map_nil, List.prod_nil, mul_one] using
        Subgroup.zpow_mem_zpowers (modularT ^ n.sum) m
    | cons i l =>
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hg.2
      let z : UpperHalfPlane := ⟨⟨0, 2⟩, by norm_num⟩
      have hz : 1 < z.im := by change (1 : ℝ) < 2; norm_num
      have him : (halfTurnWord n (i :: l) • z).im = z.im := by
        have heq := congrArg (fun g : PSL(2, ℤ) => (g • z).im) hr
        simpa only [mul_smul, periodTranslation_zpow, im_modularT_zpow_smul] using heq.symm
      exact (not_lt_of_gt (one_lt_centerNormSq_of_one_lt_im _ (him.symm ▸ hz))
        (centerNormSq_halfTurnWord_lt_one hdigits hz i l hl)).elim
  · refine le_inf (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · exact T_pow_sum_mem_cycleGroup n
    · exact (Subgroup.zpowers modularT).pow_mem (Subgroup.mem_zpowers modularT) n.sum

end TauCeti.ModularGroup
