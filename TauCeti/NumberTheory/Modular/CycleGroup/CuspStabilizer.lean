/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.CycleGroup
import TauCeti.Algebra.Order.BigOperators.Group.List

/-!
# The translation stabilizer of a modular cycle group

For a list `n` with all digits at least two, `cycleGroup_cuspStabilizer` proves
`cycleGroup n ⊓ Subgroup.zpowers T = Subgroup.zpowers (T ^ n.sum)`.

The proof follows Duke, Imamoglu and Tóth. A nonempty reduced word of half-turns sends a point
of height greater than one into the unit half-disc at its first centre. Translations preserve
height, so a translation in the cycle group has an empty reduced half-turn word.

## References

* [W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), 949–990](https://doi.org/10.4007/annals.2016.184.3.8),
  Theorem 1 and its proof on p. 957.
-/

open scoped MatrixGroups
open _root_.ModularGroup UpperHalfPlane

namespace TauCeti.ModularGroup

private def periodicCenter (n : List ℕ) (i : Fin n.length × ℤ) : ℤ :=
  (n.take i.1.val).sum + i.2 * (n.sum : ℤ)

private theorem periodicCenter_separated {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a)
    {i j : Fin n.length × ℤ} (hij : i ≠ j) :
    periodicCenter n i + 2 ≤ periodicCenter n j ∨
      periodicCenter n j + 2 ≤ periodicCenter n i := by
  have hcross (i j : Fin n.length) (p q : ℤ) (hpq : p < q) :
      periodicCenter n (i, p) + 2 ≤ periodicCenter n (j, q) := by
    have hp : (p + 1) * (n.sum : ℤ) ≤ q * (n.sum : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hprefix := List.sum_take_add_le_sum_take hdigits i.isLt i.isLt
    rw [List.take_length] at hprefix
    have hi : ((n.take i.val).sum : ℤ) + 2 ≤ (n.sum : ℤ) := by exact_mod_cast hprefix
    have hj : 0 ≤ ((n.take j.val).sum : ℤ) := Int.natCast_nonneg _
    simp only [periodicCenter]
    linarith only [hp, hi, hj]
  have hsame (i j : Fin n.length) (p : ℤ) (hij : i < j) :
      periodicCenter n (i, p) + 2 ≤ periodicCenter n (j, p) := by
    have hgap : ((n.take i.val).sum : ℤ) + 2 ≤ ((n.take j.val).sum : ℤ) := by
      exact_mod_cast List.sum_take_add_le_sum_take hdigits hij i.isLt
    simp only [periodicCenter]
    linarith only [hgap]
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
    ((T : PSL(2, ℤ)) ^ n.sum) ^ m = (T : PSL(2, ℤ)) ^ (m * (n.sum : ℤ)) := by
  rw [mul_comm, zpow_mul, zpow_natCast]

private def halfTurnWord (l : List ℤ) : PSL(2, ℤ) := (l.map halfTurn).prod

private theorem halfTurnWord_nil : halfTurnWord [] = 1 := by
  simp [halfTurnWord]

private theorem halfTurnWord_cons (c : ℤ) (l : List ℤ) :
    halfTurnWord (c :: l) = halfTurn c * halfTurnWord l := by
  simp [halfTurnWord]

private theorem exists_reduced_cons (c : ℤ) (l : List ℤ) (hl : l.IsChain (· ≠ ·)) :
    ∃ l', (∀ a ∈ l', a = c ∨ a ∈ l) ∧ l'.IsChain (· ≠ ·) ∧
      halfTurn c * halfTurnWord l = halfTurnWord l' := by
  cases l with
  | nil => exact ⟨[c], by simp, List.isChain_singleton _, (halfTurnWord_cons _ _).symm⟩
  | cons d l =>
    by_cases hcd : c = d
    · subst d
      refine ⟨l, fun a ha ↦ Or.inr (List.mem_cons_of_mem _ ha), hl.tail, ?_⟩
      rw [halfTurnWord_cons, ← mul_assoc, halfTurn_mul_self, one_mul]
    · exact ⟨c :: d :: l, by simp, List.isChain_cons_cons.mpr ⟨hcd, hl⟩,
        (halfTurnWord_cons _ _).symm⟩

/-- Every element of the cycle group is a period translation followed by a product of half-turns
about cycle centres, with distinct adjacent centres. -/
public theorem exists_reduced_halfTurnWord {n : List ℕ} {g : PSL(2, ℤ)} (hg : g ∈ cycleGroup n) :
    ∃ (m : ℤ) (l : List ℤ), (∀ a ∈ l, a ∈ cycleCenters n) ∧ l.IsChain (· ≠ ·) ∧
      g = ((T : PSL(2, ℤ)) ^ n.sum) ^ m * (l.map halfTurn).prod := by
  let Reduced (x : PSL(2, ℤ)) :=
    ∃ (m : ℤ) (l : List ℤ), (∀ a ∈ l, a ∈ cycleCenters n) ∧ l.IsChain (· ≠ ·) ∧
      x = ((T : PSL(2, ℤ)) ^ n.sum) ^ m * halfTurnWord l
  have hleftP (j : ℤ) {x : PSL(2, ℤ)} :
      Reduced x → Reduced (((T : PSL(2, ℤ)) ^ n.sum) ^ j * x) := by
    rintro ⟨m, l, hmem, hl, rfl⟩
    exact ⟨j + m, l, hmem, hl, by rw [zpow_add, mul_assoc]⟩
  have hleftR (k : Fin n.length) {x : PSL(2, ℤ)} :
      Reduced x → Reduced (halfTurn (n.take k.val).sum * x) := by
    rintro ⟨m, l, hmem, hl, rfl⟩
    let c : ℤ := (n.take k.val).sum + (-m) * (n.sum : ℤ)
    have hc : c ∈ cycleCenters n := mem_cycleCenters_iff.mpr ⟨k.val, k.isLt, -m, rfl⟩
    have hcenter : ((n.take k.val).sum : ℤ) = m * (n.sum : ℤ) + c := by
      dsimp only [c]
      ring
    have hshift : halfTurn (n.take k.val).sum * ((T : PSL(2, ℤ)) ^ n.sum) ^ m =
        ((T : PSL(2, ℤ)) ^ n.sum) ^ m * halfTurn c := by
      -- Conjugating by the period translation shifts the centre by one period per power.
      rw [periodTranslation_zpow, hcenter, halfTurn_add, zpow_neg, mul_assoc, mul_assoc,
        inv_mul_cancel, mul_one]
    obtain ⟨l', hmem', hl', heq⟩ := exists_reduced_cons c l hl
    refine ⟨m, l', fun a ha ↦ (hmem' a ha).elim (fun e ↦ e.symm ▸ hc) (hmem a), hl', ?_⟩
    rw [← mul_assoc, hshift, mul_assoc, heq]
  have hg' : Reduced g := by
    rw [cycleGroup_def] at hg
    refine Subgroup.closure_induction_left (p := fun x _ ↦ Reduced x) ?_ ?_ ?_ hg
    · exact ⟨0, [], by simp, List.isChain_nil, by simp [halfTurnWord_nil]⟩
    · intro x hx y _ hy
      rcases hx with hx | ⟨k, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx]
        simpa only [zpow_one] using hleftP 1 hy
      · exact hleftR k hy
    · intro x hx y _ hy
      rcases hx with hx | ⟨k, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx]
        simpa only [zpow_neg_one] using hleftP (-1) hy
      · rw [halfTurn_inv]
        exact hleftR k hy
  simpa only [Reduced, halfTurnWord] using hg'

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
      have h : 1 < z.re - (a : ℝ) := by linarith only [hs, hre.1]
      exact h.trans_le (le_abs_self _)
    · have hs : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hba
      have h : 1 < -(z.re - (a : ℝ)) := by linarith only [hs, hre.2]
      exact h.trans_le (neg_le_abs _)
  exact ((one_lt_sq_iff_one_lt_abs _).mpr hdist).trans_le (le_add_of_nonneg_right (sq_nonneg _))

private theorem cycleCenters_separated {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a)
    {a b : ℤ} (ha : a ∈ cycleCenters n) (hb : b ∈ cycleCenters n) (hab : a ≠ b) :
    a + 2 ≤ b ∨ b + 2 ≤ a := by
  obtain ⟨i, hi, p, rfl⟩ := mem_cycleCenters_iff.mp ha
  obtain ⟨j, hj, q, rfl⟩ := mem_cycleCenters_iff.mp hb
  have hne : ((⟨i, hi⟩ : Fin n.length), p) ≠ (⟨j, hj⟩, q) :=
    fun heq ↦ hab (congrArg (periodicCenter n) heq)
  simpa only [periodicCenter] using periodicCenter_separated hdigits hne

private theorem centerNormSq_halfTurnWord_lt_one {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a)
    {z : UpperHalfPlane} (hz : 1 < z.im) (a : ℤ) (l : List ℤ)
    (hmem : ∀ c ∈ a :: l, c ∈ cycleCenters n) (hl : (a :: l).IsChain (· ≠ ·)) :
    centerNormSq a (halfTurnWord (a :: l) • z) < 1 := by
  induction l generalizing a with
  | nil =>
    simpa only [halfTurnWord_cons, halfTurnWord_nil, mul_one] using
      centerNormSq_halfTurn_lt_one _ _ (one_lt_centerNormSq_of_one_lt_im a hz)
  | cons b l ih =>
    obtain ⟨hab, hbl⟩ := List.isChain_cons_cons.mp hl
    have ha := hmem a List.mem_cons_self
    have hmem' : ∀ c ∈ b :: l, c ∈ cycleCenters n :=
      fun c hc ↦ hmem c (List.mem_cons_of_mem _ hc)
    rw [halfTurnWord_cons, mul_smul]
    exact centerNormSq_halfTurn_lt_one _ _
      (one_lt_centerNormSq_of_separated (cycleCenters_separated hdigits ha
        (hmem' b List.mem_cons_self) hab) (ih b hmem' hbl))

/-- A nonempty product of half-turns about cycle centres with distinct adjacent centres sends
every point of height greater than one into the open unit half-disc at the first centre, provided
every digit of the cycle is at least two. -/
public theorem normSq_sub_prod_halfTurn_smul_lt_one {n : List ℕ}
    (hdigits : ∀ a ∈ n, 2 ≤ a) {z : UpperHalfPlane} (hz : 1 < z.im) (a : ℤ) (l : List ℤ)
    (hmem : ∀ c ∈ a :: l, c ∈ cycleCenters n) (hl : (a :: l).IsChain (· ≠ ·)) :
    Complex.normSq (((((a :: l).map halfTurn).prod • z : UpperHalfPlane) : ℂ) - (a : ℂ)) < 1 := by
  simpa only [centerNormSq, halfTurnWord] using
    centerNormSq_halfTurnWord_lt_one hdigits hz a l hmem hl

/-- For a cycle with all digits at least two, the translations in its cycle group are exactly
the powers of the translation by its digit sum. -/
public theorem cycleGroup_cuspStabilizer (n : List ℕ) (hdigits : ∀ a ∈ n, 2 ≤ a) :
    cycleGroup n ⊓ Subgroup.zpowers (T : PSL(2, ℤ)) =
      Subgroup.zpowers ((T : PSL(2, ℤ)) ^ n.sum) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨m, l, hmem, hl, rfl⟩ := exists_reduced_halfTurnWord hg.1
    cases l with
    | nil =>
      rw [← halfTurnWord, halfTurnWord_nil, mul_one]
      exact Subgroup.zpow_mem_zpowers _ m
    | cons a l =>
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hg.2
      let z := UpperHalfPlane.mk (⟨0, 2⟩ : ℂ) (by norm_num)
      have hz : 1 < z.im := by norm_num [z, UpperHalfPlane.mk_im]
      have him : (((a :: l).map halfTurn).prod • z).im = z.im := by
        have heq := congrArg (fun g : PSL(2, ℤ) ↦ (g • z).im) hr
        simpa only [mul_smul, periodTranslation_zpow, coe_T_zpow_smul, vadd_im] using heq.symm
      have hout := one_lt_centerNormSq_of_one_lt_im a (him.symm ▸ hz)
      rw [centerNormSq] at hout
      exact (not_lt_of_gt hout (normSq_sub_prod_halfTurn_smul_lt_one hdigits hz a l hmem hl)).elim
  · refine le_inf (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · exact T_pow_sum_mem_cycleGroup n
    · exact (Subgroup.zpowers (T : PSL(2, ℤ))).pow_mem
        (Subgroup.mem_zpowers (T : PSL(2, ℤ))) n.sum

end TauCeti.ModularGroup
