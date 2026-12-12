/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A short return from many near returns

Vinogradov's lemma turns many near returns of a circle rotation into one short,
accurate return. The least gap q between observations works even when only a
subset of the near returns is recorded.

Group the observations by the integer determinant of their rounded multiples
with the rounded multiple at q. Counting within each group gives a first estimate.
It forces every determinant to have absolute value below one. Counting again in
the resulting single group gives the sharper error bound.

## References

* T. Tao, *Higher Order Fourier Analysis*, §1.1.2, Lemma 1.1.14, p. 15.
-/

public section

open Finset

namespace TauCeti

private theorem exists_span_of_separated (S : Finset ℤ) {q : ℝ} (hS : S.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → q ≤ (j : ℝ) - i) :
    ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ ((S.card : ℝ) - 1) * q ≤ (j : ℝ) - i := by
  induction S using Finset.induction_on_max with
  | empty => simp at hS
  | insert a S htop ih =>
    have ha : a ∉ S := fun h ↦ (lt_irrefl a) (htop a h)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, a, by simp, le_rfl, by simp⟩
    obtain ⟨i, hi, j, hj, hij, hspan⟩ := ih hne
      (fun i hi j hj hij ↦ hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hgap := hsep j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self ..) (htop j hj)
    refine ⟨i, Finset.mem_insert_of_mem hi, a, Finset.mem_insert_self .., (htop i hi).le, ?_⟩
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith only [hspan, hgap]

/-- Points separated by q and with scaled diameter at most D have at most D / (qt)
gaps when both scales are positive. The inequality also covers an empty set or t=0. -/
private theorem gap_count (S : Finset ℤ) {q t D : ℝ} (hq : 0 < q) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → q ≤ (j : ℝ) - i)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, i < j → ((j : ℝ) - i) * t ≤ D) :
    ((S.card : ℝ) - 1) * q * t ≤ D := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_mul]
    linarith [mul_nonneg hq.le ht]
  obtain ⟨i, hi, j, hj, hij, hspan⟩ := exists_span_of_separated S hS hsep
  apply (mul_le_mul_of_nonneg_right hspan ht).trans
  rcases hij.eq_or_lt with rfl | hlt
  · simpa using hD
  · exact hdiam i hi j hj hlt

/-- Two points in a nontrivial finite set realize its least positive gap. -/
private theorem min_gap (S : Finset ℤ) (hs : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → j - i ≤ y - x := by
  let P := (S.product S).filter fun z ↦ z.1 < z.2
  have hmem {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : (x, y) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hP : P.Nonempty := by
    obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hs
    rcases hne.lt_or_gt with h | h
    · exact ⟨_, hmem hx hy h⟩
    · exact ⟨_, hmem hy hx h⟩
  obtain ⟨⟨i, j⟩, hp, hmin⟩ := Finset.exists_min_image P (fun z ↦ z.2 - z.1) hP
  obtain ⟨hij, hlt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  exact ⟨i, hi, j, hj, hlt, fun x hx y hy hxy ↦ hmin (x, y) (hmem hx hy hxy)⟩

/-- Integer determinant of the rounded multiples at indices q and n. -/
private noncomputable def windingInt (a : ℝ) (q n : ℤ) : ℤ :=
  q * round (n * a) - n * round (q * a)

private noncomputable def roundingError (a : ℝ) (k : ℤ) : ℝ := k * a - round (k * a)

private theorem abs_roundingError (a : ℝ) (k : ℤ) :
    |roundingError a k| = ‖k • (a : UnitAddCircle)‖ := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, UnitAddCircle.norm_eq]
  rfl

private theorem windingInt_real (a : ℝ) (q n : ℤ) :
    (windingInt a q n : ℝ) = n * roundingError a q - q * roundingError a n := by
  unfold windingInt roundingError
  push_cast
  ring

private theorem abs_windingInt_le {a ε N : ℝ} {q n : ℤ} (hq : 0 < q) (hn : |(n : ℝ)| ≤ N)
    (hg : ‖n • (a : UnitAddCircle)‖ ≤ ε) :
    |(windingInt a q n : ℝ)| ≤ N * ‖q • (a : UnitAddCircle)‖ + q * ε := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  rw [windingInt_real]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hqr, abs_roundingError, abs_roundingError]
  exact add_le_add (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hg hqr)

private theorem windingInt_fiber_diam {a ε : ℝ} {q i j : ℤ} (hq : 0 < q)
    (hi : ‖i • (a : UnitAddCircle)‖ ≤ ε) (hj : ‖j • (a : UnitAddCircle)‖ ≤ ε)
    (he : windingInt a q i = windingInt a q j) :
    ((j : ℝ) - i) * ‖q • (a : UnitAddCircle)‖ ≤ 2 * q * ε := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  have he' := congrArg (fun z : ℤ ↦ (z : ℝ)) he
  change (windingInt a q i : ℝ) = (windingInt a q j : ℝ) at he'
  rw [windingInt_real, windingInt_real] at he'
  have hid : ((j : ℝ) - i) * roundingError a q =
      q * (roundingError a j - roundingError a i) := by linear_combination -he'
  calc
    _ ≤ |(j : ℝ) - i| * |roundingError a q| := by
      rw [abs_roundingError]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ = (q : ℝ) * |roundingError a j - roundingError a i| := by
      rw [← abs_mul, hid, abs_mul, abs_of_nonneg hqr]
    _ ≤ (q : ℝ) * (ε + ε) := by
      apply mul_le_mul_of_nonneg_left _ hqr
      exact (abs_sub _ _).trans (add_le_add (by simpa only [abs_roundingError] using hj)
        (by simpa only [abs_roundingError] using hi))
    _ = _ := by ring

private theorem card_in_real_interval (S : Finset ℤ) {x : ℝ} (hx : 0 ≤ x)
    (hs : ∀ i ∈ S, |(i : ℝ)| ≤ x) : (S.card : ℝ) ≤ 2 * x + 1 := by
  have hh := gap_count S (q := 1) (t := 1) (D := 2 * x) one_pos zero_le_one
    (by positivity) (fun i _ j _ hij ↦ by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega))
    (fun i hi j hj _ ↦ by linarith [(abs_le.mp (hs i hi)).1, (abs_le.mp (hs j hj)).2])
  linarith

private theorem winding_count (S : Finset ℤ) {a ε N : ℝ} {q : ℤ}
    (hN : 0 ≤ N) (he : 0 ≤ ε) (hq : 0 < q)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → (q : ℝ) ≤ (j : ℝ) - i)
    (hb : ∀ i ∈ S, |(i : ℝ)| ≤ N)
    (hg : ∀ i ∈ S, ‖i • (a : UnitAddCircle)‖ ≤ ε) :
    (S.card : ℝ) * ‖q • (a : UnitAddCircle)‖ ≤
      (2 * (N * ‖q • (a : UnitAddCircle)‖ + q * ε) + 1) *
        (2 * ε + ‖q • (a : UnitAddCircle)‖) := by
  let f := windingInt a q
  let t := ‖q • (a : UnitAddCircle)‖
  have ht : 0 ≤ t := norm_nonneg _
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : ((S.image f).card : ℝ) ≤ 2 * (N * t + q * ε) + 1 := by
    refine card_in_real_interval _ (by positivity) ?_
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact abs_windingInt_le hq (hb i hi) (hg i hi)
  have hc (z : ℤ) : ((S.filter fun i ↦ f i = z).card : ℝ) * t ≤ 2 * ε + t := by
    have hh := gap_count (S.filter fun i ↦ f i = z) hqr ht
      (show 0 ≤ 2 * (q : ℝ) * ε by positivity)
      (fun i hi j hj ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
      (fun i hi j hj _ ↦ windingInt_fiber_diam hq (hg i (mem_filter.mp hi).1)
        (hg j (mem_filter.mp hj).1) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    apply le_of_mul_le_mul_left _ hqr
    linarith only [hh]
  have hsum : S.card = ∑ z ∈ S.image f, (S.filter fun i ↦ f i = z).card :=
    card_eq_sum_card_fiberwise (fun i hi ↦ mem_image_of_mem f hi)
  rw [hsum, Nat.cast_sum, sum_mul]
  refine (sum_le_sum (fun z _ ↦ hc z)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem min_gap_bound {M N δ q : ℝ} (hm : δ * N ≤ M) (hlarge : 100 ≤ δ * N)
    (hd : 0 < δ) (hN : 0 < N) (hq : 0 < q) (hspan : (M - 1) * q ≤ 2 * N) :
    q ≤ 3 / δ := by
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hN
  linarith [mul_le_mul_of_nonneg_right hm hq.le, mul_le_mul_of_nonneg_right hlarge hq.le]

private theorem winding_bound {M N δ ε t q : ℝ} (hN : 0 < N) (he : 0 ≤ ε)
    (hd : 100 * ε < δ) (hm : δ * N ≤ M) (hq : q ≤ 3 / δ) (ht : 0 ≤ t) (ht' : t ≤ 2 * ε)
    (hc : M * t ≤ (2 * (N * t + q * ε) + 1) * (2 * ε + t)) : t ≤ 9 * ε / (δ * N) := by
  have hd' : 0 < δ := by linarith
  have hqe : q * ε ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hq he).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hd']
    linarith
  have hle : δ * N * t ≤ (2 * (N * t) + 2) * (4 * ε) := by
    refine (mul_le_mul_of_nonneg_right hm ht).trans (hc.trans ?_)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hd.le (mul_nonneg hN.le ht)]

private theorem one_fiber_bound (S : Finset ℤ) {a ε N δ : ℝ} {q : ℤ}
    (hN : 0 < N) (he : 0 ≤ ε) (hd : 100 * ε < δ) (hl : 100 ≤ δ * N)
    (hm : δ * N ≤ S.card) (hq : 0 < q) (hq' : (q : ℝ) ≤ 3 / δ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → (q : ℝ) ≤ (j : ℝ) - i)
    (hb : ∀ i ∈ S, |(i : ℝ)| ≤ N)
    (hg : ∀ i ∈ S, ‖i • (a : UnitAddCircle)‖ ≤ ε)
    (ht : ‖q • (a : UnitAddCircle)‖ ≤ 2 * ε) :
    ((S.card : ℝ) - 1) * ‖q • (a : UnitAddCircle)‖ ≤ 2 * ε ∧
      ‖q • (a : UnitAddCircle)‖ ≤ (200 / 99) * ε / (δ * N) := by
  have hd' : 0 < δ := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hw := winding_bound hN he hd hm hq' (norm_nonneg _) ht
    (winding_count S hN.le he hq hsep hb hg)
  have hz (i : ℤ) (hi : i ∈ S) : windingInt a q i = 0 := by
    have hh := abs_windingInt_le hq (hb i hi) (hg i hi)
    have hlt : |(windingInt a q i : ℝ)| < 1 := by
      apply lt_of_mul_lt_mul_left _ hd'.le
      have h1 := (le_div_iff₀ (mul_pos hd' hN)).mp hw
      have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd').mp hq') he
      linarith only [mul_le_mul_of_nonneg_left hh hd'.le, h1, h2, hd, he]
    have hlt' : |windingInt a q i| < 1 := by exact_mod_cast hlt
    obtain ⟨hlower, hupper⟩ := abs_lt.mp hlt'
    omega
  have hdiam := gap_count S hqr (norm_nonneg (q • (a : UnitAddCircle)))
    (show 0 ≤ 2 * (q : ℝ) * ε by positivity) hsep
    (fun i hi j hj _ ↦ windingInt_fiber_diam hq (hg i hi) (hg j hj)
      ((hz i hi).trans (hz j hj).symm))
  have hfinal : ((S.card : ℝ) - 1) * ‖q • (a : UnitAddCircle)‖ ≤ 2 * ε := by
    apply le_of_mul_le_mul_left _ hqr
    linarith only [hdiam]
  refine ⟨hfinal, (le_div_iff₀ (mul_pos hd' hN)).mpr ?_⟩
  have hs : 99 / 100 * (δ * N) ≤ (S.card : ℝ) - 1 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg (q • (a : UnitAddCircle))), hfinal]

/-- A dense set of near returns to zero supplies a positive return time at most
`3 / δ`. The least gap realizes the bound with error at most `2 * ε / (S.card - 1)`.
The selected observations need not form the entire set of returns. -/
theorem vinogradov_lemma (S : Finset ℤ) (α : UnitAddCircle) {N ε δ : ℝ}
    (hd : 100 * ε < δ) (hl : 100 ≤ δ * N)
    (hm : δ * N ≤ S.card) (hb : ∀ i ∈ S, |(i : ℝ)| ≤ N)
    (hg : ∀ i ∈ S, ‖i • α‖ ≤ ε) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ 3 / δ ∧ ((S.card : ℝ) - 1) * ‖q • α‖ ≤ 2 * ε ∧
      ‖q • α‖ ≤ (200 / 99) * ε / (δ * N) := by
  obtain ⟨i, hi, j, hj, hij, hsep⟩ := min_gap S
    (by exact_mod_cast (show (2 : ℝ) ≤ S.card by linarith))
  have he : 0 ≤ ε := (norm_nonneg _).trans (hg i hi)
  have hN : 0 < N := pos_of_mul_pos_right (by linarith : 0 < δ * N) (by linarith)
  let q := j - i
  have hq : 0 < q := sub_pos.mpr hij
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsr : ∀ x ∈ S, ∀ y ∈ S, x < y → (q : ℝ) ≤ (y : ℝ) - x :=
    fun x hx y hy hxy ↦ by exact_mod_cast hsep x hx y hy hxy
  have hspan := gap_count S hqr zero_le_one (show 0 ≤ 2 * N by positivity) hsr
    (fun x hx y hy _ ↦ by linarith [(abs_le.mp (hb x hx)).1, (abs_le.mp (hb y hy)).2])
  rw [mul_one] at hspan
  have hq' := min_gap_bound hm hl (by linarith) hN hqr hspan
  have ht : ‖q • α‖ ≤ 2 * ε := by
    rw [show q = j - i from rfl, sub_smul]
    exact (norm_sub_le _ _).trans (by linarith [hg i hi, hg j hj])
  refine ⟨q, by omega, hq', ?_⟩
  induction α using QuotientAddGroup.induction_on with
  | _ a => exact one_fiber_bound (a := a) S hN he hd hl hm hq hq' hsr hb hg ht

end TauCeti
