/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.VecNotation

/-!
# Square-root lifting and shelling inequalities

This file develops the scalar **square-root lifting inequality** (Foucart and Rauhut, Lemma 6.14)
and its block-shelling consequences for nonnegative nonincreasing sequences and Euclidean vectors.

For any finite set `s`, function `a : ι → ℝ`, and real numbers `m` and `M`, the squared excess of
the lifting bound satisfies an exact sum-of-squares identity
(`TauCeti.sq_sum_div_sqrt_add_sub_sum_sq`):
`((∑ i ∈ s, a i) / √#s + √#s / 4 * (M - m)) ^ 2 - ∑ i ∈ s, a i ^ 2` equals
`∑ i ∈ s, (M - a i) * (a i - m) + ((∑ i ∈ s, a i) / √#s - √#s / 4 * (M + 3 * m)) ^ 2 +`
`(#s / 2) * m * (M - m)`.
When `0 ≤ a i` and `m ≤ a i ≤ M` on `s`, every term on the right is nonnegative (after replacing
`m` by `max m 0`), yielding the general finite-set square-root lifting inequality
`√(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √#s + √#s / 4 * (M - m)`
(`TauCeti.sqrt_sum_sq_le_of_mem_Icc`) and its exact equality characterization
(`TauCeti.sqrt_sum_sq_eq_of_mem_Icc_iff`): for nonempty `s`, equality holds if and only if
`m = M`, or `m = 0` with every `a i ∈ {0, M}` and `4 * ∑ i ∈ s, a i = #s * M`.
In particular, equality is attained non-constantly on `(1, 0, 0, 0)`, proving that the factor
`1 / 4` cannot be improved (`TauCeti.quarter_le_of_forall_sqrt_sum_sq_le`).

Specialized to a nonincreasing nonnegative sequence `a : Fin (n + 1) → ℝ`, this yields
`√(∑ i, a i ^ 2) ≤ (∑ i, a i) / √(n + 1) + √(n + 1) / 4 * (a 0 - a (Fin.last n))`
(`TauCeti.sqrt_sum_sq_le_of_antitone`). Summing the single-block inequality over consecutive
blocks of length `s` telescopes the endpoint differences `a (l + k * s) - a (l + (k + 1) * s)`
(`TauCeti.sum_sqrt_sum_Ico_sq_le_of_antitone`), yielding the sharpened shelling bounds for the
tail after the `s` largest coordinates in both `ℓ¹`-head and `ℓ²`-head forms, as well as their
specializations to `EuclideanSpace ℝ (Fin (s + m))`.

## Main results

* `TauCeti.sq_sum_div_sqrt_add_sub_sum_sq`: the exact sum-of-squares identity behind square-root
  lifting, valid for all finite sets and real parameters.
* `TauCeti.sqrt_sum_sq_le_div_sqrt_add` and `TauCeti.sqrt_sum_sq_le_of_mem_Icc`: square-root
  lifting on a finite set with values in `[m, M]`, for an arbitrary scale `r > 0` and for `r = #s`.
* `TauCeti.sqrt_sum_sq_eq_of_mem_Icc_iff`: exact equality characterization on nonempty `s`.
* `TauCeti.sqrt_sum_sq_le_of_antitone` and `TauCeti.sqrt_sum_sq_eq_of_antitone_iff`: square-root
  lifting and its equality cases for antitone nonnegative sequences on `Fin (n + 1)`.
* `TauCeti.quarter_le_of_forall_sqrt_sum_sq_le`: sharpness of the constant `1 / 4`.
* `TauCeti.sum_sqrt_sum_Ico_sq_le_of_antitone`,
  `TauCeti.sum_sqrt_sum_Ico_succ_sq_le_of_antitone`,
  `TauCeti.sum_sqrt_sum_Ico_succ_sq_le_add_sqrt_head`: telescoped block-shelling inequalities.
* `TauCeti.sqrt_sum_Ico_tail_sq_le_of_antitone` and
  `TauCeti.sqrt_sum_Ico_tail_sq_le_add_sqrt_head`: arbitrary-length tail `ℓ²`-from-`ℓ¹` shelling
  bounds (attaining equality at `s = 4, N = 5` on constant sequences).
* `EuclideanSpace.norm_le_sum_abs_div_sqrt_add_of_antitone`,
  `EuclideanSpace.sqrt_sum_tail_sq_le_of_antitone`, and
  `EuclideanSpace.sqrt_sum_tail_sq_le_add_sqrt_head`: specializations to `EuclideanSpace`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 6.14 (p. 144) and the proof of Theorem 6.13 (pp. 145–147).
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-! ### Private algebraic and summation helpers -/

private theorem sum_mul_sub_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (m M : ℝ) :
    ∑ i ∈ s, (M - a i) * (a i - m) =
      (M + m) * ∑ i ∈ s, a i - ∑ i ∈ s, a i ^ 2 - (#s : ℝ) * (M * m) := by
  calc
    ∑ i ∈ s, (M - a i) * (a i - m)
        = ∑ i ∈ s, ((M + m) * a i - a i ^ 2 - M * m) :=
      sum_congr rfl fun i _ ↦ by ring
    _ = (M + m) * ∑ i ∈ s, a i - ∑ i ∈ s, a i ^ 2 - (#s : ℝ) * (M * m) := by
      simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

private theorem sq_div_sqrt_add_sub_linear {r T m M : ℝ} (hr : 0 < r) :
    (T / √r + √r / 4 * (M - m)) ^ 2 - ((M + m) * T - r * (M * m)) =
      (T / √r - √r / 4 * (M + 3 * m)) ^ 2 + r / 2 * m * (M - m) := by
  have hq : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hq2 : √r ^ 2 = r := Real.sq_sqrt hr.le
  field_simp
  rw [hq2]
  ring

private theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hs0
    have hadd : √(f a + ∑ i ∈ s, f i) ≤ √(f a) + √(∑ i ∈ s, f i) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hsum0, Real.sqrt_nonneg (f a),
        Real.sqrt_nonneg (∑ i ∈ s, f i)]
    exact hadd.trans (add_le_add le_rfl (ih hs0))

private theorem sum_div_sqrt_card_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) / √(#s : ℝ) ≤ √(∑ i ∈ s, a i ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rcases le_or_gt (∑ i ∈ s, a i) 0 with hT | hT
  · exact (div_nonpos_of_nonpos_of_nonneg hT (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  have hcard : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.2 hs.card_pos
  rw [Real.le_sqrt (div_nonneg hT.le (Real.sqrt_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _),
    div_pow, Real.sq_sqrt hcard.le, div_le_iff₀ hcard, mul_comm]
  exact sq_sum_le_card_mul_sum_sq

private theorem sum_Ico_blocks (f : ℕ → ℝ) (l s K : ℕ) :
    ∑ k ∈ range K, ∑ i ∈ Ico (l + k * s) (l + (k + 1) * s), f i =
      ∑ i ∈ Ico l (l + K * s), f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    refine sum_Ico_consecutive f ?_ ?_ <;> nlinarith

/-! ### Exact identity and general finite-set square-root lifting -/

/-- Exact sum-of-squares identity behind square-root lifting. For every finite set `s`,
real-valued family `a`, and bounds `m, M`, the excess of the squared lifting bound over
`∑ i ∈ s, a i ^ 2` splits into three terms that are individually nonnegative whenever
`0 ≤ m ≤ a i ≤ M` on `s`. -/
theorem sq_sum_div_sqrt_add_sub_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (m M : ℝ) :
    ((∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m)) ^ 2 - ∑ i ∈ s, a i ^ 2 =
      ∑ i ∈ s, (M - a i) * (a i - m) +
        ((∑ i ∈ s, a i) / √(#s : ℝ) - √(#s : ℝ) / 4 * (M + 3 * m)) ^ 2 +
        (#s : ℝ) / 2 * m * (M - m) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.2 hs.card_pos
  have hlin := sq_div_sqrt_add_sub_linear (T := ∑ i ∈ s, a i) (m := m) (M := M) hcard
  have hmul := sum_mul_sub_eq s a m M
  linarith

/-- **Square-root lifting at an arbitrary positive scale `r`** (Foucart and Rauhut, Lemma 6.14).
If `a` takes nonnegative values in `[m, M]` on a finite set `s`, `m ≤ M`, and `m ≤ 0` whenever
`#s < r`, then `√(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √r + √r / 4 * (M - m)`. -/
theorem sqrt_sum_sq_le_div_sqrt_add {ι : Type*} (s : Finset ι) (a : ι → ℝ) {r m M : ℝ}
    (hr : 0 < r) (h0 : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, m ≤ a i) (hM : ∀ i ∈ s, a i ≤ M)
    (hfull : (#s : ℝ) < r → m ≤ 0) (hmM : m ≤ M) :
    √(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √r + √r / 4 * (M - m) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [sum_empty, Real.sqrt_zero, zero_div, zero_add]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hmM)
  set m' := max m 0
  have hm'0 : 0 ≤ m' := le_max_right m 0
  have hM' : m' ≤ M := max_le hmM ((h0 i₀ hi₀).trans (hM i₀ hi₀))
  have hT : 0 ≤ ∑ i ∈ s, a i := sum_nonneg h0
  have hbd : ∑ i ∈ s, a i ^ 2 ≤ (M + m') * ∑ i ∈ s, a i - (#s : ℝ) * (M * m') := by
    have hpos : 0 ≤ ∑ i ∈ s, (M - a i) * (a i - m') :=
      sum_nonneg fun i hi ↦
        mul_nonneg (sub_nonneg.2 (hM i hi)) (sub_nonneg.2 (max_le (hm i hi) (h0 i hi)))
    linarith [sum_mul_sub_eq s a m' M]
  have hcard : r * (M * m') ≤ (#s : ℝ) * (M * m') := by
    rcases lt_or_ge (#s : ℝ) r with hlt | hge
    · rw [show m' = 0 from max_eq_right (hfull hlt)]
      simp
    · exact mul_le_mul_of_nonneg_right hge (mul_nonneg (hm'0.trans hM') hm'0)
  have hsq : ∑ i ∈ s, a i ^ 2 ≤ ((∑ i ∈ s, a i) / √r + √r / 4 * (M - m')) ^ 2 := by
    have hrem := sq_div_sqrt_add_sub_linear (T := ∑ i ∈ s, a i) (m := m') (M := M) hr
    have hcross : 0 ≤ r / 2 * m' * (M - m') := by
      exact mul_nonneg (mul_nonneg (by positivity) hm'0) (sub_nonneg.2 hM')
    nlinarith [sq_nonneg ((∑ i ∈ s, a i) / √r - √r / 4 * (M + 3 * m'))]
  have hlift : √(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √r + √r / 4 * (M - m') :=
    Real.sqrt_le_iff.2 ⟨by nlinarith [div_nonneg hT (Real.sqrt_nonneg r), Real.sqrt_nonneg r], hsq⟩
  refine hlift.trans ?_
  gcongr
  exact le_max_left m 0

/-- **Square-root lifting on a finite set** (Foucart and Rauhut, Lemma 6.14). If `a` takes
nonnegative values in `[m, M]` on `s`, then
`√(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √#s + √#s / 4 * (M - m)`. -/
theorem sqrt_sum_sq_le_of_mem_Icc {ι : Type*} (s : Finset ι) (a : ι → ℝ) {m M : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, m ≤ a i) (hM : ∀ i ∈ s, a i ≤ M) :
    √(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  exact sqrt_sum_sq_le_div_sqrt_add s a (Nat.cast_pos.2 (card_pos.2 ⟨i₀, hi₀⟩)) h0 hm hM
    (fun h ↦ absurd h (lt_irrefl _)) ((hm i₀ hi₀).trans (hM i₀ hi₀))

private theorem nonneg_of_sqrt_sum_sq_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → ℝ) {m M : ℝ} (h0 : ∀ i ∈ s, 0 ≤ a i) (hM : ∀ i ∈ s, a i ≤ M)
    (heq : √(∑ i ∈ s, a i ^ 2) = (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m)) :
    0 ≤ m := by
  by_contra hlt
  push Not at hlt
  have hq : 0 < √(#s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs.card_pos)
  have hzero := sqrt_sum_sq_le_of_mem_Icc s a h0 h0 hM
  have hlt' := mul_lt_mul_of_pos_left (sub_lt_sub_left hlt M)
    (div_pos hq (by norm_num : (0 : ℝ) < 4))
  linarith

private theorem sqrt_sum_sq_eq_of_mem_Icc_mp {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → ℝ) {m M : ℝ} (h0 : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, m ≤ a i)
    (hM : ∀ i ∈ s, a i ≤ M)
    (heq : √(∑ i ∈ s, a i ^ 2) = (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m)) :
    m = M ∨ (m = 0 ∧ (∀ i ∈ s, a i = 0 ∨ a i = M) ∧ 4 * ∑ i ∈ s, a i = #s * M) := by
  have hcard : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.2 hs.card_pos
  have hq : 0 < √(#s : ℝ) := Real.sqrt_pos.2 hcard
  have hm0 : 0 ≤ m := nonneg_of_sqrt_sum_sq_eq hs a h0 hM heq
  obtain ⟨i₀, hi₀⟩ := hs
  have hmM : m ≤ M := (hm i₀ hi₀).trans (hM i₀ hi₀)
  have hsq : ((∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m)) ^ 2 -
      ∑ i ∈ s, a i ^ 2 = 0 := by
    rw [← heq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), sub_self]
  rw [sq_sum_div_sqrt_add_sub_sum_sq] at hsq
  have h1 : 0 ≤ ∑ i ∈ s, (M - a i) * (a i - m) :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.2 (hM i hi)) (sub_nonneg.2 (hm i hi))
  have h2 : 0 ≤ ((∑ i ∈ s, a i) / √(#s : ℝ) - √(#s : ℝ) / 4 * (M + 3 * m)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (#s : ℝ) / 2 * m * (M - m) :=
    mul_nonneg (mul_nonneg (by positivity) hm0) (sub_nonneg.2 hmM)
  have hm_or : m = 0 ∨ M - m = 0 := by
    rcases mul_eq_zero.1 (by linarith : (#s : ℝ) / 2 * m * (M - m) = 0) with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_left (by positivity))
    · exact Or.inr h
  rcases hm_or with rfl | hMm
  · right
    have hz1 : ∑ i ∈ s, (M - a i) * (a i - 0) = 0 := by linarith
    have hz2 : (∑ i ∈ s, a i) / √(#s : ℝ) - √(#s : ℝ) / 4 * (M + 3 * 0) = 0 :=
      sq_eq_zero_iff.1 (by linarith)
    refine ⟨rfl, fun i hi ↦ ?_, ?_⟩
    · have hmem := (sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (sub_nonneg.2 (hM j hj)) (sub_nonneg.2 (h0 j hj))).1 hz1 i hi
      rcases mul_eq_zero.1 hmem with h | h
      · exact Or.inr (sub_eq_zero.1 h).symm
      · exact Or.inl (sub_zero (a i) ▸ h)
    · have hq2 : √(#s : ℝ) ^ 2 = (#s : ℝ) := Real.sq_sqrt hcard.le
      have hne : √(#s : ℝ) ≠ 0 := hq.ne'
      field_simp at hz2
      nlinarith [hq2]
  · exact Or.inl (sub_eq_zero.1 hMm).symm

/-- Exact equality characterization for square-root lifting on a nonempty finite set `s`.
Equality holds if and only if `m = M` (forcing `a` to be constant on `s`), or `m = 0` with every
entry in `{0, M}` and exactly a quarter of the mass at `M`, i.e., `4 * ∑ i ∈ s, a i = #s * M`. -/
theorem sqrt_sum_sq_eq_of_mem_Icc_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℝ)
    {m M : ℝ} (h0 : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, m ≤ a i) (hM : ∀ i ∈ s, a i ≤ M) :
    √(∑ i ∈ s, a i ^ 2) = (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m) ↔
      m = M ∨ (m = 0 ∧ (∀ i ∈ s, a i = 0 ∨ a i = M) ∧ 4 * ∑ i ∈ s, a i = #s * M) := by
  refine ⟨sqrt_sum_sq_eq_of_mem_Icc_mp hs a h0 hm hM, fun h ↦ ?_⟩
  have hcard : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.2 hs.card_pos
  have hq : 0 < √(#s : ℝ) := Real.sqrt_pos.2 hcard
  have hq2 : √(#s : ℝ) ^ 2 = (#s : ℝ) := Real.sq_sqrt hcard.le
  obtain ⟨i₀, hi₀⟩ := hs
  have hT : 0 ≤ ∑ i ∈ s, a i := sum_nonneg h0
  have hM0 : 0 ≤ M := (h0 i₀ hi₀).trans (hM i₀ hi₀)
  rcases h with rfl | ⟨rfl, hbin, hsum⟩
  · have hconst : ∀ i ∈ s, a i = m := fun i hi ↦ le_antisymm (hM i hi) (hm i hi)
    rw [sum_congr rfl fun i hi ↦ congrArg (· ^ 2) (hconst i hi),
      sum_congr rfl fun i hi ↦ hconst i hi, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      sub_self, mul_zero, add_zero, Real.sqrt_mul hcard.le, Real.sqrt_sq hM0]
    have hne : √(#s : ℝ) ≠ 0 := hq.ne'
    field_simp
    nlinarith [hq2]
  · have hrhs : 0 ≤ (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - 0) := by positivity
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) hrhs).1 ?_
    rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hdiff := sq_sum_div_sqrt_add_sub_sum_sq s a 0 M
    have hz1 : ∑ i ∈ s, (M - a i) * (a i - 0) = 0 :=
      sum_eq_zero fun i hi ↦ by rcases hbin i hi with h | h <;> simp [h]
    have hz2 : (∑ i ∈ s, a i) / √(#s : ℝ) - √(#s : ℝ) / 4 * (M + 3 * 0) = 0 := by
      have hne : √(#s : ℝ) ≠ 0 := hq.ne'
      field_simp
      nlinarith [hq2, hsum]
    rw [hz1, hz2] at hdiff
    linarith [hdiff]

/-! ### Antitone nonnegative sequences -/

/-- **Square-root lifting for antitone nonnegative sequences** (Foucart and Rauhut, Lemma 6.14).
For a nonincreasing nonnegative sequence `a₀ ≥ ⋯ ≥ aₙ ≥ 0`,
`√(∑ i, a i ^ 2) ≤ (∑ i, a i) / √(n + 1) + √(n + 1) / 4 * (a 0 - a (Fin.last n))`. -/
theorem sqrt_sum_sq_le_of_antitone {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : Antitone a)
    (h0 : 0 ≤ a (Fin.last n)) :
    √(∑ i, a i ^ 2) ≤
      (∑ i, a i) / √((n : ℝ) + 1) + √((n : ℝ) + 1) / 4 * (a 0 - a (Fin.last n)) := by
  have h := sqrt_sum_sq_le_of_mem_Icc (univ : Finset (Fin (n + 1))) a
    (fun i _ ↦ h0.trans (ha (Fin.le_last i)))
    (fun i _ ↦ ha (Fin.le_last i))
    (fun i _ ↦ ha (Fin.zero_le i))
  simpa using h

/-- Exact equality characterization in `TauCeti.sqrt_sum_sq_le_of_antitone`. Equality holds if
and only if `a` is constant, or `a (Fin.last n) = 0` with every entry in `{0, a 0}` and
`4 * ∑ i, a i = (n + 1) * a 0`. -/
theorem sqrt_sum_sq_eq_of_antitone_iff {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : Antitone a)
    (h0 : 0 ≤ a (Fin.last n)) :
    √(∑ i, a i ^ 2) =
      (∑ i, a i) / √((n : ℝ) + 1) + √((n : ℝ) + 1) / 4 * (a 0 - a (Fin.last n)) ↔
      a (Fin.last n) = a 0 ∨
        (a (Fin.last n) = 0 ∧ (∀ i, a i = 0 ∨ a i = a 0) ∧
          4 * ∑ i, a i = ((n : ℝ) + 1) * a 0) := by
  have h := sqrt_sum_sq_eq_of_mem_Icc_iff (univ_nonempty : (univ : Finset (Fin (n + 1))).Nonempty)
    a (fun i _ ↦ h0.trans (ha (Fin.le_last i))) (fun i _ ↦ ha (Fin.le_last i))
    (fun i _ ↦ ha (Fin.zero_le i))
  simpa using h

/-- The constant `1 / 4` in `TauCeti.sqrt_sum_sq_le_of_antitone` is globally optimal: any real
`c` valid for all nonincreasing nonnegative sequences satisfies `1 / 4 ≤ c`. -/
theorem quarter_le_of_forall_sqrt_sum_sq_le {c : ℝ}
    (h : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), Antitone a → 0 ≤ a (Fin.last n) →
      √(∑ i, a i ^ 2) ≤
        (∑ i, a i) / √((n : ℝ) + 1) + c * √((n : ℝ) + 1) * (a 0 - a (Fin.last n))) :
    (1 / 4 : ℝ) ≤ c := by
  let a : Fin 4 → ℝ := ![1, 0, 0, 0]
  have ha : Antitone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have h0 : 0 ≤ a (Fin.last 3) := by simp [a]
  have hspec := h 3 a ha h0
  have h4 : √((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum1 : ∑ i : Fin 4, a i = 1 := by
    simp [Fin.sum_univ_four, a]
  have hsum2 : ∑ i : Fin 4, a i ^ 2 = 1 := by
    simp [Fin.sum_univ_four, a]
  have hspec' : √(∑ i : Fin 4, a i ^ 2) ≤
      (∑ i : Fin 4, a i) / √((3 : ℝ) + 1) + c * √((3 : ℝ) + 1) * (a 0 - a (Fin.last 3)) := hspec
  rw [hsum1, hsum2, h4] at hspec'
  have ha0 : a 0 = 1 := rfl
  have ha3 : a (Fin.last 3) = 0 := rfl
  rw [ha0, ha3, Real.sqrt_one] at hspec'
  linarith

/-- Square-root lifting for the first `n + 1` terms of a nonincreasing sequence `a : ℕ → ℝ`
with `0 ≤ a n`. -/
theorem sqrt_sum_range_sq_le_of_antitone {a : ℕ → ℝ} (ha : Antitone a) (n : ℕ) (h0 : 0 ≤ a n) :
    √(∑ i ∈ range (n + 1), a i ^ 2) ≤
      (∑ i ∈ range (n + 1), a i) / √((n : ℝ) + 1) + √((n : ℝ) + 1) / 4 * (a 0 - a n) := by
  have h := sqrt_sum_sq_le_of_mem_Icc (range (n + 1)) a
    (fun i hi ↦ h0.trans (ha (Nat.le_of_lt_succ (mem_range.1 hi))))
    (fun i hi ↦ ha (Nat.le_of_lt_succ (mem_range.1 hi)))
    (fun i _ ↦ ha (Nat.zero_le i))
  simpa using h

/-- Single-block square-root lifting on `Ico l (l + s)` using the endpoint drop `a l - a (l + s)`,
ready to telescope across consecutive blocks of length `s`. -/
theorem sqrt_sum_Ico_sq_le_of_antitone {a : ℕ → ℝ} (ha : Antitone a) (l s : ℕ)
    (h0 : ∀ i ∈ Ico l (l + s), 0 ≤ a i) :
    √(∑ i ∈ Ico l (l + s), a i ^ 2) ≤
      (∑ i ∈ Ico l (l + s), a i) / √(s : ℝ) + √(s : ℝ) / 4 * (a l - a (l + s)) := by
  have h := sqrt_sum_sq_le_of_mem_Icc (Ico l (l + s)) a h0
    (fun i hi ↦ ha (mem_Ico.1 hi).right.le)
    (fun i hi ↦ ha (mem_Ico.1 hi).left)
  simpa [Nat.card_Ico] using h

/-! ### Block shelling and tail `ℓ²`-from-`ℓ¹` bounds -/

/-- **Telescoped block shelling.** Summing single-block square-root lifting over `K` consecutive
blocks of size `s` starting at `l` telescopes the endpoint differences into `a l - a (l + K * s)`.
-/
theorem sum_sqrt_sum_Ico_sq_le_of_antitone {a : ℕ → ℝ} (ha : Antitone a) (l s K : ℕ)
    (h0 : ∀ i ∈ Ico l (l + K * s), 0 ≤ a i) :
    ∑ k ∈ range K, √(∑ i ∈ Ico (l + k * s) (l + (k + 1) * s), a i ^ 2) ≤
      (∑ i ∈ Ico l (l + K * s), a i) / √(s : ℝ) + √(s : ℝ) / 4 * (a l - a (l + K * s)) := by
  calc
    ∑ k ∈ range K, √(∑ i ∈ Ico (l + k * s) (l + (k + 1) * s), a i ^ 2)
        ≤ ∑ k ∈ range K,
            ((∑ i ∈ Ico (l + k * s) (l + (k + 1) * s), a i) / √(s : ℝ) +
              √(s : ℝ) / 4 * (a (l + k * s) - a (l + (k + 1) * s))) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hklt : k < K := mem_range.1 hk
      have hshift : l + k * s + s = l + (k + 1) * s := by ring
      rw [← hshift]
      refine sqrt_sum_Ico_sq_le_of_antitone ha (l + k * s) s fun i hi ↦ h0 i ?_
      rw [mem_Ico] at hi ⊢
      exact ⟨by omega, by nlinarith⟩
    _ = (∑ k ∈ range K, ∑ i ∈ Ico (l + k * s) (l + (k + 1) * s), a i) / √(s : ℝ) +
          √(s : ℝ) / 4 * ∑ k ∈ range K, (a (l + k * s) - a (l + (k + 1) * s)) := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
    _ = (∑ i ∈ Ico l (l + K * s), a i) / √(s : ℝ) + √(s : ℝ) / 4 * (a l - a (l + K * s)) := by
      rw [sum_Ico_blocks, sum_range_sub' (fun k ↦ a (l + k * s)) K]
      simp

/-- **Block shelling after the leading `s` entries (`ℓ¹`-head form).** For a nonincreasing
sequence `a : ℕ → ℝ` that is nonnegative on the first `(K + 1) * s` indices, the sum of the `ℓ²`
norms of the `K` tail blocks of length `s` is at most
`(∑ i ∈ Ico s ((K + 1) * s), a i) / √s + (∑ i ∈ range s, a i) / (4 * √s)`. -/
theorem sum_sqrt_sum_Ico_succ_sq_le_of_antitone {a : ℕ → ℝ} (ha : Antitone a) (s K : ℕ)
    (h0 : ∀ i < (K + 1) * s, 0 ≤ a i) :
    ∑ k ∈ range K, √(∑ i ∈ Ico ((k + 1) * s) ((k + 2) * s), a i ^ 2) ≤
      (∑ i ∈ Ico s ((K + 1) * s), a i) / √(s : ℝ) + (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  let b : ℕ → ℝ := fun i ↦ max (a i) 0
  have hb : Antitone b := fun i j hij ↦ max_le_max_right 0 (ha hij)
  have hbeq : ∀ i < (K + 1) * s, b i = a i := fun i hi ↦ max_eq_left (h0 i hi)
  have htele := sum_sqrt_sum_Ico_sq_le_of_antitone hb s s K fun i _ ↦ le_max_right (a i) 0
  have hhead : √(s : ℝ) * b s ≤ (∑ i ∈ range s, a i) / √(s : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
    have hq : 0 < √(s : ℝ) := Real.sqrt_pos.2 hspos
    rw [le_div_iff₀ hq, mul_comm, ← mul_assoc, Real.mul_self_sqrt hspos.le]
    calc
      (s : ℝ) * b s = ∑ _i ∈ range s, b s := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range s, a i := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [← hbeq i (by have := mem_range.1 hi; nlinarith)]
        exact hb (mem_range.1 hi).le
  have hlhs : ∑ k ∈ range K, √(∑ i ∈ Ico ((k + 1) * s) ((k + 2) * s), a i ^ 2) =
      ∑ k ∈ range K, √(∑ i ∈ Ico (s + k * s) (s + (k + 1) * s), b i ^ 2) := by
    refine sum_congr rfl fun k hk ↦ congrArg Real.sqrt ?_
    have hklt : k < K := mem_range.1 hk
    have hlo : (k + 1) * s = s + k * s := by ring
    have hhi : (k + 2) * s = s + (k + 1) * s := by ring
    rw [hhi, hlo]
    exact sum_congr rfl fun i hi ↦ by
      rw [hbeq i (by have := (mem_Ico.1 hi).right; nlinarith)]
  have htail : ∑ i ∈ Ico (s : ℕ) (s + K * s), b i = ∑ i ∈ Ico s ((K + 1) * s), a i := by
    rw [show s + K * s = (K + 1) * s by ring]
    exact sum_congr rfl fun i hi ↦ hbeq i (mem_Ico.1 hi).right
  rw [hlhs]
  refine htele.trans ?_
  rw [htail]
  have hdrop : b s - b (s + K * s) ≤ b s := sub_le_self _ (le_max_right _ _)
  have h4 : √(s : ℝ) / 4 * (b s - b (s + K * s)) ≤ (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) := by
    calc
      √(s : ℝ) / 4 * (b s - b (s + K * s)) ≤ √(s : ℝ) / 4 * b s := by gcongr
      _ = (√(s : ℝ) * b s) / 4 := by ring
      _ ≤ ((∑ i ∈ range s, a i) / √(s : ℝ)) / 4 := by gcongr
      _ = (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) := by ring
  linarith

/-- **Block shelling after the leading `s` entries (`ℓ²`-head form; Foucart and Rauhut, proof of
Theorem 6.13).** Under the hypotheses of `TauCeti.sum_sqrt_sum_Ico_succ_sq_le_of_antitone`,
the sum of the tail block `ℓ²` norms is at most
`(∑ i ∈ Ico s ((K + 1) * s), a i) / √s + √(∑ i ∈ range s, a i ^ 2) / 4`. -/
theorem sum_sqrt_sum_Ico_succ_sq_le_add_sqrt_head {a : ℕ → ℝ} (ha : Antitone a) (s K : ℕ)
    (h0 : ∀ i < (K + 1) * s, 0 ≤ a i) :
    ∑ k ∈ range K, √(∑ i ∈ Ico ((k + 1) * s) ((k + 2) * s), a i ^ 2) ≤
      (∑ i ∈ Ico s ((K + 1) * s), a i) / √(s : ℝ) + √(∑ i ∈ range s, a i ^ 2) / 4 := by
  refine (sum_sqrt_sum_Ico_succ_sq_le_of_antitone ha s K h0).trans ?_
  have hcs := sum_div_sqrt_card_le_sqrt_sum_sq (range s) a
  rw [card_range] at hcs
  have h4 : (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) ≤ √(∑ i ∈ range s, a i ^ 2) / 4 := by
    rw [show (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) = ((∑ i ∈ range s, a i) / √(s : ℝ)) / 4 by ring]
    exact div_le_div_of_nonneg_right hcs (by norm_num)
  linarith

private theorem antitone_truncZero {a : ℕ → ℝ} (ha : Antitone a) (N : ℕ)
    (h0 : ∀ i < N, 0 ≤ a i) : Antitone (fun i ↦ if i < N then a i else 0) := by
  intro i j hij
  by_cases hj : j < N <;> by_cases hi : i < N
  · simp only [hj, hi, ↓reduceIte]
    exact ha hij
  · omega
  · simp only [hj, hi, ↓reduceIte]
    exact h0 i hi
  · simp only [hj, hi, ↓reduceIte, le_rfl]

private theorem sum_Ico_truncZero_eq (a : ℕ → ℝ) (g : ℝ → ℝ) (hg0 : g 0 = 0) {s N M : ℕ}
    (hsN : s ≤ N) (hNM : N ≤ M) :
    ∑ i ∈ Ico s M, g (if i < N then a i else 0) = ∑ i ∈ Ico s N, g (a i) := by
  rw [← sum_Ico_consecutive (fun i ↦ g (if i < N then a i else 0)) hsN hNM]
  have hz : ∑ i ∈ Ico N M, g (if i < N then a i else 0) = 0 :=
    sum_eq_zero fun i hi ↦ by simp [not_lt.2 (mem_Ico.1 hi).left, hg0]
  rw [hz, add_zero]
  exact sum_congr rfl fun i hi ↦ by simp [(mem_Ico.1 hi).right]

/-- **Arbitrary-length tail `ℓ²`-from-`ℓ¹` shelling bound (`ℓ¹`-head form).** For `0 < s`, any
tail horizon `N`, and a nonincreasing sequence `a : ℕ → ℝ` that is nonnegative below `max s N`,
`√(∑ i ∈ Ico s N, a i ^ 2) ≤ (∑ i ∈ Ico s N, a i) / √s + (∑ i ∈ range s, a i) / (4 * √s)`.
This sharpens Stechkin's `ℓ²` tail bound by a factor of `4` on the head and attains equality at
`s = 4, N = 5` on constant sequences. -/
theorem sqrt_sum_Ico_tail_sq_le_of_antitone {a : ℕ → ℝ} (ha : Antitone a) {s : ℕ} (hs : 0 < s)
    (N : ℕ) (h0 : ∀ i < max s N, 0 ≤ a i) :
    √(∑ i ∈ Ico s N, a i ^ 2) ≤
      (∑ i ∈ Ico s N, a i) / √(s : ℝ) + (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) := by
  rcases le_or_gt N s with hNs | hsN
  · rw [Ico_eq_empty_of_le hNs, sum_empty, sum_empty, Real.sqrt_zero, zero_div, zero_add]
    refine div_nonneg (sum_nonneg fun i hi ↦ ?_) (by positivity)
    exact h0 i (lt_of_lt_of_le (mem_range.1 hi) (le_max_left _ _))
  let b : ℕ → ℝ := fun i ↦ if i < N then a i else 0
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by
    dsimp only [b]
    split_ifs with hi
    · exact h0 i (lt_of_lt_of_le hi (le_max_right _ _))
    · exact le_rfl
  have hb : Antitone b :=
    antitone_truncZero ha N fun i hi ↦ h0 i (lt_of_lt_of_le hi (le_max_right _ _))
  have hNle : N ≤ (N + 1) * s := by nlinarith
  have hshell := sum_sqrt_sum_Ico_succ_sq_le_of_antitone hb s N fun i _ ↦ hb0 i
  have hsq_eq : ∑ i ∈ Ico s ((N + 1) * s), b i ^ 2 = ∑ i ∈ Ico s N, a i ^ 2 :=
    sum_Ico_truncZero_eq a (· ^ 2) (zero_pow two_ne_zero) hsN.le hNle
  have hsum_eq : ∑ i ∈ Ico s ((N + 1) * s), b i = ∑ i ∈ Ico s N, a i :=
    sum_Ico_truncZero_eq a (fun t ↦ t) rfl hsN.le hNle
  have hhead_eq : ∑ i ∈ range s, b i = ∑ i ∈ range s, a i :=
    sum_congr rfl fun i hi ↦ by simp [b, (mem_range.1 hi).trans hsN]
  have hblocks : ∑ i ∈ Ico s ((N + 1) * s), b i ^ 2 =
      ∑ k ∈ range N, ∑ i ∈ Ico ((k + 1) * s) ((k + 2) * s), b i ^ 2 := by
    rw [show (N + 1) * s = s + N * s by ring, ← sum_Ico_blocks (fun i ↦ b i ^ 2) s s N]
    exact sum_congr rfl fun k _ ↦ by
      have hlo : (k + 1) * s = s + k * s := by ring
      have hhi : (k + 2) * s = s + (k + 1) * s := by ring
      rw [hhi, hlo]
  rw [← hsq_eq, hblocks]
  refine (sqrt_sum_le_sum_sqrt (range N) _ fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).trans ?_
  simpa only [hsum_eq, hhead_eq] using hshell

/-- **Arbitrary-length tail `ℓ²`-from-`ℓ¹` shelling bound (`ℓ²`-head form).** Under the hypotheses
of `TauCeti.sqrt_sum_Ico_tail_sq_le_of_antitone`,
`√(∑ i ∈ Ico s N, a i ^ 2) ≤ (∑ i ∈ Ico s N, a i) / √s + √(∑ i ∈ range s, a i ^ 2) / 4`. -/
theorem sqrt_sum_Ico_tail_sq_le_add_sqrt_head {a : ℕ → ℝ} (ha : Antitone a) {s : ℕ} (hs : 0 < s)
    (N : ℕ) (h0 : ∀ i < max s N, 0 ≤ a i) :
    √(∑ i ∈ Ico s N, a i ^ 2) ≤
      (∑ i ∈ Ico s N, a i) / √(s : ℝ) + √(∑ i ∈ range s, a i ^ 2) / 4 := by
  refine (sqrt_sum_Ico_tail_sq_le_of_antitone ha hs N h0).trans ?_
  have hcs := sum_div_sqrt_card_le_sqrt_sum_sq (range s) a
  rw [card_range] at hcs
  have h4 : (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) ≤ √(∑ i ∈ range s, a i ^ 2) / 4 := by
    rw [show (∑ i ∈ range s, a i) / (4 * √(s : ℝ)) = ((∑ i ∈ range s, a i) / √(s : ℝ)) / 4 by ring]
    exact div_le_div_of_nonneg_right hcs (by norm_num)
  linarith

end TauCeti

/-! ### Specializations to `EuclideanSpace` -/

namespace EuclideanSpace

/-- **Square-root lifting for Euclidean vectors** with nonincreasing coordinate magnitudes:
`‖x‖ ≤ (∑ i, |x i|) / √(n + 1) + √(n + 1) / 4 * (|x 0| - |x (Fin.last n)|)`. -/
theorem norm_le_sum_abs_div_sqrt_add_of_antitone {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hx : Antitone fun i ↦ |x i|) :
    ‖x‖ ≤ (∑ i, |x i|) / √((n : ℝ) + 1) +
      √((n : ℝ) + 1) / 4 * (|x 0| - |x (Fin.last n)|) := by
  have h := TauCeti.sqrt_sum_sq_le_of_antitone (fun i ↦ |x i|) hx (abs_nonneg _)
  rw [EuclideanSpace.norm_eq]
  simpa only [Real.norm_eq_abs] using h

private def extendAbs {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : ℕ) : ℝ :=
  if h : i < N then |x ⟨i, h⟩| else 0

private theorem antitone_extendAbs {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : Antitone fun i ↦ |x i|) : Antitone (extendAbs x) := by
  intro i j hij
  dsimp only [extendAbs]
  by_cases hj : j < N <;> by_cases hi : i < N
  · simp only [hj, hi, ↓reduceDIte]
    exact hx (Fin.mk_le_mk.2 hij)
  · omega
  · simp only [hj, hi, ↓reduceDIte]
    exact abs_nonneg _
  · simp only [hj, hi, ↓reduceDIte, le_rfl]

private theorem extendAbs_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : ℕ) :
    0 ≤ extendAbs x i := by
  dsimp only [extendAbs]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private theorem sum_Ico_extendAbs_tail {s m : ℕ} (x : EuclideanSpace ℝ (Fin (s + m)))
    (f : ℝ → ℝ) :
    ∑ i ∈ Ico s (s + m), f (extendAbs x i) = ∑ j : Fin m, f |x (Fin.natAdd s j)| := by
  refine sum_bij (fun i hi ↦ ⟨i - s, by have := mem_Ico.1 hi; omega⟩)
    (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro i hi j hj hij
    have hi' := mem_Ico.1 hi
    have hj' := mem_Ico.1 hj
    have hval : i - s = j - s := congrArg Fin.val hij
    omega
  · intro j _
    refine ⟨s + j.val, mem_Ico.2 ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
  · intro i hi
    have hlt : i < s + m := (mem_Ico.1 hi).right
    have hge : s ≤ i := (mem_Ico.1 hi).left
    simp only [extendAbs, hlt, ↓reduceDIte]
    have hidx : (⟨i, hlt⟩ : Fin (s + m)) = Fin.natAdd s ⟨i - s, by omega⟩ :=
      Fin.ext (by dsimp [Fin.natAdd]; omega)
    rw [hidx]

private theorem sum_range_extendAbs_head {s m : ℕ} (x : EuclideanSpace ℝ (Fin (s + m)))
    (f : ℝ → ℝ) :
    ∑ i ∈ range s, f (extendAbs x i) = ∑ i : Fin s, f |x (Fin.castAdd m i)| := by
  refine sum_bij (fun i hi ↦ ⟨i, mem_range.1 hi⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro i _ j _ hij
    exact congrArg Fin.val hij
  · intro j _
    refine ⟨j.val, mem_range.2 j.isLt, Fin.ext rfl⟩
  · intro i hi
    have hlt : i < s + m := (mem_range.1 hi).trans_le (Nat.le_add_right s m)
    simp only [extendAbs, hlt, ↓reduceDIte]
    rfl

/-- **Tail `ℓ²`-from-`ℓ¹` shelling bound for `EuclideanSpace` (`ℓ¹`-head form).** If `x` in
`EuclideanSpace ℝ (Fin (s + m))` has nonincreasing coordinate magnitudes and `0 < s`, then the
Euclidean norm of its tail coordinates `s, …, s + m - 1` is at most
`(∑ j, |x (Fin.natAdd s j)|) / √s + (∑ i, |x (Fin.castAdd m i)|) / (4 * √s)`. -/
theorem sqrt_sum_tail_sq_le_of_antitone {s m : ℕ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin (s + m))) (hx : Antitone fun i ↦ |x i|) :
    √(∑ j : Fin m, x (Fin.natAdd s j) ^ 2) ≤
      (∑ j : Fin m, |x (Fin.natAdd s j)|) / √(s : ℝ) +
        (∑ i : Fin s, |x (Fin.castAdd m i)|) / (4 * √(s : ℝ)) := by
  have h := TauCeti.sqrt_sum_Ico_tail_sq_le_of_antitone (antitone_extendAbs hx) hs (s + m)
    fun i _ ↦ extendAbs_nonneg x i
  rw [sum_Ico_extendAbs_tail x (· ^ 2), sum_Ico_extendAbs_tail x (fun t ↦ t),
    sum_range_extendAbs_head x (fun t ↦ t)] at h
  simpa only [sq_abs] using h

/-- **Tail `ℓ²`-from-`ℓ¹` shelling bound for `EuclideanSpace` (`ℓ²`-head form).** Under the
hypotheses of `EuclideanSpace.sqrt_sum_tail_sq_le_of_antitone`, the tail Euclidean norm is at
most `(∑ j, |x (Fin.natAdd s j)|) / √s + √(∑ i, x (Fin.castAdd m i) ^ 2) / 4`. -/
theorem sqrt_sum_tail_sq_le_add_sqrt_head {s m : ℕ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin (s + m))) (hx : Antitone fun i ↦ |x i|) :
    √(∑ j : Fin m, x (Fin.natAdd s j) ^ 2) ≤
      (∑ j : Fin m, |x (Fin.natAdd s j)|) / √(s : ℝ) +
        √(∑ i : Fin s, x (Fin.castAdd m i) ^ 2) / 4 := by
  have h := TauCeti.sqrt_sum_Ico_tail_sq_le_add_sqrt_head (antitone_extendAbs hx) hs (s + m)
    fun i _ ↦ extendAbs_nonneg x i
  rw [sum_Ico_extendAbs_tail x (· ^ 2), sum_Ico_extendAbs_tail x (fun t ↦ t),
    sum_range_extendAbs_head x (· ^ 2)] at h
  simpa only [sq_abs] using h

end EuclideanSpace

/-! ### Sharpness and negative-control examples -/

section Examples

/-- Non-constant equality attainment in `TauCeti.sqrt_sum_sq_le_of_antitone` on `(1, 0, 0, 0)`. -/
example :
    let a : Fin 4 → ℝ := ![1, 0, 0, 0]
    √(∑ i, a i ^ 2) =
      (∑ i, a i) / √((3 : ℝ) + 1) + √((3 : ℝ) + 1) / 4 * (a 0 - a (Fin.last 3)) := by
  intro a
  have h4 : √((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Fin.sum_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.last, h4]
  norm_num

/-- Negative control: dropping nonnegativity `0 ≤ a (Fin.last n)` breaks
`TauCeti.sqrt_sum_sq_le_of_antitone` on the antitone sequence `(0, -1)`. -/
example :
    let a : Fin 2 → ℝ := ![0, -1]
    Antitone a ∧
      (∑ i, a i) / √((1 : ℝ) + 1) + √((1 : ℝ) + 1) / 4 * (a 0 - a (Fin.last 1)) <
        √(∑ i, a i ^ 2) := by
  intro a
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  · have ha0 : a 0 = 0 := rfl
    have ha1 : a (Fin.last 1) = -1 := rfl
    have hsum1 : ∑ i : Fin 2, a i = -1 := by simp [Fin.sum_univ_two, a]
    have hsum2 : ∑ i : Fin 2, a i ^ 2 = 1 := by simp [Fin.sum_univ_two, a]
    rw [ha0, ha1, hsum1, hsum2, Real.sqrt_one]
    have h2 : (0 : ℝ) < √((1 : ℝ) + 1) := Real.sqrt_pos.2 (by norm_num)
    have h2sq : √((1 : ℝ) + 1) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) + 1)]
      norm_num
    field_simp
    nlinarith [h2, h2sq]

/-- Negative control: dropping `Antitone a` breaks `TauCeti.sqrt_sum_sq_le_of_antitone` on
`(0, 1)`, even though `0 ≤ a (Fin.last 1)`. -/
example :
    let a : Fin 2 → ℝ := ![0, 1]
    0 ≤ a (Fin.last 1) ∧
      (∑ i, a i) / √((1 : ℝ) + 1) + √((1 : ℝ) + 1) / 4 * (a 0 - a (Fin.last 1)) <
        √(∑ i, a i ^ 2) := by
  intro a
  refine ⟨by simp [a], ?_⟩
  have ha0 : a 0 = 0 := rfl
  have ha1 : a (Fin.last 1) = 1 := rfl
  have hsum1 : ∑ i : Fin 2, a i = 1 := by simp [Fin.sum_univ_two, a]
  have hsum2 : ∑ i : Fin 2, a i ^ 2 = 1 := by simp [Fin.sum_univ_two, a]
  rw [ha0, ha1, hsum1, hsum2, Real.sqrt_one]
  have h2 : (0 : ℝ) < √((1 : ℝ) + 1) := Real.sqrt_pos.2 (by norm_num)
  have h2sq : √((1 : ℝ) + 1) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) + 1)]
    norm_num
  field_simp
  nlinarith [h2, h2sq]

/-- Sharpness of `TauCeti.sqrt_sum_Ico_tail_sq_le_of_antitone` and
`TauCeti.sqrt_sum_Ico_tail_sq_le_add_sqrt_head`: both attain exact equality at `s = 4, N = 5`
on the constant sequence `1`. -/
example :
    let a : ℕ → ℝ := fun _ ↦ 1
    √(∑ i ∈ Ico 4 5, a i ^ 2) =
      (∑ i ∈ Ico 4 5, a i) / √(4 : ℝ) + (∑ i ∈ range 4, a i) / (4 * √(4 : ℝ)) ∧
    √(∑ i ∈ Ico 4 5, a i ^ 2) =
      (∑ i ∈ Ico 4 5, a i) / √(4 : ℝ) + √(∑ i ∈ range 4, a i ^ 2) / 4 := by
  intro a
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [a, sum_const, Nat.card_Ico, card_range, nsmul_eq_mul, one_pow, mul_one]
  norm_num [h4]

/-- Negative control: dropping the underfull lower-bound hypothesis `#s < r → m ≤ 0` breaks
`TauCeti.sqrt_sum_sq_le_div_sqrt_add` on `s = {0}`, `a = 1`, `r = 4`, `m = M = 1`. -/
example :
    let s : Finset ℕ := {0}
    let a : ℕ → ℝ := fun _ ↦ 1
    (∑ i ∈ s, a i) / √(4 : ℝ) + √(4 : ℝ) / 4 * ((1 : ℝ) - 1) < √(∑ i ∈ s, a i ^ 2) := by
  intro s a
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [s, a, sum_singleton, one_pow, Real.sqrt_one, h4]
  norm_num

/-- Negative control: dropping `0 < s` breaks `TauCeti.sqrt_sum_Ico_tail_sq_le_of_antitone` at
`s = 0`, `N = 1`, `a = 1`. -/
example :
    let a : ℕ → ℝ := fun _ ↦ 1
    (∑ i ∈ Ico 0 1, a i) / √(0 : ℝ) + (∑ i ∈ range 0, a i) / (4 * √(0 : ℝ)) <
      √(∑ i ∈ Ico 0 1, a i ^ 2) := by
  intro a
  simp [a]

end Examples
