/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square-root lifting for nonnegative sequences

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
(`TauCeti.sqrt_sum_sq_le_of_antitone`). Its equality cases are described by
`TauCeti.sqrt_sum_sq_eq_of_antitone_iff`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 6.14 (p. 144).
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

/-- **Square-root lifting on a finite set** (Foucart and Rauhut, Lemma 6.14). If `a` takes
nonnegative values in `[m, M]` on `s`, then
`√(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √#s + √#s / 4 * (M - m)`. -/
theorem sqrt_sum_sq_le_of_mem_Icc {ι : Type*} (s : Finset ι) (a : ι → ℝ) {m M : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, m ≤ a i) (hM : ∀ i ∈ s, a i ≤ M) :
    √(∑ i ∈ s, a i ^ 2) ≤ (∑ i ∈ s, a i) / √(#s : ℝ) + √(#s : ℝ) / 4 * (M - m) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hl : ∀ i ∈ s, max m 0 ≤ a i := fun i hi ↦ max_le (hm i hi) (h0 i hi)
  have hd := sub_nonneg.mpr ((hl i₀ hi₀).trans (hM i₀ hi₀))
  have hsum : 0 ≤ ∑ i ∈ s, a i := sum_nonneg h0
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left m 0) M) (by positivity)) _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, sub_nonneg.mp ?_⟩
  rw [sq_sum_div_sqrt_add_sub_sum_sq]
  have hterm : 0 ≤ ∑ i ∈ s, (M - a i) * (a i - max m 0) :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr (hM i hi)) (sub_nonneg.mpr (hl i hi))
  exact add_nonneg (add_nonneg hterm (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) hd)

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
entry in `{0, M}` and a quarter of the entries at `M`, i.e., `4 * ∑ i ∈ s, a i = #s * M`. -/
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

/-! ### Sharpness and negative-control examples -/

section Examples

/-- Non-constant equality attainment in `TauCeti.sqrt_sum_sq_le_of_antitone` on `(1, 0, 0, 0)`. -/
example :
    let a : Fin 4 → ℝ := ![1, 0, 0, 0]
    √(∑ i, a i ^ 2) =
      (∑ i, a i) / √((3 : ℝ) + 1) + √((3 : ℝ) + 1) / 4 * (a 0 - a (Fin.last 3)) := by
  intro a
  have ha : Antitone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  apply (sqrt_sum_sq_eq_of_antitone_iff a ha (by simp [a])).mpr
  right
  refine ⟨by simp [a], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [a]
  · rw [Fin.sum_univ_four]
    norm_num [a]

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

end Examples

end TauCeti
