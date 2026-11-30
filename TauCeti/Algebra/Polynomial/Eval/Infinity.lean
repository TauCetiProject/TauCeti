/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! # Polynomial signs and degree comparisons at infinity over an ordered field

Over a linearly ordered field, a polynomial eventually has the sign of its leading coefficient
to the right, and the sign of `leadingCoeff * (-1) ^ natDegree` to the left. The bounds are
elements of the field itself, so no Archimedean or topological assumption is needed. The `List`
versions give a single bound working for every polynomial in a list, as needed for sign
variations of Sturm chains at infinity.

From `exists_sign_atTop`, nonnegativity at infinity implies nonnegativity of the leading
coefficient (and of any coefficient at index `≥ natDegree`), and pointwise dominance at infinity
between eventually nonnegative polynomials implies a degree inequality `A.degree ≤ B.degree`; over
Archimedean fields, the same conclusions hold from eventual inequalities along natural-number
casts.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Beyond some bound in the field, a polynomial has the sign of its leading coefficient. -/
theorem exists_sign_atTop (p : R[X]) : ∃ B : R, ∀ x, B < x →
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  rcases eq_or_ne p.natDegree 0 with hn | hn
  · exact ⟨0, fun x _ => by rw [eq_C_of_natDegree_eq_zero hn]; simp⟩
  have hlc : p.leadingCoeff ≠ 0 := by simpa using ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn)
  let S := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg (p.coeff i)
  refine ⟨1 + S / |p.leadingCoeff|, fun x hx => ?_⟩
  have hx1 : 1 < x := by have := div_nonneg hS (abs_nonneg p.leadingCoeff); linarith
  have hdom : S < |p.leadingCoeff| * x := by
    rw [mul_comm, ← div_lt_iff₀ (abs_pos.mpr hlc)]
    linarith
  -- The lower-order terms are dominated by the leading term.
  have ht : |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| <
      |p.leadingCoeff| * x ^ p.natDegree :=
    calc _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ (p.natDegree - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans hx1)]
          gcongr
          · exact hx1.le
          · exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      _ = S * x ^ (p.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      _ < |p.leadingCoeff| * x * x ^ (p.natDegree - 1) := by gcongr
      _ = |p.leadingCoeff| * x ^ p.natDegree := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
  have := abs_lt.mp ht
  rcases hlc.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at this
    rw [sign_neg hneg, sign_neg (by linarith)]
  · rw [abs_of_pos hpos] at this
    rw [sign_pos hpos, sign_pos (by linarith)]

/-- Below some bound in the field, a polynomial has the sign of
`leadingCoeff * (-1) ^ natDegree`. -/
theorem exists_sign_atBot (p : R[X]) : ∃ B : R, ∀ x, x < B →
    SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  obtain ⟨B, hB⟩ := exists_sign_atTop (p.comp (-X))
  refine ⟨-B, fun x hx => ?_⟩
  simpa [leadingCoeff_comp (by simp : (-X : R[X]).natDegree ≠ 0)] using hB (-x) (by linarith)

/-- Eventually along `Filter.atTop`, a polynomial has the sign of its leading coefficient. -/
theorem eventually_sign_eval_atTop (p : R[X]) :
    ∀ᶠ x : R in Filter.atTop, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  obtain ⟨B, hB⟩ := exists_sign_atTop p
  exact Filter.eventually_atTop.mpr ⟨B + 1, fun x hx => hB x (lt_of_lt_of_le (lt_add_one B) hx)⟩

/-- If a polynomial is eventually nonnegative at infinity, its leading coefficient is
nonnegative. -/
theorem leadingCoeff_nonneg_of_eventually_nonneg {p : R[X]}
    (hp : ∀ᶠ x : R in Filter.atTop, 0 ≤ p.eval x) : 0 ≤ p.leadingCoeff := by
  obtain ⟨x, hsign, hx⟩ := ((eventually_sign_eval_atTop p).and hp).exists
  by_contra! hlt
  rw [sign_neg hlt] at hsign
  exact absurd (sign_eq_neg_one_iff.mp hsign) (not_lt.mpr hx)

/-- If a polynomial is eventually nonnegative at infinity and `p.natDegree ≤ d`, then `p.coeff d`
is nonnegative. -/
theorem coeff_nonneg_of_eventually_nonneg_of_natDegree_le {p : R[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (hp : ∀ᶠ x : R in Filter.atTop, 0 ≤ p.eval x) : 0 ≤ p.coeff d := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · rw [coeff_natDegree]
    exact leadingCoeff_nonneg_of_eventually_nonneg hp
  · rw [coeff_eq_zero_of_natDegree_lt hlt]

/-- If `A` is eventually nonnegative and eventually bounded above by `B` at infinity, then
`A.degree ≤ B.degree`. -/
theorem degree_le_of_eventually_le {A B : R[X]} (hA : ∀ᶠ x : R in Filter.atTop, 0 ≤ A.eval x)
    (hAB : ∀ᶠ x : R in Filter.atTop, A.eval x ≤ B.eval x) : A.degree ≤ B.degree := by
  by_contra! hlt
  have hAne : A ≠ 0 := fun h0 => by simp [h0] at hlt
  have hAlc : 0 < A.leadingCoeff :=
    lt_of_le_of_ne (leadingCoeff_nonneg_of_eventually_nonneg hA)
      (Ne.symm (leadingCoeff_ne_zero.mpr hAne))
  have hBlc : (B - A).leadingCoeff = -A.leadingCoeff := by
    rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt (by simpa using hlt), leadingCoeff_neg]
  have hBnonneg : 0 ≤ (B - A).leadingCoeff :=
    leadingCoeff_nonneg_of_eventually_nonneg (hAB.mono fun x hx => by simp [hx])
  linarith

/-- If `P₂` is eventually nonnegative and eventually bounded above by `P₁ + P₃` at infinity, then
`P₂.degree ≤ max P₁.degree P₃.degree`. -/
theorem degree_le_max_of_eventually_le {P₁ P₂ P₃ : R[X]}
    (h13 : ∀ᶠ x : R in Filter.atTop, P₂.eval x ≤ P₁.eval x + P₃.eval x)
    (h2pos : ∀ᶠ x : R in Filter.atTop, 0 ≤ P₂.eval x) : P₂.degree ≤ max P₁.degree P₃.degree :=
  (degree_le_of_eventually_le h2pos (by simpa using h13)).trans (degree_add_le P₁ P₃)

/-- Over an Archimedean ordered field, if `p` is eventually nonnegative at natural numbers, its
leading coefficient is nonnegative. -/
theorem leadingCoeff_nonneg_of_eventually_natCast_nonneg [Archimedean R] {p : R[X]}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p.eval (n : R)) : 0 ≤ p.leadingCoeff := by
  obtain ⟨n, hsign, hn⟩ := ((eventually_sign_eval_atTop p).natCast_atTop.and hp).exists
  by_contra! hlt
  rw [sign_neg hlt] at hsign
  exact absurd (sign_eq_neg_one_iff.mp hsign) (not_lt.mpr hn)

/-- Over an Archimedean ordered field, if `p` is eventually nonnegative at natural numbers and
`p.natDegree ≤ d`, then `p.coeff d` is nonnegative. -/
theorem coeff_nonneg_of_eventually_natCast_nonneg_of_natDegree_le [Archimedean R] {p : R[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) (hp : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p.eval (n : R)) :
    0 ≤ p.coeff d := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · rw [coeff_natDegree]
    exact leadingCoeff_nonneg_of_eventually_natCast_nonneg hp
  · rw [coeff_eq_zero_of_natDegree_lt hlt]

/-- Over an Archimedean ordered field, if `A` is eventually nonnegative and eventually bounded above
by `B` at natural numbers, then `A.degree ≤ B.degree`. -/
theorem degree_le_of_eventually_natCast_le [Archimedean R] {A B : R[X]}
    (hA : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ A.eval (n : R))
    (hAB : ∀ᶠ n : ℕ in Filter.atTop, A.eval (n : R) ≤ B.eval (n : R)) : A.degree ≤ B.degree := by
  by_contra! hlt
  have hAne : A ≠ 0 := fun h0 => by simp [h0] at hlt
  have hAlc : 0 < A.leadingCoeff :=
    lt_of_le_of_ne (leadingCoeff_nonneg_of_eventually_natCast_nonneg hA)
      (Ne.symm (leadingCoeff_ne_zero.mpr hAne))
  have hBlc : (B - A).leadingCoeff = -A.leadingCoeff := by
    rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt (by simpa using hlt), leadingCoeff_neg]
  have hBnonneg : 0 ≤ (B - A).leadingCoeff :=
    leadingCoeff_nonneg_of_eventually_natCast_nonneg (hAB.mono fun n hn => by simp [hn])
  linarith

/-- Over an Archimedean ordered field, if `P₂` is eventually nonnegative and eventually bounded
above by `P₁ + P₃` at natural numbers, then `P₂.degree ≤ max P₁.degree P₃.degree`. -/
theorem degree_le_max_of_eventually_natCast_le [Archimedean R] {P₁ P₂ P₃ : R[X]}
    (h13 : ∀ᶠ n : ℕ in Filter.atTop, P₂.eval (n : R) ≤ P₁.eval (n : R) + P₃.eval (n : R))
    (h2pos : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ P₂.eval (n : R)) :
    P₂.degree ≤ max P₁.degree P₃.degree :=
  (degree_le_of_eventually_natCast_le h2pos (by simpa using h13)).trans (degree_add_le P₁ P₃)

end Polynomial

namespace List

open Polynomial Filter

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A single bound beyond which every polynomial in a list has the sign of its leading
coefficient. -/
theorem exists_signs_atTop (cs : List R[X]) : ∃ B : R,
    ∀ p ∈ cs, ∀ x, B < x → SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp <| cs.finite_toSet.eventually_all.mpr fun p _ =>
    (eventually_gt_atTop _).mono (exists_sign_atTop p).choose_spec
  exact ⟨B, fun p hp x hx => hB x hx.le p hp⟩

/-- A single bound below which every polynomial `p` in a list has the sign of
`p.leadingCoeff * (-1) ^ p.natDegree`. -/
theorem exists_signs_atBot (cs : List R[X]) : ∃ B : R,
    ∀ p ∈ cs, ∀ x, x < B →
      SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  obtain ⟨B, hB⟩ := eventually_atBot.mp <| cs.finite_toSet.eventually_all.mpr fun p _ =>
    (eventually_lt_atBot _).mono (exists_sign_atBot p).choose_spec
  exact ⟨B, fun p hp x hx => hB x hx.le p hp⟩

end List
