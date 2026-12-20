/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hahn.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import TauCeti.Analysis.SpecialFunctions.Hahn.Orthogonality
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Dual orthogonality of the Hahn polynomials

The Hahn polynomials `Q_n(x; α, β, N)`, `n ≤ N` (`TauCeti.hahn`), are orthogonal on the points
`x = 0, …, N` for the weight `w_x = (α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)`, with the squared norms
`h_n = ∑ₓ w_x Q_n(x)²`. There are as many degrees as points, so the square matrix of their values
is orthogonal after normalization, and its rows are orthogonal as well as its columns:

`∑_{n ≤ N} Q_n(x; α, β, N) Q_n(y; α, β, N) / h_n = δ_{xy} / w_x`.

Read as a statement about functions of the degree `n`, this is the orthogonality of the dual Hahn
polynomials (DLMF 18.25; Vilenkin–Klimyk, §8.5.2).

## Main results

* `TauCeti.weight_mul_sum_degree_hahn_mul_hahn`: the dual orthogonality, multiplied by `w_x`,
  whenever no weight and no norm vanishes; the condition for this is stated in terms of `α` and `β`.
* `TauCeti.sum_degree_hahn_mul_hahn`: the dual orthogonality for `α, β > -1`.

The norms are written as sums; `TauCeti.sum_hahn_mul_hahn_self` evaluates them. At `α + β = -1`
the closed form printed in DLMF Table 18.19.1 is `0 / 0` for `n = 0`, and the theorems here need no
exception.

## References

* NIST *Digital Library of Mathematical Functions*, §18.25 and Table 18.19.1,
  <https://dlmf.nist.gov/18.25>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.5.2, p. 549.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The squared norm of `Q_n`, `n ≤ N`, does not vanish if `(α + 1)_N`, `(β + 1)_N` and
`(α + β + 2)_{2N-1}` do not. -/
private theorem sum_hahn_mul_hahn_self_ne_zero {N n : ℕ} (hn : n ≤ N) {α β : ℝ}
    (hα : (ascPochhammer ℝ N).eval (α + 1) ≠ 0) (hβ : (ascPochhammer ℝ N).eval (β + 1) ≠ 0)
    (hαβ : (ascPochhammer ℝ (2 * N - 1)).eval (α + β + 2) ≠ 0) :
    ∑ x ∈ range (N + 1),
        (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
          (x.factorial * (N - x).factorial) * hahn N n α β x * hahn N n α β x ≠ 0 := by
  have hαn := ascPochhammer_eval_ne_zero_of_le hn hα
  -- a shorter product starting later in `(α + β + 2)_{2N-1}` does not vanish either
  have hshift {i k : ℕ} (h : i + k ≤ 2 * N - 1) :
      (ascPochhammer ℝ k).eval (α + β + 2 + i) ≠ 0 := by
    have := ascPochhammer_eval_ne_zero_of_le h hαβ
    rw [ascPochhammer_add_eval] at this
    exact right_ne_zero_of_mul this
  have h₁ : (ascPochhammer ℝ n).eval (n + α + β + 1) ≠ 0 := by
    rcases n with _ | n
    · simp
    · convert hshift (i := n) (k := n + 1) (by omega) using 2
      push_cast
      ring
  have h₂ : (ascPochhammer ℝ (N - n)).eval (2 * n + α + β + 2) ≠ 0 := by
    rcases hn.eq_or_lt with rfl | hlt
    · simp
    · convert hshift (i := 2 * n) (k := N - n) (by omega) using 2
      push_cast
      ring
  rw [sum_hahn_mul_hahn_self hn hαn]
  have hN := ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) hn
  have hβn := ascPochhammer_eval_ne_zero_of_le hn hβ
  simp [h₁, h₂, hαn, hβn, hN, Nat.factorial_ne_zero]

/-- **Dual orthogonality of the Hahn polynomials**, multiplied by the weight. Let `(α + 1)_N`,
`(β + 1)_N` and `(α + β + 2)_{2N-1}` be nonzero, which says that no weight
`w_x = (α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)` and no norm `h_n = ∑_z w_z Q_n(z)²` vanishes. Then
`w_x ∑_{n ≤ N} Q_n(x) Q_n(y) / h_n = δ_{xy}` at the points `x, y` of `{0, …, N}`. -/
theorem weight_mul_sum_degree_hahn_mul_hahn {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) {α β : ℝ}
    (hα : (ascPochhammer ℝ N).eval (α + 1) ≠ 0) (hβ : (ascPochhammer ℝ N).eval (β + 1) ≠ 0)
    (hαβ : (ascPochhammer ℝ (2 * N - 1)).eval (α + β + 2) ≠ 0) :
    (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
        (x.factorial * (N - x).factorial) *
      ∑ n ∈ range (N + 1), hahn N n α β x * hahn N n α β y /
        ∑ z ∈ range (N + 1),
          (ascPochhammer ℝ z).eval (α + 1) * (ascPochhammer ℝ (N - z)).eval (β + 1) /
            (z.factorial * (N - z).factorial) * hahn N n α β z * hahn N n α β z =
      if x = y then 1 else 0 := by
  -- abbreviate the weight and the norm
  set w : ℕ → ℝ := fun z ↦ (ascPochhammer ℝ z).eval (α + 1) *
    (ascPochhammer ℝ (N - z)).eval (β + 1) / (z.factorial * (N - z).factorial)
  set h : ℕ → ℝ := fun n ↦ ∑ z ∈ range (N + 1), w z * hahn N n α β z * hahn N n α β z
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := .of fun n z ↦ hahn N n α β (z : ℕ) / h n
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := .of fun z m ↦ w z * hahn N m α β (z : ℕ)
  have hAB : A * B = 1 := by
    ext n m
    have hn : (n : ℕ) ≤ N := Nat.lt_succ_iff.1 n.isLt
    have hm : (m : ℕ) ≤ N := Nat.lt_succ_iff.1 m.isLt
    have hsum : (A * B) n m =
        (∑ z ∈ range (N + 1), w z * hahn N n α β z * hahn N m α β z) / h n := by
      rw [Matrix.mul_apply, sum_div, ← Fin.sum_univ_eq_sum_range
        (fun z : ℕ ↦ w z * hahn N n α β z * hahn N m α β z / h n)]
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [A, B, Matrix.of_apply]
      ring
    rw [hsum, Matrix.one_apply]
    split_ifs with hnm
    · subst hnm
      exact div_self (sum_hahn_mul_hahn_self_ne_zero hn hα hβ hαβ)
    · rw [sum_hahn_mul_hahn_of_ne hn hm (Fin.val_ne_of_ne hnm)
        (ascPochhammer_eval_ne_zero_of_le hn hα) (ascPochhammer_eval_ne_zero_of_le hm hα),
        zero_div]
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  replace hBA := congrFun₂ hBA ⟨x, Nat.lt_succ_iff.2 hx⟩ ⟨y, Nat.lt_succ_iff.2 hy⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply, Fin.mk.injEq] at hBA
  rw [← hBA, mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun n : ℕ ↦ w x * (hahn N n α β x * hahn N n α β y / h n))]
  exact sum_congr rfl fun n _ ↦ by ring

/-- **Dual orthogonality of the Hahn polynomials** (DLMF 18.25; Vilenkin–Klimyk, §8.5.2): for
`α, β > -1` and the points `x, y` of `{0, …, N}`,
`∑_{n ≤ N} Q_n(x; α, β, N) Q_n(y; α, β, N) / h_n = δ_{xy} / w_x`, with the weight
`w_x = (α + 1)ₓ (β + 1)_{N-x} / (x! (N - x)!)` and the norm `h_n = ∑_z w_z Q_n(z)²`, which is
evaluated in `TauCeti.sum_hahn_mul_hahn_self`. -/
theorem sum_degree_hahn_mul_hahn {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∑ n ∈ range (N + 1), hahn N n α β x * hahn N n α β y /
        ∑ z ∈ range (N + 1),
          (ascPochhammer ℝ z).eval (α + 1) * (ascPochhammer ℝ (N - z)).eval (β + 1) /
            (z.factorial * (N - z).factorial) * hahn N n α β z * hahn N n α β z =
      if x = y then
        1 / ((ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
          (x.factorial * (N - x).factorial))
      else 0 := by
  have hα' (k : ℕ) : 0 < (ascPochhammer ℝ k).eval (α + 1) := ascPochhammer_pos k _ (by linarith)
  have hβ' (k : ℕ) : 0 < (ascPochhammer ℝ k).eval (β + 1) := ascPochhammer_pos k _ (by linarith)
  have key := weight_mul_sum_degree_hahn_mul_hahn hx hy (hα' N).ne' (hβ' N).ne'
    (ascPochhammer_pos _ _ (by linarith)).ne'
  have hw : (ascPochhammer ℝ x).eval (α + 1) * (ascPochhammer ℝ (N - x)).eval (β + 1) /
      (x.factorial * (N - x).factorial) ≠ 0 :=
    (div_pos (mul_pos (hα' x) (hβ' (N - x))) (by positivity)).ne'
  rw [eq_div_of_mul_eq hw ((mul_comm _ _).trans key), ite_div, zero_div]

end TauCeti
