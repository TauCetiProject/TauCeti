/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Transcendental.Yu.Vanishing
import TauCeti.NumberTheory.Transcendental.Baker.Delta
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.Tower

/-!
# The last stage of Yu's main induction

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function of stage `J` on a support class `t` is

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i Δ(u y + m_i; L₋₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} α_j)`,

where `Δ(x; k, e, τ₀)` is the `τ₀`-th Hasse derivative of `Δ(X; k) ^ e` at `x`, `u = q⁻ᴶ`, and in
Yu's notation `m_i = λ₋₁`, `e_i = λ₀ + 1` and `l_i = (λ₁, …, λ_n)`, while `α_j` stands for Yu's
logarithm `log (α_j ^ (p ^ κ) ζ ^ r_j)`. Each stage vanishes at the integers `0 ≤ s < N'` prime to
`q`, to order `T`. The passage from stage `J` to stage `J + 1`,
`TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt`, divides the exponents
`l_i` by `q` and keeps one residue class of them. Yu runs the induction up to
`J₀ = ⌊log L_n / log q⌋ + 1`, where the exponent `λ_n` of the distinguished logarithm has become
`0`. At that stage the Baker factors are `Δ(b_n λ_j; τ_j)`, and Yu deduces a contradiction with
the nonzero coefficient retained through the induction, from his Lemma 1.6 and the counting
inequalities (2.46)–(2.47) (Yu 1990, §2.5, which refers for the argument to §3.5 and Lemma 2.5 of
Yu 1989). This file proves that deduction for arbitrary parameters satisfying the counting
inequality below, in two steps.

* **Separating the exponent classes.** When `λ_n = 0` and `0 ≤ λ_j ≤ L_j`, the arguments
  `b_n λ_j` of the Baker factors lie in a box with `L_j + 1` values in the coordinate `j`. If the
  vanishing holds for all Baker orders `∑ j, τ_j ≤ ∑ j, L_j`, then the products of Baker factors
  span a polynomial that is nonzero at one point of the box only
  (`TauCeti.sum_filter_eq_zero_of_forall_sum_algebraMap_prod_aeval_multichoose_mul_eq_zero`), so
  the part of `φ` with a fixed exponent vector `(λ₁, …, λ_{n-1})` vanishes by itself. On it the
  exponential factor is common, and it is not zero.
* **The polynomial part.** What remains is the vanishing of
  `∑_i a_i (D^τ₀ Δ(X; L₋₁ + 1) ^ e_i)(u s + m_i)` at the grid points for
  `τ₀ ≤ T - ∑ j, L_j`. If `(L₋₁ + 1) (L₀ + 1)` is smaller than `T + 1 - ∑ j, L_j` times the
  number of grid points, then the coefficients sharing one polynomial part `(m_i, e_i)` sum to
  zero, by Yu's Lemma 1.6. In `TauCeti.Yu` this is
`sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero`.

## Main results

* `TauCeti.Yu.sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero`: at the last
  stage, the coefficients `a_i` with the same exponents `l_i` and the same polynomial part
  `(m_i, e_i)` sum to zero.
* `TauCeti.Yu.eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero`: when the data
  `(l_i, m_i, e_i)` are distinct, every coefficient of the last stage vanishes.

In Yu's application several indices share their data, and the coefficients have the form
`a_i σ(ξ_i)` with rational integers `a_i`. The theorem
`TauCeti.Yu.eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt` in
`TauCeti.NumberTheory.Transcendental.Yu.MainInduction` handles this case using the
`ℚ`-independence of the `ξ_d` in each data class.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.6, §2.4, the main inductive argument, and §2.5.
* K. Yu, *Linear forms in p-adic logarithms*, Acta Arith. 53 (1989), 107–186, §3.5 and
  Lemma 2.5.
-/

public section

open Finset NormedSpace Polynomial

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  {ι κ : Type*} [Fintype ι]

omit [Fintype ι] in
/-- At the last stage, where the exponent `l_n` is `0`, the arguments `b_n l_j - b_j l_n` of the
Baker factors determine the exponents `l`, when `b_n ≠ 0`. -/
private theorem intCast_mul_sub_mul_eq_iff {b : Option ι → ℤ} (hb : b none ≠ 0)
    {l l' : Option ι → ℤ} (hl : l none = 0) (hl' : l' none = 0) :
    (fun j : ι ↦ ((b none * l (some j) - b (some j) * l none : ℤ) : ℚ_[p])) =
        (fun j : ι ↦ ((b none * l' (some j) - b (some j) * l' none : ℤ) : ℚ_[p])) ↔ l = l' := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by rw [h]⟩
  cases j with
  | none => rw [hl, hl']
  | some j =>
    have := congrFun h j
    rw [hl, hl', Int.cast_inj] at this
    exact mul_left_cancel₀ hb (by linarith)

/-- **The last stage of Yu's main induction: the grouped coefficients vanish** (Yu 1990, §2.5).
Consider the auxiliary function of a support class `t`,

`φ(y; τ₀, τ) = ∑_{i ∈ t} a_i Δ(u y + m_i; L₋₁ + 1, e_i, τ₀) ∏ j, Δ(b_n l_{i j} - b_j l_{i n}; τ_j)`
`  exp (y ∑ j, l_{i j} α_j)`,

at a stage where the exponent `l_{i n}` of the distinguished logarithm is `0` and
`0 ≤ l_{i j} ≤ L_j` for `j < n`, with `b_n ≠ 0`. Here `u` is a `p`-adic integer equal to a nonzero
rational number, `m_i ≤ L₋₁` and `1 ≤ e_i ≤ L₀ + 1`. Suppose that `φ(s; τ₀, τ) = 0` for the
integers `0 ≤ s < N'` not divisible by `q` and all orders `τ₀ + ∑ j, τ_j ≤ T`, and that
`(L₋₁ + 1) (L₀ + 1) < (T + 1 - ∑ j, L_j) · #{s < N' | q ∤ s}`. Let `i₀` be such that the
exponential factor `exp (s ∑ j, l_{i₀ j} α_j)` does not vanish at the grid points. Then the
coefficients `a_i` with `(l_i, m_i, e_i) = (l_{i₀}, m_{i₀}, e_{i₀})` sum to zero.

Here `none` is the index `n`. The vanishing hypothesis has the shape of the conclusion of
`TauCeti.Yu.sum_filter_mul_aeval_hasseDeriv_mul_exp_ediv_eq_zero_of_lt`, with `a_i` the image in
`K` of Yu's coefficients. -/
theorem sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero {t : Finset κ}
    {a : κ → K} {b : Option ι → ℤ} (hb : b none ≠ 0) {l : κ → Option ι → ℤ} {L : ι → ℕ}
    (hl : ∀ i ∈ t, l i none = 0 ∧ ∀ j, 0 ≤ l i (some j) ∧ l i (some j) ≤ L j)
    {α : Option ι → K} {u : ℤ_[p]} {u₀ : ℚ} (hu₀ : u₀ ≠ 0) (hu : (u : ℚ_[p]) = u₀)
    {m e : κ → ℕ} {L₁ L₀ : ℕ} (hm : ∀ i ∈ t, m i ≤ L₁) (he : ∀ i ∈ t, 1 ≤ e i ∧ e i ≤ L₀ + 1)
    {q N' T : ℕ}
    (hcount : (L₁ + 1) * (L₀ + 1) < (T + 1 - ∑ j, L j) * #((range N').filter (¬q ∣ ·)))
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, a i * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * α j) = 0)
    {i₀ : κ} (hexp : ∀ s < N', ¬q ∣ s → exp ((s : K) * ∑ j, (l i₀ j : K) * α j) ≠ 0) :
    ∑ i ∈ t with l i = l i₀ ∧ m i = m i₀ ∧ e i = e i₀, a i = 0 := by
  classical
  -- an empty class sums to zero; otherwise its members give `l_{i₀ n} = 0`
  rcases (t.filter fun i ↦ l i = l i₀ ∧ m i = m i₀ ∧ e i = e i₀).eq_empty_or_nonempty with
    h₀ | ⟨i₁, hi₁⟩
  · rw [h₀, sum_empty]
  have hl₀ : l i₀ none = 0 := (mem_filter.1 hi₁).2.1 ▸ (hl i₁ (mem_filter.1 hi₁).1).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  -- the class of `l_{i₀}` vanishes at the grid points, to order `T - ∑ j, L_j`
  have hcls (s : ℕ) (hs : s < N') (hsq : ¬q ∣ s) (τ₀ : ℕ) (hτ₀ : τ₀ < T + 1 - ∑ j, L j) :
      ∑ i ∈ t with l i = l i₀, a i * algebraMap ℚ_[p] K (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
        (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i))) = 0 := by
    have h := sum_filter_eq_zero_of_forall_sum_algebraMap_prod_aeval_multichoose_mul_eq_zero
      (K := K) (s := t)
      (w := fun i j ↦ ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p]))
      (d := fun i ↦ a i * algebraMap ℚ_[p] K
        (aeval ((u * s + m i : ℤ_[p]) : ℚ_[p])
          (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i))) *
        exp ((s : K) * ∑ j, (l i j : K) * α j))
      (A := fun j ↦ (range (L j + 1)).image fun k : ℕ ↦ ((b none * k : ℤ) : ℚ_[p]))
      (fun i hi j ↦ mem_image.2 ⟨(l i (some j)).toNat,
        mem_range.2 (by have := (hl i hi).2 j; omega),
        by rw [(hl i hi).1, Int.toNat_of_nonneg ((hl i hi).2 j).1, mul_zero, sub_zero]⟩)
      (N := ∑ j, L j) (sum_le_sum fun j _ ↦ by
        have := card_image_le (s := range (L j + 1))
          (f := fun k : ℕ ↦ ((b none * k : ℤ) : ℚ_[p]))
        rw [card_range] at this
        omega)
      (fun τ hτ ↦ ?_) i₀
    · rw [filter_congr fun i hi ↦
        intCast_mul_sub_mul_eq_iff hb (hl i hi).1 hl₀] at h
      rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], ← sum_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (hexp s hs hsq)
    · rw [← hzero s hs hsq τ₀ τ (by omega)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      ring
  -- the polynomial part of the class
  have h := sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero
    (F := K) hu₀ (S := ((range N').filter (¬q ∣ ·)).image (Nat.cast : ℕ → K))
    (T := T + 1 - ∑ j, L j) (by rwa [card_image_of_injective _ Nat.cast_injective])
    (t := t.filter fun i ↦ l i = l i₀) (a := a) (fun i hi ↦ hm i (mem_filter.1 hi).1)
    (fun i hi ↦ he i (mem_filter.1 hi).1) (fun x hx τ₀ hτ₀ ↦ ?_) i₀
  · rwa [filter_filter] at h
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
  obtain ⟨hsN, hsq⟩ := mem_filter.1 hs
  rw [← hcls s (mem_range.1 hsN) hsq τ₀ hτ₀]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← aeval_algebraMap_apply]
  congr 2
  push_cast
  rw [hu, eq_ratCast, algebraMap.coe_ratCast]

/-- **The last stage of Yu's main induction: every coefficient vanishes** (Yu 1990, §2.5). Under
the hypotheses of
`TauCeti.Yu.sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero`, if moreover
the data `i ↦ (l_i, m_i, e_i)` are distinct on `t`, then `a_{i₀} = 0`. In Yu's application
several indices share their data; the theorem
`TauCeti.Yu.eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt` handles that case
using the `ℚ`-independence of the basis factors `ξ_d`. -/
theorem eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero {t : Finset κ}
    {a : κ → K} {b : Option ι → ℤ} (hb : b none ≠ 0) {l : κ → Option ι → ℤ} {L : ι → ℕ}
    (hl : ∀ i ∈ t, l i none = 0 ∧ ∀ j, 0 ≤ l i (some j) ∧ l i (some j) ≤ L j)
    {α : Option ι → K} {u : ℤ_[p]} {u₀ : ℚ} (hu₀ : u₀ ≠ 0) (hu : (u : ℚ_[p]) = u₀)
    {m e : κ → ℕ} {L₁ L₀ : ℕ} (hm : ∀ i ∈ t, m i ≤ L₁) (he : ∀ i ∈ t, 1 ≤ e i ∧ e i ≤ L₀ + 1)
    (hinj : Set.InjOn (fun i ↦ (l i, m i, e i)) t) {q N' T : ℕ}
    (hcount : (L₁ + 1) * (L₀ + 1) < (T + 1 - ∑ j, L j) * #((range N').filter (¬q ∣ ·)))
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ t, a i * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * α j) = 0)
    {i₀ : κ} (hi₀ : i₀ ∈ t)
    (hexp : ∀ s < N', ¬q ∣ s → exp ((s : K) * ∑ j, (l i₀ j : K) * α j) ≠ 0) : a i₀ = 0 := by
  have h := sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero hb hl hu₀ hu
    hm he hcount hzero hexp
  rwa [sum_eq_single_of_mem i₀ (mem_filter.2 ⟨hi₀, rfl, rfl, rfl⟩) fun i hi hne ↦ by
    obtain ⟨hit, hli, hmi, hei⟩ := mem_filter.1 hi
    exact absurd (hinj hit hi₀ (by simp only [hli, hmi, hei])) hne] at h

end TauCeti.Yu
