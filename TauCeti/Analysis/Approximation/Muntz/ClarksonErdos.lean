/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Approximation.Muntz.L2Distance
import TauCeti.Data.Nat.Factorial.BigOperators

/-!
# The closure of a nondense Müntz space

Let `λₖ` be natural numbers with `∑ₖ 1/λₖ < ∞`. By the Müntz–Szász theorem the powers `x ^ λₖ` do
not span a dense subspace of `C[0, 1]`. The Clarkson–Erdős theorem describes the uniform closure of
their span: it consists of the continuous functions on `[0, 1]` that are the sum of a power series
`∑ₖ aₖ x ^ λₖ` on `[0, 1)`. In particular the only powers in the closure are the `x ^ λₖ`.

The theorem rests on a bound for the coefficients of a combination `p = ∑ₖ cₖ x ^ λₖ` of distinct
powers. It is subexponential in the exponent and does not depend on the number of terms: for every
`ε > 0` there is `C` with `cₖ² ≤ C e ^ (ε λₖ) ∫₀¹ p²`. It says that the `L²[0, 1]` distance from
`x ^ λₖ` to the span of the other powers is not exponentially small in `λₖ`.

## Main results

* `TauCeti.exists_sq_le_mul_exp_mul_integral_sq_sum_pow`: the bound for the coefficients.
* `TauCeti.mem_topologicalClosure_span_pow_iff`: the Clarkson–Erdős theorem.
* `TauCeti.pow_mem_topologicalClosure_span_pow_iff`: the power `x ^ m` lies in the closure exactly
  when `m` is one of the `λₖ`.

## References

* J. A. Clarkson and P. Erdős, *Approximation by polynomials*, Duke Math. J. 10 (1943), 5–11.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Lemma 6.1 and Theorem 6.2, pp. 349–350.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, E.3, pp. 177–178.
-/

public section

open Finset Filter Topology

namespace TauCeti

variable {ι : Type*} {lam : ι → ℕ}

/-! ### A subexponential bound for the coefficients -/

/-- The distances from `m` to `n` distinct natural numbers on one side of it, each divided by `M`,
have product at least `x ^ n * exp (-(M * x))` for every `x ≥ 0`. -/
private theorem pow_card_mul_exp_neg_le_prod_abs_sub_div (hinj : Function.Injective lam)
    {s : Finset ι} {m : ℕ} (hs : (∀ j ∈ s, lam j < m) ∨ ∀ j ∈ s, m < lam j) {M x : ℝ}
    (hM : 0 < M) (hx : 0 ≤ x) :
    x ^ #s * Real.exp (-(M * x)) ≤ ∏ j ∈ s, |(m : ℝ) - lam j| / M := by
  have hfac : ((#s).factorial : ℝ) ≤ ∏ j ∈ s, |(m : ℝ) - lam j| := by
    have h := factorial_card_le_prod_natAbs_sub (i := (m : ℤ))
      (t := s.map ⟨fun j ↦ (lam j : ℤ), Nat.cast_injective.comp hinj⟩) (by simpa using hs)
    rw [card_map, prod_map] at h
    refine (Nat.cast_le (α := ℝ).2 h).trans_eq ?_
    simp [Nat.cast_natAbs]
  have hexp := Real.pow_div_factorial_le_exp (x := M * x) (by positivity) #s
  rw [div_le_iff₀ (by positivity), mul_pow] at hexp
  rw [prod_div_distrib, prod_const, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), mul_comm (x ^ _), mul_comm (∏ j ∈ s, _)]
  exact hexp.trans (by gcongr)

/-- A factor `|m - n| / (m + n + 1)` with `n > 2m` is at least `exp (-2 (2m + 1) / n)`. -/
private theorem exp_neg_le_abs_sub_div {m n : ℕ} (h : 2 * m < n) :
    Real.exp (-(2 * ((2 * m + 1) / n))) ≤ |(m : ℝ) - n| / (m + n + 1) := by
  have h' : (2 * m + 1 : ℝ) ≤ n := by exact_mod_cast h
  have hn : (0 : ℝ) < n := by linarith [m.cast_nonneg (α := ℝ)]
  rw [abs_sub_comm, abs_of_nonneg (by linarith), Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  calc (m + n + 1 : ℝ) ≤ (n - m) * (2 * ((2 * m + 1) / n) + 1) := by
        have : (n - m) * (2 * ((2 * m + 1) / n) + 1) - (m + n + 1 : ℝ) =
            (2 * m + 1) * (n - 2 * m) / n := by field_simp; ring
        have : (0 : ℝ) ≤ (2 * m + 1) * (n - 2 * m) / n := by
          have : (0 : ℝ) ≤ n - 2 * m := by linarith
          positivity
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

/-- The factors with `λⱼ ≤ 2m`. Each costs at most `exp (-t)`, up to a common factor which is
negligible for large `t`. -/
private theorem exp_neg_le_prod_of_le (hinj : Function.Injective lam) {m : ℕ} {s : Finset ι}
    (hs : ∀ j ∈ s, lam j ≠ m) (hle : ∀ j ∈ s, lam j ≤ 2 * m) (t : ℝ) :
    Real.exp (-(t * #s + 4 * (2 * m + 1) * Real.exp (-t))) ≤
      ∏ j ∈ s, |(m : ℝ) - lam j| / (m + lam j + 1) := by
  -- The exponents on one side of `m`.
  have hside : ∀ A ⊆ s, ((∀ j ∈ A, lam j < m) ∨ ∀ j ∈ A, m < lam j) →
      Real.exp (-(t * #A + 2 * (2 * m + 1) * Real.exp (-t))) ≤
        ∏ j ∈ A, |(m : ℝ) - lam j| / (m + lam j + 1) := by
    intro A hA h
    have h := pow_card_mul_exp_neg_le_prod_abs_sub_div hinj h
      (M := 2 * (2 * m + 1)) (by positivity) (Real.exp_pos (-t)).le
    rw [← Real.exp_natCast_mul, ← Real.exp_add] at h
    refine (le_of_eq ?_).trans (h.trans (Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
      fun j hj ↦ ?_))
    · ring_nf
    · have : (lam j : ℝ) ≤ 2 * m := by exact_mod_cast hle j (hA hj)
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hlow := hside {j ∈ s | lam j < m} (filter_subset _ _) (.inl fun j hj ↦ (mem_filter.1 hj).2)
  have hhigh := hside {j ∈ s | ¬ lam j < m} (filter_subset _ _) (.inr fun j hj ↦ by
    have := mem_filter.1 hj
    have := hs j this.1
    omega)
  rw [← prod_filter_mul_prod_filter_not s (lam · < m)]
  refine le_trans (le_of_eq ?_) (mul_le_mul hlow hhigh (Real.exp_pos _).le
    (prod_nonneg fun j _ ↦ by positivity))
  rw [← Real.exp_add, ← card_filter_add_card_filter_not (s := s) (lam · < m)]
  push_cast
  ring_nf

/-- If `∑ₖ 1/λₖ < ∞`, the number of the exponents at most `2m` and the sum of `(2m + 1)/λⱼ` over
the others are together at most `N + (2m + 1) η`, for every `η > 0` and some `N` independent of
`m`. -/
private theorem exists_card_add_sum_le (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, ∀ (m : ℕ) (s : Finset ι),
      #{j ∈ s | lam j ≤ 2 * m} + ∑ j ∈ s with ¬ lam j ≤ 2 * m, (2 * m + 1 : ℝ) / lam j ≤
        N + (2 * m + 1) * η := by
  classical
  obtain ⟨J, hJ⟩ := summable_iff_vanishing_norm.1 hsum η hη
  -- The zero exponent has reciprocal `0` in Lean, so it is counted among the exceptions.
  set K := J ∪ ({0} : Finset ℕ).preimage lam hinj.injOn
  refine ⟨#K, fun m s ↦ ?_⟩
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← sum_ite,
    ← sum_filter_add_sum_filter_not s (· ∈ K)]
  gcongr
  · refine (sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans ?_
    · split_ifs with h
      · rfl
      · exact div_le_one_of_le₀ (by exact_mod_cast not_le.1 h) (by positivity)
    · rw [nsmul_one]
      exact_mod_cast card_le_card fun j hj ↦ (mem_filter.1 hj).2
  · calc _ ≤ ∑ j ∈ s with j ∉ K, (2 * m + 1 : ℝ) * (1 / lam j) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj0 : lam j ≠ 0 := fun h ↦ (mem_filter.1 hj).2 (by simp [K, h])
          have hpos : (0 : ℝ) < lam j := by positivity
          rw [mul_one_div]
          split_ifs with h
          · rw [one_le_div hpos]
            have : (lam j : ℝ) ≤ 2 * m := by exact_mod_cast h
            linarith
          · rfl
      _ ≤ (2 * m + 1) * η := by
          rw [← mul_sum]
          gcongr
          refine (le_abs_self _).trans (hJ _ (disjoint_left.2 fun j hj hjJ ↦ ?_)).le
          exact (mem_filter.1 hj).2 (mem_union_left _ hjJ)

/-- For distinct natural numbers `λₖ` with `∑ₖ 1/λₖ < ∞`, the products
`∏ⱼ |m - λⱼ| / (m + λⱼ + 1)` over finite sets of exponents different from `m` are bounded below by
a function of `m` which decays more slowly than any given exponential. -/
private theorem exists_mul_exp_neg_le_prod (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (m : ℕ) (s : Finset ι), (∀ j ∈ s, lam j ≠ m) →
      C * Real.exp (-(ε * m)) ≤ ∏ j ∈ s, |(m : ℝ) - lam j| / (m + lam j + 1) := by
  -- An exponent at most `2m` costs a factor `exp (-t)`; choose `t` first, then their density `η`.
  set t := max 2 (Real.log (16 / ε))
  have ht : 2 ≤ t := le_max_left _ _
  have hexpt : 4 * Real.exp (-t) ≤ ε / 4 := by
    have : Real.exp (-t) ≤ (16 / ε)⁻¹ := by
      rw [← Real.exp_log (show 0 < 16 / ε by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    rw [inv_div] at this
    linarith
  obtain ⟨N, hN⟩ := exists_card_add_sum_le hinj hsum (η := ε / (4 * t)) (by positivity)
  refine ⟨Real.exp (-(t * N + ε / 2)), Real.exp_pos _, fun m s hs ↦ ?_⟩
  have hnear := exp_neg_le_prod_of_le hinj (s := {j ∈ s | lam j ≤ 2 * m})
    (fun j hj ↦ hs j (mem_filter.1 hj).1) (fun j hj ↦ (mem_filter.1 hj).2) t
  have hfar : Real.exp (-(t * ∑ j ∈ s with ¬ lam j ≤ 2 * m, (2 * m + 1 : ℝ) / lam j)) ≤
      ∏ j ∈ s with ¬ lam j ≤ 2 * m, |(m : ℝ) - lam j| / (m + lam j + 1) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j hj ↦ ?_
    refine le_trans ?_ (exp_neg_le_abs_sub_div (not_le.1 (mem_filter.1 hj).2))
    gcongr
  rw [← prod_filter_mul_prod_filter_not s (lam · ≤ 2 * m)]
  refine le_trans ?_ (mul_le_mul hnear hfar (Real.exp_pos _).le
    (prod_nonneg fun j _ ↦ by positivity))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (hN m s) (show 0 ≤ t by linarith)
  have h2 : t * ((2 * m + 1) * (ε / (4 * t))) = (2 * m + 1) * (ε / 4) := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hexpt (show (0 : ℝ) ≤ 2 * m + 1 by positivity)
  rw [mul_add t N, h2] at h1
  linarith

/-- The squared `L²[0, 1]` norm of a combination of distinct powers is at least the square of a
coefficient times the squared distance from its power to the span of the others. -/
private theorem sq_mul_prod_le_integral_sq_sum_pow (hinj : Function.Injective lam) {s : Finset ι}
    {k : ι} (hk : k ∈ s) (c : ι → ℝ) [DecidableEq ι] :
    c k ^ 2 * ((2 * lam k + 1 : ℝ)⁻¹ *
        (∏ j ∈ s.erase k, |(lam k : ℝ) - lam j| / (lam k + lam j + 1)) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (∑ j ∈ s, c j * x ^ lam j) ^ 2 := by
  have hneg : ∀ n : ℕ, (-1 / 2 : ℝ) < n := fun n ↦ by linarith [n.cast_nonneg (α := ℝ)]
  rcases eq_or_ne (c k) 0 with h0 | h0
  · rw [h0, zero_pow two_ne_zero, zero_mul]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hdist := iInf_integral_sq_rpow_sub_sum (hneg (lam k))
    (lam := fun j : s.erase k ↦ (lam j : ℝ)) (fun j ↦ hneg _)
    (Nat.cast_injective.comp (hinj.comp Subtype.val_injective))
  have hbdd : BddBelow (Set.range fun d : s.erase k → ℝ ↦
      ∫ x in (0 : ℝ)..1, (x ^ (lam k : ℝ) - ∑ j, d j * x ^ (lam j : ℝ)) ^ 2) :=
    ⟨0, by
      rintro _ ⟨d, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _⟩
  have hle := ciInf_le hbdd fun j ↦ -(c j / c k)
  rw [hdist, prod_coe_sort (s.erase k)
    fun j ↦ (((lam k : ℝ) - lam j) / (lam k + lam j + 1)) ^ 2] at hle
  calc _ = c k ^ 2 * ((2 * lam k + 1 : ℝ)⁻¹ *
        ∏ j ∈ s.erase k, (((lam k : ℝ) - lam j) / (lam k + lam j + 1)) ^ 2) := by
        rw [← prod_pow]
        simp only [div_pow, sq_abs]
    _ ≤ c k ^ 2 * _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1 with x
        rw [← mul_pow, ← add_sum_erase s _ hk, sum_coe_sort (s.erase k)
          fun j ↦ -(c j / c k) * x ^ (lam j : ℝ)]
        simp only [Real.rpow_natCast, neg_mul, sum_neg_distrib, sub_neg_eq_add, mul_add, mul_sum]
        congr 2
        refine sum_congr rfl fun j _ ↦ ?_
        field_simp

/-- **Coefficients of combinations of sparse powers.** Let `λₖ` be distinct natural numbers with
`∑ₖ 1/λₖ < ∞`. For every `ε > 0` the coefficients of a combination `∑ⱼ cⱼ x ^ λⱼ` satisfy
`cₖ² ≤ C exp (ε λₖ) ∫₀¹ (∑ⱼ cⱼ x ^ λⱼ)²`, where `C` depends only on `ε` and the family of
exponents, not on the combination. Equivalently, the squared `L²[0, 1]` distance from `x ^ λₖ` to
the span of the other powers is at least `C⁻¹ exp (-ε λₖ)`. -/
theorem exists_sq_le_mul_exp_mul_integral_sq_sum_pow (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (s : Finset ι) (c : ι → ℝ), ∀ k ∈ s,
      c k ^ 2 ≤ C * Real.exp (ε * lam k) *
        ∫ x in (0 : ℝ)..1, (∑ j ∈ s, c j * x ^ lam j) ^ 2 := by
  classical
  obtain ⟨C, hC, hprod⟩ := exists_mul_exp_neg_le_prod hinj hsum (ε := ε / 4) (by positivity)
  refine ⟨(1 + 4 / ε) / C ^ 2, by positivity, fun s c k hk ↦ ?_⟩
  have hle := sq_mul_prod_le_integral_sq_sum_pow hinj hk c
  set I := ∫ x in (0 : ℝ)..1, (∑ j ∈ s, c j * x ^ lam j) ^ 2
  set P := ∏ j ∈ s.erase k, |(lam k : ℝ) - lam j| / (lam k + lam j + 1)
  have hP : (C * Real.exp (-(ε / 4 * lam k))) ^ 2 ≤ P ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hprod _ _ fun j hj ↦ hinj.ne (ne_of_mem_erase hj)) 2
  have hlin : (2 * lam k + 1 : ℝ) ≤ (1 + 4 / ε) * Real.exp (ε / 2 * lam k) := by
    have h := Real.add_one_le_exp (ε / 2 * lam k)
    calc (2 * lam k + 1 : ℝ) ≤ (1 + 4 / ε) * (ε / 2 * lam k + 1) := by
          have : (1 + 4 / ε) * (ε / 2 * lam k + 1) =
              (2 * lam k + 1) + (ε / 2 * lam k + 4 / ε) := by field_simp; ring
          have : 0 ≤ ε / 2 * lam k + 4 / ε := by positivity
          linarith
      _ ≤ _ := by gcongr
  have hexp : Real.exp (ε * lam k) * Real.exp (-(ε / 4 * lam k)) ^ 2 =
      Real.exp (ε / 2 * lam k) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hone : 1 ≤ (1 + 4 / ε) / C ^ 2 * Real.exp (ε * lam k) *
      ((2 * lam k + 1 : ℝ)⁻¹ * P ^ 2) := by
    calc (1 : ℝ) ≤ (1 + 4 / ε) * Real.exp (ε / 2 * lam k) * (2 * lam k + 1 : ℝ)⁻¹ := by
          rwa [← div_eq_mul_inv, one_le_div (by positivity)]
      _ = (1 + 4 / ε) / C ^ 2 * Real.exp (ε * lam k) *
          ((2 * lam k + 1 : ℝ)⁻¹ * (C * Real.exp (-(ε / 4 * lam k))) ^ 2) := by
          rw [← hexp]
          field_simp
      _ ≤ _ := by gcongr
  calc c k ^ 2 ≤ c k ^ 2 * _ := le_mul_of_one_le_right (sq_nonneg _) hone
    _ = (1 + 4 / ε) / C ^ 2 * Real.exp (ε * lam k) *
        (c k ^ 2 * ((2 * lam k + 1 : ℝ)⁻¹ * P ^ 2)) := by ring
    _ ≤ _ := by gcongr

/-! ### The Clarkson–Erdős theorem -/

/-- The values of a combination of powers in `C[0, 1]`. -/
private theorem linearCombination_pow_apply (c : ι →₀ ℝ) (x : Set.Icc (0 : ℝ) 1) :
    Finsupp.linearCombination ℝ (fun k ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ))) c x = ∑ k ∈ c.support, c k * (x : ℝ) ^ lam k := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- The bound for the coefficients of a combination of powers in terms of its norm in
`C[0, 1]`. -/
private theorem exists_abs_le_mul_exp_mul_norm (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (c : ι →₀ ℝ) (k : ι), |c k| ≤ C * Real.exp (ε * lam k) *
      ‖Finsupp.linearCombination ℝ (fun k ↦
        (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ))) c‖ := by
  obtain ⟨C, hC, h⟩ := exists_sq_le_mul_exp_mul_integral_sq_sum_pow hinj hsum
    (ε := 2 * ε) (by positivity)
  refine ⟨√C, by positivity, fun c k ↦ ?_⟩
  set p := Finsupp.linearCombination ℝ (fun k ↦
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))) c
    with hp
  by_cases hk : k ∈ c.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hk, abs_zero]
    positivity
  have hint : ∫ x in (0 : ℝ)..1, (∑ j ∈ c.support, c j * x ^ lam j) ^ 2 ≤ ‖p‖ ^ 2 := by
    calc _ ≤ ∫ _ in (0 : ℝ)..1, ‖p‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp) fun x hx ↦ ?_
          rw [← linearCombination_pow_apply c ⟨x, hx⟩, ← hp, ← sq_abs, ← Real.norm_eq_abs]
          gcongr
          exact p.norm_coe_le_norm _
      _ = ‖p‖ ^ 2 := by simp
  refine abs_le_of_sq_le_sq (((h _ c k hk).trans (mul_le_mul_of_nonneg_left hint
    (by positivity))).trans_eq ?_) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- The coefficients of a uniformly convergent sequence of combinations of the powers `x ^ λₖ`
converge. -/
private theorem exists_tendsto_coeff (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {c : ℕ → ι →₀ ℝ}
    (hc : CauchySeq fun n ↦ Finsupp.linearCombination ℝ (fun k ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ))) (c n)) (k : ι) :
    ∃ a, Tendsto (fun n ↦ c n k) atTop (𝓝 a) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_le_mul_exp_mul_norm hinj hsum one_pos
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun δ hδ ↦ ?_)
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hc (δ / (C * Real.exp (1 * lam k))) (by positivity)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h := hbound (c n - c n₀) k
  rw [map_sub, ← dist_eq_norm, sub_apply, ← Real.dist_eq] at h
  exact h.trans_lt ((lt_div_iff₀' (by positivity)).1 (hn₀ n hn))

/-- A uniform limit of combinations of the powers `x ^ λₖ` is the sum of a power series in these
powers on `[0, 1)`. -/
private theorem exists_hasSum_of_mem_topologicalClosure (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : f ∈ (Submodule.span ℝ (Set.range fun k ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure) :
    ∃ a : ι → ℝ, ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) < 1 →
      HasSum (fun k ↦ a k * (x : ℝ) ^ lam k) (f x) := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hf
  obtain ⟨p, hp, hpf⟩ := hf
  simp only [SetLike.mem_coe, ← Finsupp.range_linearCombination, LinearMap.mem_range] at hp
  choose c hc using hp
  obtain rfl : _ = p := funext hc
  choose a ha using exists_tendsto_coeff hinj hsum hpf.cauchySeq
  obtain ⟨B, hB⟩ := hpf.norm.bddAbove_range
  refine ⟨a, fun x hx ↦ ?_⟩
  -- Choose `ε` with `exp ε * x < 1`; then the coefficients are dominated by a geometric series.
  obtain ⟨ε, hεx, hε⟩ : ∃ ε : ℝ, Real.exp ε * x < 1 ∧ 0 < ε := by
    have : Tendsto (fun ε ↦ Real.exp ε * (x : ℝ)) (𝓝[>] 0) (𝓝 (Real.exp 0 * x)) :=
      ((Real.continuous_exp.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((this.eventually_lt_const (by simpa using hx)).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hbound⟩ := exists_abs_le_mul_exp_mul_norm hinj hsum hε
  have hx0 : (0 : ℝ) ≤ x := x.property.1
  have hgeom : Summable fun k ↦ C * B * (Real.exp ε * x) ^ lam k :=
    ((summable_geometric_of_lt_one (by positivity) hεx).comp_injective hinj).mul_left _
  have hdom : ∀ n k, ‖c n k * (x : ℝ) ^ lam k‖ ≤ C * B * (Real.exp ε * x) ^ lam k := by
    intro n k
    have h := (hbound (c n) k).trans
      (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self n)) (by positivity))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ C * Real.exp (ε * lam k) * B * (x : ℝ) ^ lam k := by gcongr
      _ = _ := by rw [mul_comm ε, Real.exp_natCast_mul, mul_pow]; ring
  have htends := tendsto_tsum_of_dominated_convergence hgeom
    (fun k ↦ (ha k).mul_const ((x : ℝ) ^ lam k)) (.of_forall hdom)
  have hval : ∀ n, ∑' k, c n k * (x : ℝ) ^ lam k = ∑ k ∈ (c n).support, c n k * (x : ℝ) ^ lam k :=
    fun n ↦ tsum_eq_sum fun k hk ↦ by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
  have heval := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hpf
  simp only [Function.comp_def, ContinuousMap.evalCLM_apply, linearCombination_pow_apply,
    ← hval] at heval
  rw [tendsto_nhds_unique heval htends]
  exact (hgeom.of_norm_bounded fun k ↦ le_of_tendsto ((ha k).mul_const _).norm
    (.of_forall (hdom · k))).hasSum

/-- A continuous function on `[0, 1]` which is the sum of a power series in the powers `x ^ λₖ` on
`[0, 1)` is a uniform limit of combinations of these powers. -/
private theorem mem_topologicalClosure_of_hasSum {f : C(Set.Icc (0 : ℝ) 1, ℝ)} {a : ι → ℝ}
    (ha : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) < 1 → HasSum (fun k ↦ a k * (x : ℝ) ^ lam k) (f x)) :
    f ∈ (Submodule.span ℝ (Set.range fun k ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure := by
  set v : ι → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦ ⟨fun x ↦ (x : ℝ) ^ lam k, by fun_prop⟩
  set S := (Submodule.span ℝ (Set.range v)).topologicalClosure
  -- The dilations `x ↦ f (θ x)`, as a continuous function of `θ ∈ [0, 1]`.
  set F : C(Set.Icc (0 : ℝ) 1, C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    ContinuousMap.curry ⟨fun q ↦ f (q.1 * q.2), by fun_prop⟩
  -- For `θ < 1` the power series of the dilation converges uniformly on `[0, 1]`.
  have hF : ∀ θ ∈ Set.Iio (1 : Set.Icc (0 : ℝ) 1), F θ ∈ S := by
    intro θ hθ
    have hθ0 : (0 : ℝ) ≤ θ := θ.property.1
    have hsummable : Summable fun k ↦ (a k * (θ : ℝ) ^ lam k) • v k := by
      refine (ha θ hθ).summable.abs.of_norm_bounded fun k ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _)
        ((ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_)
      rw [ContinuousMap.coe_mk, Real.norm_of_nonneg (pow_nonneg x.property.1 _)]
      exact pow_le_one₀ x.property.1 x.property.2
    have hsum : HasSum (fun k ↦ (a k * (θ : ℝ) ^ lam k) • v k) (F θ) := by
      convert hsummable.hasSum
      ext x
      have hθx : ((θ * x : Set.Icc (0 : ℝ) 1) : ℝ) < 1 :=
        (mul_le_of_le_one_right hθ0 x.property.2).trans_lt hθ
      refine (ha (θ * x) hθx).unique ?_
      convert (ContinuousMap.evalCLM ℝ x).hasSum hsummable.hasSum using 2 with k
      · simp [v, mul_pow, mul_assoc]
      · rw [ContinuousMap.evalCLM_apply]
    exact hsum.mem (Submodule.isClosed_topologicalClosure _) fun k ↦
      S.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
  have h1 : F 1 = f := by ext x; simp [F]
  rw [← h1]
  refine (Submodule.isClosed_topologicalClosure _).closure_subset_iff.2
    (Set.image_subset_iff.2 hF) (image_closure_subset_closure_image F.continuous ⟨1, ?_, rfl⟩)
  rw [closure_Iio' ⟨0, zero_lt_one⟩]
  exact Set.self_mem_Iic

/-- Summability of the reciprocals passes from a family of exponents to the set of its values. -/
private theorem summable_one_div_coe_range (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) :
    Summable fun n : Set.range lam ↦ 1 / ((n : ℕ) : ℝ) := by
  simpa only [Function.comp_def, Set.apply_rangeSplitting] using
    hsum.comp_injective (Set.rangeSplitting_injective lam)

/-- **The Clarkson–Erdős theorem.** Let `λₖ` be natural numbers with `∑ₖ 1/λₖ < ∞`. A function
`f ∈ C[0, 1]` lies in the uniform closure of the span of the powers `x ^ λₖ` if and only if it is
the sum of a power series `∑ₖ aₖ x ^ λₖ` at every `x ∈ [0, 1)`. -/
theorem mem_topologicalClosure_span_pow_iff (hsum : Summable fun k ↦ 1 / (lam k : ℝ))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    f ∈ (Submodule.span ℝ (Set.range fun k ↦
        (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure ↔
      ∃ a : ι → ℝ, ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) < 1 →
        HasSum (fun k ↦ a k * (x : ℝ) ^ lam k) (f x) := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, ha⟩ ↦ mem_topologicalClosure_of_hasSum ha⟩
  -- The closed span depends only on the set of the exponents.
  rw [Set.range_comp' (fun n : ℕ ↦ (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n, by fun_prop⟩ :
    C(Set.Icc (0 : ℝ) 1, ℝ))) lam, Set.image_eq_range] at hf
  obtain ⟨a, ha⟩ := exists_hasSum_of_mem_topologicalClosure Subtype.val_injective
    (summable_one_div_coe_range hsum) hf
  -- Put each coefficient at one chosen index with the given exponent.
  have hr := Set.rangeSplitting_injective lam
  refine ⟨Function.extend (Set.rangeSplitting lam) a 0, fun x hx ↦ (hr.hasSum_iff ?_).1 ?_⟩
  · intro k hk
    rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_mul]
  · simpa only [Function.comp_def, hr.extend_apply, Set.apply_rangeSplitting] using ha x hx

/-- A power whose exponent is not among the `λₖ` is not a uniform limit of combinations of the
powers `x ^ λₖ`. -/
private theorem pow_notMem_topologicalClosure (hinj : Function.Injective lam)
    (hsum : Summable fun k ↦ 1 / (lam k : ℝ)) {m : ℕ} (hm : m ∉ Set.range lam) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∉
      (Submodule.span ℝ (Set.range fun k ↦
        (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure := by
  intro hmem
  -- Add `m` to the exponents; the coefficient of `x ^ m` in `x ^ m - ∑ₖ cₖ x ^ λₖ` is `1`.
  have hinj' : Function.Injective fun o : Option ι ↦ o.elim m lam :=
    Option.injective_iff.2 ⟨hinj, fun ⟨k, hk⟩ ↦ hm ⟨k, hk⟩⟩
  have hsum' : Summable fun o : Option ι ↦ 1 / ((o.elim m lam : ℕ) : ℝ) :=
    (Equiv.optionEquivSumPUnit.{0} ι).symm.summable_iff.1 (Summable.sum _ hsum .of_finite)
  obtain ⟨C, hC, hbound⟩ := exists_abs_le_mul_exp_mul_norm hinj' hsum' one_pos
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨p, hp, hdist⟩ := hmem (C * Real.exp (1 * m))⁻¹ (by positivity)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  have h := hbound (Finsupp.single none 1 - c.embDomain .some) none
  rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_embDomain,
    sub_apply, Finsupp.single_eq_same, Finsupp.embDomain_of_notMem_range _ _ _ (by simp),
    sub_zero, abs_one] at h
  rw [dist_eq_norm, inv_eq_one_div, lt_div_iff₀' (by positivity)] at hdist
  exact h.not_gt hdist

/-- Let `λₖ` be natural numbers with `∑ₖ 1/λₖ < ∞`. The power `x ^ m` lies in the uniform closure on
`[0, 1]` of the span of the powers `x ^ λₖ` if and only if `m` is one of the `λₖ`. -/
theorem pow_mem_topologicalClosure_span_pow_iff (hsum : Summable fun k ↦ 1 / (lam k : ℝ))
    (m : ℕ) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
      (Submodule.span ℝ (Set.range fun k ↦
        (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k, by fun_prop⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure ↔ m ∈ Set.range lam := by
  refine ⟨fun hmem ↦ by_contra fun hm ↦ ?_, ?_⟩
  · rw [Set.range_comp' (fun n : ℕ ↦ (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n, by fun_prop⟩ :
      C(Set.Icc (0 : ℝ) 1, ℝ))) lam, Set.image_eq_range] at hmem
    exact pow_notMem_topologicalClosure Subtype.val_injective (summable_one_div_coe_range hsum)
      (by rwa [Subtype.range_coe]) hmem
  · rintro ⟨k, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The square `x ^ 2` is not a uniform limit on `[0, 1]` of combinations of the powers
`x ^ (k ^ 2)`. -/
example : (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ 2, by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∉
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ k ^ 2, by fun_prop⟩ :
        C(Set.Icc (0 : ℝ) 1, ℝ)))).topologicalClosure := by
  rw [pow_mem_topologicalClosure_span_pow_iff (by simp)]
  rintro ⟨k, hk⟩
  have : k < 2 := by nlinarith
  interval_cases k <;> simp at hk

end TauCeti
