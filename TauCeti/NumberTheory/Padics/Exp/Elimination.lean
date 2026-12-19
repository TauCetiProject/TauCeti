/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Exp.Disc
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# Eliminating a logarithm in Yu's auxiliary function

Write `x j = log (α j)` and distinguish the index `none`. Replacing the frequency
`∑ j, λ j * x j` by `∑ j, (λ (some j) - b (some j) / b none * λ none) * x (some j)`
changes it by `λ none / b none * ∑ j, b j * x j`. On the open p-adic exponential disc,
the exponential preserves this error exactly. For integral exponents and an integral argument,
the error is therefore at most `‖∏ j, α j ^ b j - 1‖ / ‖b none‖`.

The finite-sum estimate allows arbitrary coefficients bounded by `C`, including coefficients
containing the binomial-polynomial factors and roots of unity in Yu's auxiliary functions.
There is no cardinality factor in this estimate. It supplies the exponential comparison in
Yu's Lemma 2.2; bounds on the polynomial factors are separate inputs.

In Yu's setting `α j = β j ^ N ζ ^ r j` for a root of unity `ζ` that moves `β j ^ N` into the
exponential disc. Then `‖∏ j, α j ^ b j - 1‖ ≤ ‖Θ‖` for `Θ = ∏ j, β j ^ b j - 1`
(`Finset.norm_prod_pow_mul_pow_zpow_sub_one_le`): if `Θ` is in that disc, then so is the root of
unity `ζ ^ (∑ j, r j b j)`, which is therefore `1`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113,
  §2.4, Lemma 2.2.
-/

public section

open Finset NormedSpace

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- **Removing Yu's roots of unity.** Let `ζ` be a root of unity such that the numbers
`β j ^ N ζ ^ r j` lie in the exponential disc about `1`. Then
`‖∏ j, (β j ^ N ζ ^ r j) ^ b j - 1‖ ≤ ‖∏ j, β j ^ b j - 1‖`. When the right side is smaller than
the exponential radius, the root of unity `ζ ^ (∑ j, r j b j)` lies in the exponential disc, so it
is `1`; otherwise the left side is already smaller than that radius. -/
theorem _root_.Finset.norm_prod_pow_mul_pow_zpow_sub_one_le {ι : Type*} (s : Finset ι)
    {β : ι → K} {ζ : K} (hζ : IsOfFinOrder ζ) (N : ℕ) (r : ι → ℕ) (b : ι → ℤ)
    (hα : ∀ j ∈ s, ‖β j ^ N * ζ ^ r j - 1‖ < amiceRadius p 0) :
    ‖∏ j ∈ s, (β j ^ N * ζ ^ r j) ^ b j - 1‖ ≤ ‖∏ j ∈ s, β j ^ b j - 1‖ := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hr := amiceRadius_lt_one (p := p) 0
  have hone {a : K} (ha : ‖a - 1‖ < amiceRadius p 0) : ‖a‖ = 1 :=
    norm_eq_one_of_norm_one_sub_lt_one (by rw [norm_sub_rev]; exact ha.trans hr)
  set u := ∏ j ∈ s, β j ^ b j
  set ω := ∏ j ∈ s, (ζ ^ r j) ^ b j
  have hsplit : ∏ j ∈ s, (β j ^ N * ζ ^ r j) ^ b j = u ^ N * ω := by
    simp only [u, ω, mul_zpow, prod_mul_distrib, ← prod_pow]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hprod : ‖u ^ N * ω - 1‖ < amiceRadius p 0 := by
    rw [← hsplit]
    exact norm_prod_sub_one_lt s _ (amiceRadius_pos 0) hr.le fun j hj ↦
      (norm_zpow_sub_one_le_norm_sub_one (hone (hα j hj)) _).trans_lt (hα j hj)
  rw [hsplit]
  rcases le_or_gt (amiceRadius p 0) ‖u - 1‖ with hΘ | hΘ
  · exact hprod.le.trans hΘ
  have hu := hone hΘ
  have huN : ‖u ^ N - 1‖ < amiceRadius p 0 :=
    (norm_pow_sub_one_le_norm_sub_one hu.le N).trans_lt hΘ
  have hω : ‖ω - 1‖ < amiceRadius p 0 := by
    have hfac : u ^ N * ω - 1 - (u ^ N - 1) = u ^ N * (ω - 1) := by ring
    have hnorm : ‖ω - 1‖ = ‖(u ^ N * ω - 1) - (u ^ N - 1)‖ := by
      rw [hfac, norm_mul, norm_pow, hu, one_pow, one_mul]
    rw [hnorm]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt hprod huN)
  have hp : p.Prime := Fact.out
  have hωfin : IsOfFinOrder ω := by
    obtain ⟨G, hG, hζG⟩ := hζ.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨G, hG, ?_⟩
    rw [← prod_pow]
    refine prod_eq_one fun j _ ↦ ?_
    calc
      ((ζ ^ r j) ^ b j) ^ G = ((ζ ^ r j) ^ G) ^ b j := by
        simpa only [zpow_natCast] using zpow_comm (ζ ^ r j) (b j) (G : ℤ)
      _ = 1 := by rw [pow_right_comm, hζG, one_pow, one_zpow]
  have hω1 : ω = 1 := by
    refine hωfin.eq_one_of_norm_sub_one_pow_lt hp
      (norm_natCast_p (p := p) (K := K) ▸
        inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) ?_
    rw [norm_natCast_p (p := p), ← amiceRadius_zero_pow_sub_one]
    exact pow_lt_pow_left₀ hω (norm_nonneg _) (by have := hp.two_le; omega)
  rw [hω1, mul_one]
  exact norm_pow_sub_one_le_norm_sub_one hu.le N

variable [CompleteSpace K] {ι : Type u} [Fintype ι]

/-- **Exact error from eliminating the distinguished frequency.** Suppose `x j` are in the
open p-adic exponential disc, `‖b (some j)‖ ≤ ‖b none‖ ≠ 0`, the exponents `l j` are integers,
and `‖y‖ ≤ 1`. The two exponentials differ in norm by exactly
`‖y‖ * ‖l none‖ / ‖b none‖ * ‖∑ j, b j * x j‖`. The integral-ratio condition ensures that the
reduced frequency is still in the exponential disc, including at `p = 2`. -/
theorem norm_exp_sub_exp_eliminate {x b : Option ι → K}
    (hx : ∀ j, ‖x j‖ < amiceRadius p 0) (hb : b none ≠ 0)
    (hb_le : ∀ j : ι, ‖b (some j)‖ ≤ ‖b none‖) (l : Option ι → ℤ)
    {y : K} (hy : ‖y‖ ≤ 1) :
    ‖exp (y * ∑ j, (l j : K) * x j) -
        exp (y * ∑ j : ι, ((l (some j) : K) - b (some j) / b none * (l none : K)) *
          x (some j))‖ =
      ‖y‖ * ‖(l none : K)‖ / ‖b none‖ * ‖∑ j, b j * x j‖ := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hsmall {κ : Type u} (s : Finset κ) (f : κ → K)
      (hf : ∀ j ∈ s, ‖f j‖ < amiceRadius p 0) : ‖y * ∑ j ∈ s, f j‖ < amiceRadius p 0 := by
    calc
      ‖y * ∑ j ∈ s, f j‖ ≤ ‖∑ j ∈ s, f j‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hy
      _ < amiceRadius p 0 := mem_ball_zero_iff.mp <| (IsUltrametricDist.ball_openAddSubgroup K
      (amiceRadius_pos 0)).sum_mem fun j hj ↦ mem_ball_zero_iff.mpr (hf j hj)
  have hleft := hsmall univ (fun j : Option ι ↦ (l j : K) * x j) fun j _ ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one K _)).trans_lt (hx j)
  have hright := hsmall univ
    (fun j : ι ↦ ((l (some j) : K) - b (some j) / b none * (l none : K)) * x (some j))
    fun j _ ↦ by
      refine lt_of_le_of_lt ?_ (hx (some j))
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le
        (IsUltrametricDist.norm_intCast_le_one K _) ?_)
      rw [norm_mul, norm_div]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (norm_pos_iff.mpr hb)).mpr (hb_le j))).trans
          (IsUltrametricDist.norm_intCast_le_one K _)
  rw [norm_exp_sub_exp_of_norm_lt hleft hright, ← mul_sub]
  have hdiff : (∑ j, (l j : K) * x j) -
      (∑ j : ι, ((l (some j) : K) - b (some j) / b none * (l none : K)) * x (some j)) =
      (l none : K) / b none * ∑ j, b j * x j := by
    rw [Fintype.sum_option, Fintype.sum_option, mul_add, mul_sum, add_sub_assoc, ← sum_sub_distrib]
    have hterm (j : ι) : (l (some j) : K) * x (some j) -
        ((l (some j) : K) - b (some j) / b none * (l none : K)) * x (some j) =
        (l none : K) / b none * (b (some j) * x (some j)) := by ring
    simp_rw [hterm]
    field_simp [hb]
  rw [hdiff, norm_mul, norm_mul, norm_div]
  ring

/-- **Yu's exponential comparison.** For units `α j` in the exponential disc about `1`,
replacing `log (α none)` using the integer relation `b` changes each exponential monomial by
at most `‖∏ j, α j ^ b j - 1‖ / ‖b none‖`. The distinguished coefficient has maximal p-adic norm.
The argument `y` may be any element of the closed unit ball. -/
theorem norm_exp_sub_exp_eliminate_log_le {α : Option ι → K}
    (hα : ∀ j, ‖α j - 1‖ < amiceRadius p 0) (b : Option ι → ℤ)
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (l : Option ι → ℤ) {y : K} (hy : ‖y‖ ≤ 1) :
    ‖exp (y * ∑ j, (l j : K) * log (α j)) -
        exp (y * ∑ j : ι, ((l (some j) : K) - (b (some j) : K) / (b none : K) *
          (l none : K)) * log (α (some j)))‖ ≤
      ‖∏ j, α j ^ b j - 1‖ / ‖(b none : K)‖ := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hx (j) : ‖log (α j)‖ < amiceRadius p 0 :=
    (norm_log_of_norm_sub_one_lt (hα j)).trans_lt (hα j)
  have hsum : ‖∑ j, (b j : K) * log (α j)‖ < amiceRadius p 0 := by
    simpa using (norm_sum_intCast_mul_log_lt (s := univ)
      (amiceRadius_pos (p := p) 0) le_rfl (fun j _ ↦ hα j) b)
  have herr : ‖∑ j, (b j : K) * log (α j)‖ = ‖∏ j, α j ^ b j - 1‖ := by
    rw [← univ.exp_sum_intCast_mul_log (fun j _ ↦ hα j) b,
      norm_exp_sub_one_of_norm_lt hsum]
  rw [norm_exp_sub_exp_eliminate (b := fun j ↦ (b j : K)) hx hb hb_le l hy, herr]
  calc
    _ ≤ 1 / ‖(b none : K)‖ * ‖∏ j, α j ^ b j - 1‖ := by
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans
        (IsUltrametricDist.norm_intCast_le_one K _)
    _ = _ := by ring

/-- **Finite-sum comparison for Yu's auxiliary functions.** If the coefficients have norms
at most `C ≥ 0`, eliminating the distinguished logarithm changes the auxiliary value by at most
`C * ‖∏ j, α j ^ b j - 1‖ / ‖b none‖`. The coefficients can depend on the argument and on a
chosen derivative order: this estimate applies after fixing those parameters. -/
theorem _root_.Finset.norm_sum_mul_exp_sub_sum_mul_exp_eliminate_log_le
    {κ : Type*} (s : Finset κ)
    {α : Option ι → K} (hα : ∀ j, ‖α j - 1‖ < amiceRadius p 0) (b : Option ι → ℤ)
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (l : κ → Option ι → ℤ) {c : κ → K} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k ∈ s, ‖c k‖ ≤ C) {y : K} (hy : ‖y‖ ≤ 1) :
    ‖(∑ k ∈ s, c k * exp (y * ∑ j, (l k j : K) * log (α j))) -
        ∑ k ∈ s, c k * exp (y * ∑ j : ι, ((l k (some j) : K) -
          (b (some j) : K) / (b none : K) * (l k none : K)) * log (α (some j)))‖ ≤
      C * ‖∏ j, α j ^ b j - 1‖ / ‖(b none : K)‖ := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  rw [← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ C * (‖∏ j, α j ^ b j - 1‖ / ‖(b none : K)‖) :=
      mul_le_mul (hc k hk) (norm_exp_sub_exp_eliminate_log_le hα b hb hb_le (l k) hy)
        (norm_nonneg _) hC
    _ = _ := by ring

end TauCeti
