/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
public import TauCeti.LinearAlgebra.Submodule.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

/-!
# The finite quadratic intersection law

Fix a maximal isotropic subspace `W` in a weakly metabolic quadratic space of dimension
`2n` over a field of order `q`. For a uniformly chosen maximal isotropic subspace `Z`,
`IsWeaklyMetabolic.intersectionWeight_eq_prod` computes the probability that
`dim (Z ∩ W) = d`. The last product tends to one for fixed `d` as `n` grows, leaving
the factors of the Poonen–Rains distribution.

We extract coefficients from `IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod` using
Cauchy's finite binomial theorem at parameter `q⁻¹`.

## Reference

Bjorn Poonen and Eric Rains, *Random maximal isotropic subspaces and Selmer groups*,
[arXiv:1009.0287v2](https://arxiv.org/abs/1009.0287v2), Proposition 2.6(e).
-/

public noncomputable section

open Finset Module Polynomial TauCeti

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The fraction of maximal isotropic subspaces whose intersection with `W` has `finrank` `d`.
Infinite-dimensional intersections contribute at `d = 0`.
For finite-dimensional spaces this gives a probability law when the sample space is finite
and nonempty. The ratio is zero for an empty or infinite sample space. -/
def intersectionWeight (Q : QuadraticForm K V) (W : Submodule K V) (d : ℕ) : ℝ :=
  (Nat.card {Z : Q.maxIsotropicSubspaces // finrank K ↥(Z.val ⊓ W) = d} : ℝ) /
    Nat.card Q.maxIsotropicSubspaces

theorem intersectionWeight_def (Q : QuadraticForm K V) (W : Submodule K V) (d : ℕ) :
    Q.intersectionWeight W d =
      (Nat.card {Z : Q.maxIsotropicSubspaces // finrank K ↥(Z.val ⊓ W) = d} : ℝ) /
        Nat.card Q.maxIsotropicSubspaces := (rfl)

variable {Q : QuadraticForm K V} {W : Submodule K V} {n d : ℕ}

/-- Each intersection weight is nonnegative. -/
theorem intersectionWeight_nonneg : 0 ≤ Q.intersectionWeight W d := by
  rw [intersectionWeight_def]
  positivity

/-- Each intersection weight is at most one, even when the denominator vanishes. -/
theorem intersectionWeight_le_one : Q.intersectionWeight W d ≤ 1 := by
  rw [intersectionWeight_def]
  by_cases h : Nat.card Q.maxIsotropicSubspaces = 0
  · simp [h]
  have := Nat.finite_of_card_ne_zero h
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finite.card_subtype_le _)) (by positivity)

/-- An intersection with a finite-dimensional subspace cannot exceed its dimension. -/
@[simp] theorem intersectionWeight_eq_zero_of_lt [FiniteDimensional K W] (hd : finrank K W < d) :
    Q.intersectionWeight W d = 0 := by
  have : IsEmpty {Z : Q.maxIsotropicSubspaces // finrank K ↥(Z.val ⊓ W) = d} :=
    ⟨fun Z ↦ hd.not_ge (Z.property ▸ Submodule.finrank_mono inf_le_right)⟩
  simp [intersectionWeight_def]

/-- For a nonempty finite sample space, the masses sum to one up to the dimension of
`W`. Neither nondegeneracy of the form nor isotropy of `W` is necessary. -/
theorem sum_intersectionWeight [Finite Q.maxIsotropicSubspaces] [FiniteDimensional K W]
    (h : Q.maxIsotropicSubspaces.Nonempty) :
    ∑ d ∈ range (finrank K W + 1), Q.intersectionWeight W d = 1 := by
  classical
  have := Fintype.ofFinite Q.maxIsotropicSubspaces
  have := h.to_subtype
  have hcard := card_eq_sum_card_fiberwise
    (s := univ) (t := range (finrank K W + 1))
    (f := fun Z : Q.maxIsotropicSubspaces ↦ finrank K ↥(Z.val ⊓ W))
    (fun _ _ ↦ mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono inf_le_right)))
  simp only [intersectionWeight_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← sum_div, ← Nat.cast_sum, ← hcard, card_univ]
  exact div_self (by positivity)

/-- Full intersection with a finite-dimensional maximal isotropic subspace occurs
precisely when that subspace itself is chosen. -/
theorem IsMaxIsotropic.intersectionWeight_finrank [FiniteDimensional K W]
    (hW : Q.IsMaxIsotropic W) :
    Q.intersectionWeight W (finrank K W) = (Q.maxIsotropicSubspaces.ncard : ℝ)⁻¹ := by
  have hcard : Nat.card {Z : Q.maxIsotropicSubspaces //
      finrank K ↥(Z.val ⊓ W) = finrank K W} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr
      ⟨⟨⟨W, mem_maxIsotropicSubspaces.mpr hW⟩,
        congrArg (fun U : Submodule K V ↦ finrank K U) (inf_idem W)⟩, fun Z ↦ ?_⟩
    have hZW := Submodule.eq_of_le_of_finrank_eq inf_le_right Z.property
    have hZ := mem_maxIsotropicSubspaces.mp Z.val.property
    exact Subtype.ext (Subtype.ext
      (hW.eq_of_le hZ.orthogonal_polarBilin_eq (inf_eq_right.mp hZW)).symm)
  rw [intersectionWeight_def, hcard, Nat.cast_one, one_div, Nat.card_coe_set_eq]

variable [Finite K] [FiniteDimensional K V]

private theorem IsWeaklyMetabolic.intersectionWeight_eq_gaussianBinomial
    (hQ : Q.IsWeaklyMetabolic) (hV : finrank K V = 2 * n) (hW : Q.IsMaxIsotropic W)
    (hd : d ≤ n) :
    Q.intersectionWeight W d =
      (∏ i ∈ range n, (1 + (Nat.card K : ℝ)⁻¹ ^ i)⁻¹) *
        ((Nat.card K : ℝ)⁻¹ ^ d.choose 2 * gaussianBinomial (Nat.card K : ℝ)⁻¹ n d) := by
  classical
  have := Fintype.ofFinite Q.maxIsotropicSubspaces
  let q : ℝ := Nat.card K
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have factor (i : ℕ) : (X + (Nat.card K : ℝ[X]) ^ i) =
      C (q ^ i) * (1 + C q⁻¹ ^ i * X) := by
    have hcancel : C (q ^ i) * C q⁻¹ ^ i = (1 : ℝ[X]) := by
      rw [← map_pow, ← map_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero i hq), map_one]
    rw [mul_add, mul_one, ← mul_assoc, hcancel, one_mul, add_comm]
    simp [q]
  have h := hQ.finsum_pow_finrank_inf_eq_prod hV hW (X : ℝ[X])
  simp_rw [factor] at h
  rw [finsum_eq_sum_of_fintype, prod_mul_distrib, ← map_prod,
    prod_one_add_pow_mul_eq_sum_gaussianBinomial] at h
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff d) h
  simp only [finsetSum_coeff, coeff_X_pow, coeff_C_mul, ← map_gaussianBinomial,
    ← map_pow, ← map_mul] at hc
  rw [sum_boole, sum_mul_boole, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hd))] at hc
  rw [intersectionWeight_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_coe_set_eq, hQ.ncard_maxIsotropicSubspaces hV]
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  simp_rw [@eq_comm ℕ d] at hc
  rw [hc, mul_div_right_comm, ← prod_div_distrib]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [inv_pow, ← inv_div, add_div, div_self (pow_ne_zero i hq), one_div]

private theorem weighted_gaussianBinomial_inv_eq_prod {q : ℝ} (hq : 1 < q) (hd : d ≤ n) :
    q⁻¹ ^ d.choose 2 * gaussianBinomial q⁻¹ n d =
      (∏ i ∈ range d, q / (q ^ (i + 1) - 1)) * ∏ i ∈ range d, (1 - q ^ i / q ^ n) := by
  have hpos : 0 < q := zero_lt_one.trans hq
  have hne (i : ℕ) : q⁻¹ ^ (i + 1) ≠ 1 :=
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (Nat.succ_ne_zero i)).ne
  -- Reverse the numerator to pair the factor at n - i with the denominator at i + 1.
  rw [gaussianBinomial_eq_prod_div hd (fun i _ ↦ hne i), prod_div_distrib,
    ← prod_range_add_sub_eq (fun j ↦ 1 - q⁻¹ ^ j), Nat.sub_add_cancel hd]
  -- Distribute the triangular power across the d factors.
  rw [Nat.choose_two_right, ← sum_range_id, ← prod_pow_eq_pow_sum,
    ← prod_div_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hden : q ^ (i + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
  simp only [inv_pow, pow_sub₀ q hpos.ne' (hi'.le.trans hd)]
  field_simp
  ring

/-- **Finite intersection law.** In dimension `2n` over a field of order `q`, the probability
of intersection dimension `d` is the product of the mass at zero, the first `d`
Poonen–Rains ratios, and a finite-size correction that vanishes for `n < d`. -/
theorem IsWeaklyMetabolic.intersectionWeight_eq_prod (hQ : Q.IsWeaklyMetabolic)
    (hV : finrank K V = 2 * n) (hW : Q.IsMaxIsotropic W) :
    Q.intersectionWeight W d =
      (∏ i ∈ range n, (1 + (Nat.card K : ℝ)⁻¹ ^ i)⁻¹) *
      (∏ i ∈ range d, (Nat.card K : ℝ) / ((Nat.card K : ℝ) ^ (i + 1) - 1)) *
      ∏ i ∈ range d, (1 - (Nat.card K : ℝ) ^ i / (Nat.card K : ℝ) ^ n) := by
  have hq : 1 < (Nat.card K : ℝ) := Nat.one_lt_cast.mpr Finite.one_lt_card
  by_cases hd : d ≤ n
  · rw [hQ.intersectionWeight_eq_gaussianBinomial hV hW hd,
      weighted_gaussianBinomial_inv_eq_prod hq hd, mul_assoc]
  have hlt : n < d := lt_of_not_ge hd
  rw [intersectionWeight_eq_zero_of_lt (by rwa [hQ.finrank_eq hV hW])]
  symm
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_range.mpr hlt)
    (by rw [div_self (pow_ne_zero n (zero_lt_one.trans hq).ne'), sub_self])

end QuadraticMap
