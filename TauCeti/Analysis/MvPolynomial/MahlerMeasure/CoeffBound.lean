/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Analysis.MvPolynomial.MahlerMeasure.ChangeOfVariables
import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Jensen
import TauCeti.Analysis.MvPolynomial.MahlerMeasure.Landau

/-!
# Coefficients and length of a polynomial in terms of its Mahler measure

Let `P ∈ ℂ[xᵢ : i ∈ σ]`, `σ` finite, have degree `dᵢ` in `xᵢ`, and let `L(P)` be its length, the sum
of the absolute values of its coefficients. The coefficient of `x^ν` is at most
`∏ᵢ (dᵢ choose νᵢ) M(P)` in absolute value, and `M(P) ≤ L(P) ≤ 2^(∑ᵢ dᵢ) M(P)`. The polynomial
`∏ᵢ (1 + xᵢ)^(dᵢ)`, of Mahler measure `1`, shows that the two upper bounds are sharp.

The coefficient bound is proved by induction on the number of variables: singling out one variable
`x`, each coefficient of a power of `x` is a polynomial `P_j` in the other variables, and
`M(P_j) ≤ (d choose j) M(P)`, `d` the degree of `P` in `x`
(`MvPolynomial.mahlerMeasure_coeff_optionEquivLeft_le`).

## Main results

* `MvPolynomial.mahlerMeasure_coeff_optionEquivLeft_le`: the bound for the coefficients of `P` as a
  polynomial in one of its variables.
* `MvPolynomial.norm_coeff_le_prod_choose_mul_mahlerMeasure`: the bound for the coefficients.
* `MvPolynomial.mahlerMeasure_le_sum_norm_coeff_le`: the comparison with the length.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, Proposition 3.2 and its proof, p. 32.
-/

public section

open Finset

namespace MvPolynomial

/-- For `P ∈ ℂ[x_none, xᵢ : i ∈ τ]` of degree `d` in `x_none`, the coefficient of `x_none ^ j` in
`P`, a polynomial in the other variables, has Mahler measure at most `(d choose j) M(P)`. -/
theorem mahlerMeasure_coeff_optionEquivLeft_le {τ : Type*} [Fintype τ]
    (P : MvPolynomial (Option τ) ℂ) (j : ℕ) :
    mahlerMeasure ((optionEquivLeft ℂ τ P).coeff j) ≤
      (P.degreeOf none).choose j * mahlerMeasure P := by
  rcases eq_or_ne ((optionEquivLeft ℂ τ P).coeff j) 0 with h0 | h0
  · rw [h0, mahlerMeasure_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mahlerMeasure_nonneg P)
  have hP : P ≠ 0 := fun h ↦ h0 (by rw [h, map_zero, Polynomial.coeff_zero])
  have hchoose : 0 < (P.degreeOf none).choose j := Nat.choose_pos <| by
    rw [← natDegree_optionEquivLeft]
    exact Polynomial.le_natDegree_of_ne_zero h0
  rw [mahlerMeasure_of_ne_zero h0, mahlerMeasure_of_ne_zero hP,
    ← Real.exp_log (Nat.cast_pos.2 hchoose : (0 : ℝ) < _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (logMahlerMeasure_coeff_optionEquivLeft_le h0)

variable {σ : Type*} [Fintype σ]

/-- **Coefficient bound** (Brunault–Zudilin, proof of Proposition 3.2, p. 32): the coefficient of
`x^ν` in `P` is at most `∏ᵢ (dᵢ choose νᵢ) · M(P)` in absolute value, `dᵢ` the degree of `P` in
`xᵢ`. -/
theorem norm_coeff_le_prod_choose_mul_mahlerMeasure (P : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) :
    ‖P.coeff ν‖ ≤ (∏ i, ((P.degreeOf i).choose (ν i) : ℝ)) * mahlerMeasure P := by
  revert P ν
  refine Fintype.induction_empty_option (P := fun σ _ ↦ ∀ (P : MvPolynomial σ ℂ) (ν : σ →₀ ℕ),
    ‖P.coeff ν‖ ≤ (∏ i, ((P.degreeOf i).choose (ν i) : ℝ)) * mahlerMeasure P) ?_ ?_ ?_ σ
  · -- A bijective renaming of the variables changes neither side.
    intro α β _ e ih P ν
    let := Fintype.ofEquiv β e.symm
    have h := ih (rename e.symm P) (ν.mapDomain e.symm)
    rw [coeff_rename_mapDomain _ e.symm.injective, mahlerMeasure_rename e.symm.injective] at h
    refine h.trans_eq (congrArg (· * mahlerMeasure P) (Fintype.prod_equiv e _ _ fun i ↦ ?_))
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    rw [degreeOf_rename_of_injective e.symm.injective, Finsupp.mapDomain_equiv_apply,
      Equiv.symm_symm, e.apply_symm_apply]
  · -- With no variables, `P` is a constant.
    intro P ν
    rw [P.eq_C_of_isEmpty, mahlerMeasure_C, univ_eq_empty, prod_empty, one_mul,
      Subsingleton.elim ν 0, coeff_zero_C]
  · -- With the variables `Option α`, apply the hypothesis to the coefficient of `x_none ^ ν_none`.
    intro α _ ih P ν
    set Q := (optionEquivLeft ℂ α P).coeff (ν none)
    calc ‖P.coeff ν‖ = ‖Q.coeff ν.some‖ := by rw [optionEquivLeft_coeff_some_coeff_none]
      _ ≤ (∏ i, ((Q.degreeOf i).choose (ν.some i) : ℝ)) * mahlerMeasure Q := ih Q ν.some
      _ ≤ (∏ i, ((P.degreeOf (some i)).choose (ν (some i)) : ℝ)) *
            ((P.degreeOf none).choose (ν none) * mahlerMeasure P) := by
          gcongr with i
          · exact mahlerMeasure_nonneg Q
          · rw [Finsupp.some_apply]
            exact Nat.choose_le_choose _ (degreeOf_coeff_optionEquivLeft_le P _ i)
          · exact mahlerMeasure_coeff_optionEquivLeft_le P _
      _ = _ := by rw [Fintype.prod_option]; ring

/-- The binomial factors of the coefficient bound sum to at most `2 ^ (∑ᵢ dᵢ)` over the support. -/
private theorem sum_support_prod_choose_le {R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    ∑ ν ∈ P.support, ∏ i, (P.degreeOf i).choose (ν i) ≤ 2 ^ ∑ i, P.degreeOf i := by
  classical
  calc ∑ ν ∈ P.support, ∏ i, (P.degreeOf i).choose (ν i)
      = ∑ f ∈ P.support.image fun ν : σ →₀ ℕ ↦ (ν : σ → ℕ), ∏ i, (P.degreeOf i).choose (f i) := by
        rw [sum_image DFunLike.coe_injective.injOn]
    _ ≤ ∑ f ∈ Fintype.piFinset fun i ↦ range (P.degreeOf i + 1),
          ∏ i, (P.degreeOf i).choose (f i) := by
        refine sum_le_sum_of_subset (image_subset_iff.2 fun ν hν ↦
          Fintype.mem_piFinset.2 fun i ↦ ?_)
        exact mem_range_succ_iff.2 (degreeOf_le_iff.1 le_rfl ν hν)
    _ = 2 ^ ∑ i, P.degreeOf i := by
        rw [← prod_univ_sum, ← prod_pow_eq_pow_sum]
        exact prod_congr rfl fun i _ ↦ Nat.sum_range_choose _

/-- **Mahler's comparison with the length** (Brunault–Zudilin, Proposition 3.2, p. 32):
`M(P) ≤ L(P) ≤ 2^(∑ᵢ dᵢ) M(P)`, `L(P)` the sum of the absolute values of the coefficients and `dᵢ`
the degree of `P` in `xᵢ`. -/
theorem mahlerMeasure_le_sum_norm_coeff_le (P : MvPolynomial σ ℂ) :
    mahlerMeasure P ≤ ∑ ν ∈ P.support, ‖P.coeff ν‖ ∧
      ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ 2 ^ (∑ i, P.degreeOf i) * mahlerMeasure P := by
  refine ⟨(mahlerMeasure_le_sqrt_sum_sq_norm_coeff P).trans <| Real.sqrt_le_iff.2
    ⟨sum_nonneg fun _ _ ↦ norm_nonneg _, sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩, ?_⟩
  calc ∑ ν ∈ P.support, ‖P.coeff ν‖
      ≤ ∑ ν ∈ P.support, (∏ i, ((P.degreeOf i).choose (ν i) : ℝ)) * mahlerMeasure P :=
        sum_le_sum fun ν _ ↦ norm_coeff_le_prod_choose_mul_mahlerMeasure P ν
    _ ≤ 2 ^ (∑ i, P.degreeOf i) * mahlerMeasure P := by
        rw [← sum_mul]
        gcongr
        · exact mahlerMeasure_nonneg P
        · exact_mod_cast sum_support_prod_choose_le P

end MvPolynomial
