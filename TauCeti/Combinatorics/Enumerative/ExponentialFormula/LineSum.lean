/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Balanced
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Permutations
public import TauCeti.Combinatorics.Enumerative.IrreducibleLineSumCount
public import TauCeti.Combinatorics.Enumerative.MagicSquare
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Combinatorics.Enumerative.LineSumDecomposition
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The exponential formula for matrices with constant line sums

Let `r ≠ 0`. An `n × n` matrix of natural numbers with all row and column sums equal to `r` is built
from irreducible square matrices with the same line sum, its irreducible components. In terms of the
series `∑ aₙ Xⁿ / n!²` (`TauCeti.powFactorialEGF 2`) this says that the generating function of all
these matrices is the exponential of that of the irreducible ones, also when every irreducible
component of size `m` carries a weight `t m`.

The irreducible components of a matrix `A` are given here by the parts of `A.supportPartition`, a
partition of the rows and columns together (`Matrix.HasMarginals.mem_parts_supportPartition_iff`).
The size of the component that belongs to the part `B` is its number of rows `#B.toLeft`, which is
also its number of columns. The number of irreducible matrices of size `n` is
`TauCeti.irreducibleLineSumCount r n`, and the number of all matrices is `TauCeti.magicCount n r`.

The components of size one are the entries equal to `r`. So the matrices without such an entry have
the same generating function up to the factor `e^{-X}`. For line sum two the numbers of irreducible
matrices are known, and both generating functions are given in closed form.

## Main results

* `TauCeti.powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp`: the exponential
  formula with weights.
* `TauCeti.natCast_card_filter_marginMatrices_map_card_toLeft_eq_coeff`: the number of
  matrices whose irreducible components have given sizes, as a coefficient of an exponential.
* `TauCeti.powFactorialEGF_two_magicCount_eq_exp`: the numbers of all matrices.
* `TauCeti.powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp`,
  `TauCeti.powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp_mul`: the numbers of
  matrices with no entry equal to the line sum.
* `TauCeti.powFactorialEGF_two_sum_marginMatrices_two_prod_supportPartition_eq_exp`: the exponential
  formula with weights for line sum two.
* `TauCeti.powFactorialEGF_two_magicCount_two`,
  `TauCeti.powFactorialEGF_two_card_filter_marginMatrices_forall_ne_two`: the closed forms
  `(1 - X)^{-1/2} e^{X/2}` and `(1 - X)^{-1/2} e^{-X/2}` for line sum two.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, Propositions 5.5.8 and
  5.5.10 and Corollaries 5.5.9 and 5.5.11.
* H. Anand, V. C. Dumir and H. Gupta, *A combinatorial distribution problem*, Duke Mathematical
  Journal 33 (1966), 757–769, for the generating function of the numbers of all matrices with line
  sum two.
* The statements are adapted from `sqFactorialSeries_numByIrreducibleType_eq_exp`,
  `sqFactorialSeries_sum_prod_irreducibleComponents_eq_exp`, `sqFactorialSeries_magicCount_eq_exp`,
  `sqFactorialSeries_numLineSumNoEntryEq_eq_exp` and
  `sqFactorialSeries_numLineSumNoEntryEq_eq_exp_neg_mul` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean`, and from
  `sqFactorialSeries_numByIrreducibleType_two`, `sqFactorialSeries_magicCount_two` and
  `sqFactorialSeries_numLineSumNoEntryEq_two` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumTwo.lean`, of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). The proof of Corollary 5.5.9 from the
  weighted formula also follows the first of these files. There the coefficients are rational
  numbers or polynomials over them, and the weighted formula is deduced from the theory of
  exponential structures instead of the exponential formula for balanced partitions.
-/

public section

open Finset Matrix PowerSeries

open scoped Nat

namespace TauCeti

variable {K : Type*} [CommRing K] [Algebra ℚ K] {r : ℕ}

/-- **The exponential formula for matrices with constant line sums** (Stanley, *Enumerative
Combinatorics*, vol. 2, Proposition 5.5.8). Let `r ≠ 0` and let `t` be a sequence of weights. The
series `∑ h(n) Xⁿ / n!²` of the sums `h(n)`, over the `n × n` matrices of natural numbers with all
row and column sums equal to `r`, of the products of `t` at the sizes of the irreducible components
is the exponential of `∑ f_r(n) t(n) Xⁿ / n!²`, where `f_r(n)` is the number of irreducible `n × n`
matrices with line sum `r`. -/
theorem powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp (hr : r ≠ 0)
    (t : ℕ → K) :
    powFactorialEGF 2 (fun n => ∑ A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r),
        ∏ B ∈ A.supportPartition.parts, t #B.toLeft) =
      (exp K).subst (powFactorialEGF 2 fun n => irreducibleLineSumCount r n * t n) := by
  rw [← powFactorialEGF_two_sum_finpartition_toLeft_toRight_eq_exp _ (by simp)]
  congr 1
  funext n
  rw [sum_marginMatrices_prod_supportPartition hr fun B => t #B.toLeft, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  split_ifs with hP
  · refine prod_congr rfl fun B hB => ?_
    rw [natCard_isIrreducibleLineSumComponent_univ (Fintype.card_coe _)
      ((Fintype.card_coe _).trans (hP B hB).symm)]
  · -- A block with more rows than columns, or fewer, carries no irreducible matrix.
    obtain ⟨B, hB, hcard⟩ : ∃ B ∈ P.parts, #B.toLeft ≠ #B.toRight := by simpa using hP
    refine prod_eq_zero hB ?_
    rw [Nat.card_eq_zero.2 (.inl ⟨fun X => hcard ?_⟩), Nat.cast_zero, zero_mul]
    simpa using X.property.isLineSumComponent.card_eq

/-- **Counting matrices by the sizes of their irreducible components.** For `r ≠ 0`, the number of
`n × n` matrices of natural numbers with all row and column sums equal to `r` whose irreducible
components have the sizes in the multiset `d` is `n!²` times the coefficient of `Xⁿ ∏_{m ∈ d} t_m`
in the exponential of `∑ f_r(m) t_m Xᵐ / m!²`, for indeterminates `t_m`. -/
theorem natCast_card_filter_marginMatrices_map_card_toLeft_eq_coeff (hr : r ≠ 0) (n : ℕ)
    (d : Multiset ℕ) :
    (#{A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r) |
        A.supportPartition.parts.val.map (fun B => #B.toLeft) = d} : K) =
      (n ! : K) ^ 2 * (coeff n ((exp (MvPolynomial ℕ K)).subst (powFactorialEGF 2 fun m =>
        (irreducibleLineSumCount r m : MvPolynomial ℕ K) * MvPolynomial.X m))).coeff
          d.toFinsupp := by
  rw [← powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp hr,
    ← MvPolynomial.coeff_C_mul, map_pow, map_natCast, factorial_pow_mul_coeff_powFactorialEGF,
    MvPolynomial.coeff_sum, ← sum_boole]
  refine sum_congr rfl fun A _ => ?_
  have h : ∏ B ∈ A.supportPartition.parts, (MvPolynomial.X #B.toLeft : MvPolynomial ℕ K) =
      MvPolynomial.monomial (A.supportPartition.parts.val.map (#·.toLeft)).toFinsupp 1 := by
    simpa using prod_map_X_eq_monomial (R := K) (A.supportPartition.parts.val.map (#·.toLeft))
  rw [h, MvPolynomial.coeff_monomial]
  simp [eq_comm]

/-- **All matrices with constant line sums** (Stanley, *Enumerative Combinatorics*, vol. 2,
Corollary 5.5.9). For `r ≠ 0`, let `H_n(r)` be the number of `n × n` matrices of natural numbers
with all row and column sums equal to `r`, and `f_r(n)` the number of irreducible ones. Then
`∑ H_n(r) Xⁿ / n!²` is the exponential of `∑ f_r(n) Xⁿ / n!²`. -/
theorem powFactorialEGF_two_magicCount_eq_exp (hr : r ≠ 0) :
    powFactorialEGF 2 (fun n => (magicCount n r : K)) =
      (exp K).subst (powFactorialEGF 2 fun n => (irreducibleLineSumCount r n : K)) := by
  simpa [card_marginMatrices_const (Fintype.card_fin _) (Fintype.card_fin _)] using
    powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp (K := K) hr 1

/-- For `r ≠ 0`, let `H*(n, r)` be the number of `n × n` matrices of natural numbers with all row
and column sums equal to `r` and no entry equal to `r`. Then `∑ H*(n, r) Xⁿ / n!²` is the
exponential of `∑_{n ≠ 1} f_r(n) Xⁿ / n!²`, where `f_r(n)` is the number of irreducible `n × n`
matrices with line sum `r` (Stanley, *Enumerative Combinatorics*, vol. 2, Corollary 5.5.9). -/
theorem powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp
    [∀ n, DecidablePred fun A : Matrix (Fin n) (Fin n) ℕ => ∀ i j, A i j ≠ r] (hr : r ≠ 0) :
    powFactorialEGF 2 (fun n => (#{A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r) |
        ∀ i j, A i j ≠ r} : K)) =
      (exp K).subst (powFactorialEGF 2 fun n =>
        if n = 1 then 0 else (irreducibleLineSumCount r n : K)) := by
  have hw : (fun n => if n = 1 then (0 : K) else irreducibleLineSumCount r n) =
      fun n => (irreducibleLineSumCount r n : K) * if n ≠ 1 then 1 else 0 := by
    simp
  rw [hw, ← powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp hr
    fun n => if n ≠ 1 then 1 else 0]
  congr 1
  funext n
  rw [← sum_boole]
  refine sum_congr rfl fun A hA => ?_
  simp only [prod_boole, (mem_marginMatrices.1 hA).forall_apply_ne_iff hr]
  -- The two sides are the same up to the instance that decides the condition.
  congr

/-- **Matrices with constant line sums and no entry equal to the line sum** (Stanley, *Enumerative
Combinatorics*, vol. 2, Corollary 5.5.9). For `r ≠ 0`, let `H_n(r)` be the number of `n × n`
matrices of natural numbers with all row and column sums equal to `r`, and `H*(n, r)` the number of
those with no entry equal to `r`. Then `∑ H*(n, r) Xⁿ / n!² = e^{-X} ∑ H_n(r) Xⁿ / n!²`. -/
theorem powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp_mul
    [∀ n, DecidablePred fun A : Matrix (Fin n) (Fin n) ℕ => ∀ i j, A i j ≠ r] (hr : r ≠ 0) :
    powFactorialEGF 2 (fun n => (#{A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r) |
        ∀ i j, A i j ≠ r} : K)) =
      rescale (-1 : K) (exp K) * powFactorialEGF 2 fun n => (magicCount n r : K) := by
  rw [powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp hr,
    powFactorialEGF_two_magicCount_eq_exp hr, rescale_eq_subst, neg_one_smul,
    ← subst_exp_add (.of_constantCoeff_zero' (by simp)) (.of_constantCoeff_zero' (by simp))]
  congr 1
  ext n
  by_cases hn : n = 1 <;> simp [hn, coeff_X]

/-- **The exponential formula for line sum two** (Stanley, *Enumerative Combinatorics*, vol. 2,
Proposition 5.5.10). Let `t` be a sequence of weights. The series `∑ h(n) Xⁿ / n!²` of the sums
`h(n)`, over the `n × n` matrices of natural numbers with all row and column sums equal to `2`, of
the products of `t` at the sizes of the irreducible components is the exponential of
`t(1) X + ½ ∑_{n ≥ 2} t(n) Xⁿ / n`, which is half the sum of `t(1) X` and the series
`∑_{n ≥ 1} t(n) Xⁿ / n` of `TauCeti.cycleSeries`. -/
theorem powFactorialEGF_two_sum_marginMatrices_two_prod_supportPartition_eq_exp (t : ℕ → K) :
    powFactorialEGF 2 (fun n => ∑ A ∈ marginMatrices (fun _ : Fin n => 2) (fun _ : Fin n => 2),
        ∏ B ∈ A.supportPartition.parts, t #B.toLeft) =
      (exp K).subst ((1 / 2 : ℚ) • (t 1 • X + cycleSeries t)) := by
  rw [powFactorialEGF_two_sum_marginMatrices_prod_supportPartition_eq_exp two_ne_zero]
  congr 1
  ext n
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · simp [← two_smul ℚ, smul_smul]
  · have h : (1 / (n ! : ℚ) ^ 2 * irreducibleLineSumCount 2 n : ℚ) = 1 / 2 * (n : ℚ)⁻¹ := by
      have hf : (2 * irreducibleLineSumCount 2 n : ℚ) = n ! * (n - 1)! := by
        exact_mod_cast two_mul_irreducibleLineSumCount_two hn
      have hn' : (n ! : ℚ) = n * (n - 1)! := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
      rw [← one_div, one_div_mul_one_div, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (n : ℚ) * hf - (n ! : ℚ) * hn'
    have hn1 : n ≠ 1 := by omega
    rw [coeff_powFactorialEGF, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul, h,
      ← Algebra.smul_def, ← smul_smul]
    simp [coeff_X, hn1]

/-- **The number of matrices with line sum two** (Anand, Dumir and Gupta; Stanley, *Enumerative
Combinatorics*, vol. 2, Corollary 5.5.11). If `H_n(2)` is the number of `n × n` matrices of natural
numbers with all row and column sums equal to `2`, then
`∑ H_n(2) Xⁿ / n!² = (1 - X)^{-1/2} e^{X/2}`. The factor `(1 - X)^{-1/2}` is written as the
binomial series of exponent `-1/2` with `X` replaced by `-X`. -/
theorem powFactorialEGF_two_magicCount_two :
    powFactorialEGF 2 (fun n => (magicCount n 2 : K)) =
      rescale (-1 : K) (binomialSeries K (-1 / 2 : ℚ)) *
        rescale (algebraMap ℚ K (1 / 2)) (exp K) := by
  have hlog : cycleSeries (1 : ℕ → K) = -logOf (1 - X) := by
    have h := logOf_one_sub_C_mul_X (1 : K)
    rw [map_one, one_mul] at h
    ext n
    simp [h]
  have hexp : (1 / 2 : ℚ) • ((1 : ℕ → K) 1 • X + cycleSeries (1 : ℕ → K)) =
      (-1 / 2 : ℚ) • logOf (1 - X : K⟦X⟧) + algebraMap ℚ K (1 / 2) • X := by
    rw [hlog, Pi.one_apply, one_smul, algebraMap_smul]
    module
  have hpow : (1 - X : K⟦X⟧).binomialPow (-1 / 2 : ℚ) =
      rescale (-1 : K) (binomialSeries K (-1 / 2 : ℚ)) := by
    rw [← binomialPow_one_add_X, rescale_binomialPow (by simp)]
    simp [sub_eq_add_neg]
  have h := powFactorialEGF_two_sum_marginMatrices_two_prod_supportPartition_eq_exp (K := K) 1
  rw [hexp, subst_exp_add (.of_constantCoeff_zero' (by simp [constantCoeff_logOf]))
    (.of_constantCoeff_zero' (by simp)), subst_exp_smul_logOf (by simp), hpow,
    ← rescale_eq_subst] at h
  simpa [card_marginMatrices_const (Fintype.card_fin _) (Fintype.card_fin _)] using h

/-- **The number of matrices of zeros and ones with line sum two** (Stanley, *Enumerative
Combinatorics*, vol. 2, Corollary 5.5.11). If `H*(n, 2)` is the number of `n × n` matrices of
natural numbers with all row and column sums equal to `2` and no entry equal to `2`, then
`∑ H*(n, 2) Xⁿ / n!² = (1 - X)^{-1/2} e^{-X/2}`. The factor `(1 - X)^{-1/2}` is written as the
binomial series of exponent `-1/2` with `X` replaced by `-X`. -/
theorem powFactorialEGF_two_card_filter_marginMatrices_forall_ne_two
    [∀ n, DecidablePred fun A : Matrix (Fin n) (Fin n) ℕ => ∀ i j, A i j ≠ 2] :
    powFactorialEGF 2 (fun n => (#{A ∈ marginMatrices (fun _ : Fin n => 2) (fun _ : Fin n => 2) |
        ∀ i j, A i j ≠ 2} : K)) =
      rescale (-1 : K) (binomialSeries K (-1 / 2 : ℚ)) *
        rescale (algebraMap ℚ K (-1 / 2)) (exp K) := by
  rw [powFactorialEGF_two_card_filter_marginMatrices_forall_ne_eq_exp_mul two_ne_zero,
    powFactorialEGF_two_magicCount_two, mul_left_comm, exp_mul_exp_eq_exp_add]
  congr 3
  rw [← map_one (algebraMap ℚ K), ← map_neg, ← map_add]
  norm_num

end TauCeti
