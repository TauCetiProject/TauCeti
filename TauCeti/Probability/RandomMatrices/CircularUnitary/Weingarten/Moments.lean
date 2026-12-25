/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Weingarten.Formula
import Mathlib.Analysis.Complex.Order
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Frobenius.FactorPermutation
import TauCeti.Analysis.Matrix.Frobenius.NormalizedTrace
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Moments of the entries and of the traces of a Haar unitary matrix

Let `U` be a Haar distributed `n × n` unitary matrix. The Weingarten formula gives closed forms for
moments of `U` in which few permutations contribute:

* the moments of the entries of one row are
  `E ∏ₐ |U i (j a)|² = #{τ | j ∘ τ = j} / (n (n + 1) ⋯ (n + d - 1))`, where `d` is the number of
  factors; in particular `E |U i j| ^ (2 d) = 1 / (n + d - 1 choose d)`;
* the entries are uncorrelated with `E |U i j|² = 1 / n`, and the mixed moments of order four are
  explicit rational functions of `n`;
* for deterministic matrices `A` and `B`, the statistic `X = tr (A U B U⋆)` has mean
  `tr A tr B / n` and variance
  `(‖A‖² - |tr A|² / n) (‖B‖² - |tr B|² / n) / (n² - 1)`, with the Frobenius norm.

The file also bounds all centred moments of `X` in the order given by the variance:
`E |X - tr A tr B / n| ^ (2 d) ≤ C (‖A‖ ‖B‖ / n) ^ (2 d)`, with `C` depending only on `d`. After
centring `A` and `B`, a permutation contributes at most the product of the Frobenius norms of its
`2 d` matrices, and for `n ≥ 4 d` the values of the Weingarten function are at most
`(2 / n) ^ (2 d)`.

## Main results

* `TauCeti.integral_prod_norm_sq_unitaryGroup_row`, `TauCeti.integral_norm_pow_unitaryGroup`: the
  moments of the entries of one row and of one entry.
* `TauCeti.integral_mul_conj_unitaryGroup`, `TauCeti.integral_mul_mul_conj_unitaryGroup`: the mixed
  moments of order two and four.
* `TauCeti.integral_trace_mul_unitaryGroup_conj`,
  `TauCeti.integral_norm_sq_trace_mul_unitaryGroup_conj_sub`: the mean and the variance of
  `tr (A U B U⋆)`.
* `TauCeti.integral_norm_pow_trace_mul_unitaryGroup_conj_le_of_trace_eq_zero`,
  `TauCeti.exists_integral_norm_pow_trace_mul_unitaryGroup_conj_sub_le`: bounds for its centred
  moments.

## References

* B. Collins, P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal and
  symplectic group*, Comm. Math. Phys. 264 (2006), 773–795.
* F. Hiai, D. Petz, *The Semicircle Law, Free Random Variables and Entropy*, Mathematical Surveys
  and Monographs 77, American Mathematical Society (2000), §4.2.
-/

public section

open Equiv Finset Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Frobenius

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Entries in one row -/

/-- **Moments of the entries of one row** of a Haar distributed `n × n` unitary matrix. The
expectation of `∏ₐ |U i (j a)|²`, with `d` factors, is the number of permutations `τ` with
`j ∘ τ = j` divided by `n (n + 1) ⋯ (n + d - 1)`. -/
theorem integral_prod_norm_sq_unitaryGroup_row (i : κ) (j : ι → κ) :
    ∫ U : unitaryGroup κ ℂ, ∏ a, ‖U.val i (j a)‖ ^ 2 ∂haarProb (unitaryGroup κ ℂ) =
      Fintype.card {τ : Perm ι // j ∘ τ = j} /
        ∏ k ∈ range (Fintype.card ι), (Fintype.card κ + k : ℝ) := by
  have : NeZero ((Fintype.card ι).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)⟩
  obtain ⟨w, hw⟩ := exists_orbitCountSum_mul_mul_eq (α := ι) (Fintype.card κ : ℂ)
  have hn : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨i⟩
  have hP : ∏ k ∈ range (Fintype.card ι), ((Fintype.card κ : ℂ) + k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ ↦ by exact_mod_cast (Nat.add_pos_left hn k).ne'
  have hsum := sum_coeff_mul_prod_eq_one_of_orbitCountSum_mul_mul_eq hw hP
  have h := integral_prod_unitaryGroup_mul_prod_conj_of_mul_mul_eq hw (fun _ ↦ i) j (fun _ ↦ i) j
  have hE (U : unitaryGroup κ ℂ) : (∏ a, U.val i (j a)) * ∏ a, conj (U.val i (j a)) =
      ((∏ a, ‖U.val i (j a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← prod_mul_distrib]
    push_cast
    exact prod_congr rfl fun a _ ↦ Complex.mul_conj' _
  simp only [hE, integral_complex_ofReal] at h
  rw [sum_comm] at h
  have hτ (τ : Perm ι) : (∑ σ : Perm ι, if (fun _ : ι ↦ i) ∘ σ = (fun _ ↦ i) ∧ j ∘ τ = j then
      w.coeff (τ⁻¹ * σ) else 0) = if j ∘ τ = j then ∑ σ, w.coeff σ else 0 := by
    split_ifs with hj
    · simpa [hj, Function.comp_def] using Equiv.sum_comp (Equiv.mulLeft τ⁻¹) w.coeff
    · simp [hj]
  simp only [hτ, ← sum_filter, sum_const, nsmul_eq_mul] at h
  apply Complex.ofReal_injective
  rw [h, eq_div_of_mul_eq hP hsum, Fintype.card_subtype]
  push_cast
  ring

/-- **Moments of one entry** of a Haar distributed `n × n` unitary matrix: the expectation of
`|U i j| ^ (2 d)` is the inverse of the binomial coefficient `n + d - 1` choose `d`. -/
theorem integral_norm_pow_unitaryGroup (i j : κ) (d : ℕ) :
    ∫ U : unitaryGroup κ ℂ, ‖U.val i j‖ ^ (2 * d) ∂haarProb (unitaryGroup κ ℂ) =
      ((Fintype.card κ + d - 1).choose d : ℝ)⁻¹ := by
  have h := integral_prod_norm_sq_unitaryGroup_row (ι := Fin d) i fun _ ↦ j
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at h
  have hc : Fintype.card {τ : Perm (Fin d) // (fun _ ↦ j) ∘ τ = fun _ ↦ j} = d.factorial := by
    simp [Fintype.card_subtype, Function.comp_def, Fintype.card_perm]
  have hP : ∏ k ∈ range d, (Fintype.card κ + k : ℝ) =
      d.factorial * (Fintype.card κ + d - 1).choose d := by
    rw [← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose',
      Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  rw [h, hc, hP, div_mul_eq_div_div, div_self (by positivity), one_div]

/-! ### Moments of order two and four -/

private theorem natCast_sq_ne_one {n : ℕ} (hn : 2 ≤ n) : (n : ℂ) ^ 2 ≠ 1 := by
  have : 1 < n ^ 2 := Nat.one_lt_pow two_ne_zero (by lia)
  exact_mod_cast this.ne'

/-- The entries of a Haar distributed `n × n` unitary matrix are uncorrelated, and the expectation
of `|U i j|²` is `1 / n`. -/
theorem integral_mul_conj_unitaryGroup (i j i' j' : κ) :
    ∫ U : unitaryGroup κ ℂ, U.val i j * conj (U.val i' j') ∂haarProb (unitaryGroup κ ℂ) =
      if i = i' ∧ j = j' then (Fintype.card κ : ℂ)⁻¹ else 0 := by
  have hn : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨i⟩
  have h := integral_prod_unitaryGroup_mul_prod_conj (ι := Unit)
    (by simpa using Nat.one_le_of_lt hn) (fun _ ↦ i) (fun _ ↦ j) (fun _ ↦ i') (fun _ ↦ j')
  rw [weingarten_of_unique (by exact_mod_cast hn.ne')] at h
  simpa [funext_iff] using h

/-- **The mixed moments of order four** of the entries of a Haar distributed `n × n` unitary matrix,
for `n ≥ 2`. The four terms are the pairs of matchings of the two row indices and of the two column
indices of `U` with those of `conj U`. If the two matchings agree, the weight is `1 / (n ^ 2 - 1)`;
if they differ, it is `-1 / (n (n ^ 2 - 1))`. -/
theorem integral_mul_mul_conj_unitaryGroup (hn : 2 ≤ Fintype.card κ)
    (i₁ j₁ i₂ j₂ i₁' j₁' i₂' j₂' : κ) :
    ∫ U : unitaryGroup κ ℂ, U.val i₁ j₁ * U.val i₂ j₂ * conj (U.val i₁' j₁' * U.val i₂' j₂')
        ∂haarProb (unitaryGroup κ ℂ) =
      ((if (i₁ = i₁' ∧ i₂ = i₂') ∧ j₁ = j₁' ∧ j₂ = j₂' then 1 else 0) +
        (if (i₁ = i₂' ∧ i₂ = i₁') ∧ j₁ = j₂' ∧ j₂ = j₁' then 1 else 0) -
        ((if (i₁ = i₁' ∧ i₂ = i₂') ∧ j₁ = j₂' ∧ j₂ = j₁' then 1 else 0) +
          (if (i₁ = i₂' ∧ i₂ = i₁') ∧ j₁ = j₁' ∧ j₂ = j₂' then 1 else 0)) / (Fintype.card κ : ℂ)) /
        ((Fintype.card κ : ℂ) ^ 2 - 1) := by
  have hn0 : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast (by lia : Fintype.card κ ≠ 0)
  have h := integral_prod_unitaryGroup_mul_prod_conj (ι := Fin 2) (by simpa using hn)
    ![i₁, i₂] ![j₁, j₂] ![i₁', i₂'] ![j₁', j₂']
  rw [weingarten_fin_two hn0 (natCast_sq_ne_one hn)] at h
  have hne : (1 : Perm (Fin 2)) ≠ swap 0 1 := by decide
  simp only [Fin.prod_univ_two, ← map_mul, Perm.sum_univ_fin_two] at h
  simp only [Fin.isValue, cons_val_zero, cons_val_one] at h
  rw [h]
  have h1 (a b c d : κ) : ![a, b] ∘ (1 : Perm (Fin 2)) = ![c, d] ↔ a = c ∧ b = d := by
    simp [funext_iff, Fin.forall_fin_two]
  have hs (a b c d : κ) : ![a, b] ∘ (swap (0 : Fin 2) 1) = ![c, d] ↔ a = d ∧ b = c := by
    simp [funext_iff, Fin.forall_fin_two, and_comm]
  simp only [h1, hs, inv_one, swap_inv, mul_one, one_mul, Equiv.swap_mul_self,
    MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, mul_inv]
  split_ifs <;> ring

/-! ### Traces -/

/-- The mean of `tr (A U B U⋆)` for deterministic `n × n` matrices `A` and `B` and a Haar
distributed unitary matrix `U` is `tr A tr B / n`. -/
theorem integral_trace_mul_unitaryGroup_conj (A B : Matrix κ κ ℂ) :
    ∫ U : unitaryGroup κ ℂ, (A * (U.val * B * star U.val)).trace ∂haarProb (unitaryGroup κ ℂ) =
      A.trace * B.trace / Fintype.card κ := by
  cases isEmpty_or_nonempty κ
  · simp
  have hn : 1 ≤ Fintype.card κ := Fintype.card_pos
  have h := integral_prod_trace_mul_unitaryGroup_conj (ι := Unit)
    (orbitCountSum_mul_weingarten_mul_orbitCountSum (isUnit_orbitCountSum_natCast (by simpa)))
    (fun _ ↦ A) (fun _ ↦ B)
  rw [weingarten_of_unique (by exact_mod_cast (Nat.pos_of_ne_zero (by lia)).ne')] at h
  simpa [trace_kroneckerPi, Subsingleton.elim default (1 : Perm Unit), div_eq_mul_inv] using h

/-- The adjoint matrices give the conjugate statistic. -/
private theorem trace_conjTranspose_mul_conj (U : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    (Aᴴ * (U.val * Bᴴ * star U.val)).trace = conj (A * (U.val * B * star U.val)).trace := by
  rw [starRingEnd_apply, ← trace_conjTranspose, trace_mul_comm]
  simp [star_eq_conjTranspose, Matrix.mul_assoc]

/-- The variance of `tr (A U B U⋆)` for matrices with trace zero. -/
private theorem integral_norm_sq_trace_of_trace_eq_zero (hn : 2 ≤ Fintype.card κ)
    {A B : Matrix κ κ ℂ} (hA : A.trace = 0) (hB : B.trace = 0) :
    ∫ U : unitaryGroup κ ℂ, ‖(A * (U.val * B * star U.val)).trace‖ ^ 2
        ∂haarProb (unitaryGroup κ ℂ) =
      ‖A‖ ^ 2 * ‖B‖ ^ 2 / ((Fintype.card κ : ℝ) ^ 2 - 1) := by
  have hn0 : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast (by lia : Fintype.card κ ≠ 0)
  have h := integral_prod_trace_mul_unitaryGroup_conj (ι := Fin 2)
    (orbitCountSum_mul_weingarten_mul_orbitCountSum (isUnit_orbitCountSum_natCast (by simpa)))
    ![A, Aᴴ] ![B, Bᴴ]
  have hne : (1 : Perm (Fin 2)) ≠ swap 0 1 := by decide
  have h1 {M : Matrix κ κ ℂ} (hM : M.trace = 0) :
      (factorPermHom κ ℂ (1 : Perm (Fin 2)) * kroneckerPi ![M, Mᴴ]).trace = 0 :=
    trace_factorPermHom_mul_kroneckerPi_eq_zero (i := 0) rfl (by simpa using hM)
  have hs (M : Matrix κ κ ℂ) : (factorPermHom κ ℂ (swap (0 : Fin 2) 1) *
      kroneckerPi ![M, Mᴴ]).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : swap (0 : Fin 2) 1 = (finRotate 2)⁻¹ := by decide
    rw [h3, trace_factorPermHom_inv_finRotate_mul_kroneckerPi]
    simp [trace_mul_comm M, ← frobenius_inner_eq_trace_conjTranspose_mul]
  rw [weingarten_fin_two hn0 (natCast_sq_ne_one hn)] at h
  simp only [Perm.sum_univ_fin_two, inv_one, swap_inv, h1 hA, h1 hB, hs, Fin.prod_univ_two] at h
  simp only [Fin.isValue, cons_val_zero, cons_val_one, trace_conjTranspose_mul_conj,
    Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  simp [hne, hne.symm, div_eq_mul_inv]

/-- Centring both matrices centres the statistic `tr (A U B U⋆)`. -/
private theorem trace_centred_mul_conj_centred (U : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    ((A - normalizedTraceCLM A • 1) *
      (U.val * (B - normalizedTraceCLM B • 1) * star U.val)).trace =
      (A * (U.val * B * star U.val)).trace - A.trace * B.trace / Fintype.card κ := by
  cases isEmpty_or_nonempty κ
  · simp
  have hU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have h1 : (U.val * B * star U.val).trace = B.trace := by
    simpa [Unitary.conjStarAlgAut_apply] using trace_conjStarAlgAut (S := ℂ) U B
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, hU, trace_sub, trace_smul, h1, trace_one, smul_eq_mul, normalizedTraceCLM_apply]
  field_simp
  ring

/-- **The variance of `tr (A U B U⋆)`** for deterministic `n × n` matrices `A` and `B` and a Haar
distributed unitary matrix `U`. The norm is the Frobenius norm, and the mean is `tr A tr B / n`. For
`n ≤ 1` the statistic is constant, and both sides are zero. -/
theorem integral_norm_sq_trace_mul_unitaryGroup_conj_sub (A B : Matrix κ κ ℂ) :
    ∫ U : unitaryGroup κ ℂ, ‖(A * (U.val * B * star U.val)).trace -
        A.trace * B.trace / Fintype.card κ‖ ^ 2 ∂haarProb (unitaryGroup κ ℂ) =
      (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / Fintype.card κ) * (‖B‖ ^ 2 - ‖B.trace‖ ^ 2 / Fintype.card κ) /
        ((Fintype.card κ : ℝ) ^ 2 - 1) := by
  simp only [← trace_centred_mul_conj_centred, ← frobenius_norm_sq_sub_normalizedTraceCLM_smul_one]
  rcases le_or_gt 2 (Fintype.card κ) with hn | hn
  · exact integral_norm_sq_trace_of_trace_eq_zero hn (trace_sub_normalizedTraceCLM_smul_one A)
      (trace_sub_normalizedTraceCLM_smul_one B)
  · -- a matrix with at most one row is scalar, so centring it gives zero
    have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 (Nat.le_of_lt_succ hn)
    have hA : A - normalizedTraceCLM A • 1 = 0 := by
      ext i j
      have : Unique κ := uniqueOfSubsingleton i
      simp [Subsingleton.elim j i, trace, Subsingleton.elim default i]
    rw [hA]
    simp

omit [DecidableEq ι] in
/-- Doubling the index set turns the expectation of an even power of a modulus into a mixed
moment. -/
private theorem prod_trace_elim_conjTranspose (U : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    ∏ a : ι ⊕ ι, (Sum.elim (fun _ ↦ A) (fun _ ↦ Aᴴ) a *
        (U.val * Sum.elim (fun _ ↦ B) (fun _ ↦ Bᴴ) a * star U.val)).trace =
      ((‖(A * (U.val * B * star U.val)).trace‖ ^ (2 * Fintype.card ι) : ℝ) : ℂ) := by
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    trace_conjTranspose_mul_conj]
  rw [← mul_pow, Complex.mul_conj', pow_mul]
  push_cast
  rfl

/-- **Moments of `tr (A U B U⋆)` for matrices with trace zero.** For `n ≥ 4 d` and a Haar
distributed `n × n` unitary matrix `U`, the expectation of `|tr (A U B U⋆)| ^ (2 d)` is at most
`4 ^ d (2 d)! ^ 2 (‖A‖ ‖B‖ / n) ^ (2 d)`, with the Frobenius norm. -/
theorem integral_norm_pow_trace_mul_unitaryGroup_conj_le_of_trace_eq_zero {d : ℕ}
    (hn : 4 * d ≤ Fintype.card κ) {A B : Matrix κ κ ℂ} (hA : A.trace = 0) (hB : B.trace = 0) :
    ∫ U : unitaryGroup κ ℂ, ‖(A * (U.val * B * star U.val)).trace‖ ^ (2 * d)
        ∂haarProb (unitaryGroup κ ℂ) ≤
      4 ^ d * ((2 * d).factorial : ℝ) ^ 2 * (‖A‖ * ‖B‖ / Fintype.card κ) ^ (2 * d) := by
  let A' : Fin d ⊕ Fin d → Matrix κ κ ℂ := Sum.elim (fun _ ↦ A) fun _ ↦ Aᴴ
  let B' : Fin d ⊕ Fin d → Matrix κ κ ℂ := Sum.elim (fun _ ↦ B) fun _ ↦ Bᴴ
  have hc : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp [two_mul]
  have hn' : 2 * (Fintype.card (Fin d ⊕ Fin d) : ℝ) ≤ ‖(Fintype.card κ : ℂ)‖ := by
    rw [hc, Complex.norm_natCast]
    exact_mod_cast (by lia : 2 * (2 * d) ≤ Fintype.card κ)
  have h := integral_prod_trace_mul_unitaryGroup_conj (ι := Fin d ⊕ Fin d)
    (orbitCountSum_mul_weingarten_mul_orbitCountSum
      (isUnit_orbitCountSum_natCast (by rw [hc]; lia))) A' B'
  simp only [A', B', prod_trace_elim_conjTranspose, Fintype.card_fin] at h
  rw [integral_complex_ofReal] at h
  have hb {M : Matrix κ κ ℂ} (hM : M.trace = 0) (σ : Perm (Fin d ⊕ Fin d)) :
      ‖(factorPermHom κ ℂ σ * kroneckerPi (Sum.elim (fun _ ↦ M) fun _ ↦ Mᴴ)).trace‖ ≤
        ‖M‖ ^ (2 * d) := by
    refine (norm_trace_factorPermHom_mul_kroneckerPi_le_of_trace_eq_zero σ ?_).trans_eq ?_
    · rintro (a | a) <;> simp [hM, trace_conjTranspose]
    · simp [Fintype.prod_sum_type, frobenius_norm_conjTranspose, two_mul, pow_add]
  refine (Real.le_norm_self _).trans ?_
  rw [← Complex.norm_real, h]
  calc _ ≤ ∑ _σ : Perm (Fin d ⊕ Fin d), ∑ _τ : Perm (Fin d ⊕ Fin d),
        ‖A‖ ^ (2 * d) * ‖B‖ ^ (2 * d) * (2 / Fintype.card κ) ^ (2 * d) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun τ _ ↦ ?_))
        rw [norm_mul, norm_mul]
        have hW := norm_coeff_weingarten_le_pow hn' (τ⁻¹ * σ)
        rw [hc, Complex.norm_natCast] at hW
        gcongr
        · exact hb hA σ
        · exact hb hB τ⁻¹
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_perm, hc, nsmul_eq_mul]
        rw [div_pow, div_pow, mul_pow, pow_mul 2 2 d]
        norm_num
        ring

private theorem norm_trace_mul_conj_le (U : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    ‖(A * (U.val * B * star U.val)).trace‖ ≤ ‖A‖ * ‖B‖ :=
  (norm_trace_mul_le_frobenius_norm_mul _ _).trans_eq (by
    rw [star_eq_conjTranspose, UnitaryGroup.frobenius_norm_conj])

/-- **Uniform bounds for the centred moments of `tr (A U B U⋆)`.** For every `d` there is a constant
`C` such that, for every dimension `n` and all `n × n` matrices `A` and `B`, the expectation of
`|tr (A U B U⋆) - tr A tr B / n| ^ (2 d)` is at most `C (‖A‖ ‖B‖ / n) ^ (2 d)`, with the Frobenius
norm. -/
theorem exists_integral_norm_pow_trace_mul_unitaryGroup_conj_sub_le (d : ℕ) :
    ∃ C : ℝ, ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ),
      ∫ U : unitaryGroup κ ℂ, ‖(A * (U.val * B * star U.val)).trace -
          A.trace * B.trace / Fintype.card κ‖ ^ (2 * d) ∂haarProb (unitaryGroup κ ℂ) ≤
        C * (‖A‖ * ‖B‖ / Fintype.card κ) ^ (2 * d) := by
  refine ⟨max (4 ^ d * ((2 * d).factorial : ℝ) ^ 2) ((4 * d) ^ (2 * d)), fun {κ} _ _ A B ↦ ?_⟩
  have hint (M N : Matrix κ κ ℂ) : Integrable (fun U : unitaryGroup κ ℂ ↦
      ‖(M * (U.val * N * star U.val)).trace‖ ^ (2 * d)) (haarProb (unitaryGroup κ ℂ)) := by
    refine Continuous.integrable_of_compactSpace (((Continuous.matrix_trace ?_).norm).pow _)
    exact continuous_const.mul ((continuous_subtypeVal.mul continuous_const).mul
      continuous_subtypeVal.star)
  rcases d.eq_zero_or_pos with rfl | hd0
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Matrix.trace, hd0.ne']
  simp only [← trace_centred_mul_conj_centred]
  rcases le_or_gt (4 * d) (Fintype.card κ) with hd | hd
  · refine (integral_norm_pow_trace_mul_unitaryGroup_conj_le_of_trace_eq_zero hd
      (trace_sub_normalizedTraceCLM_smul_one A) (trace_sub_normalizedTraceCLM_smul_one B)).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact frobenius_norm_sub_normalizedTraceCLM_smul_one_le A
    · exact frobenius_norm_sub_normalizedTraceCLM_smul_one_le B
  · have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    calc _ ≤ ∫ _U : unitaryGroup κ ℂ, (‖A‖ * ‖B‖) ^ (2 * d) ∂haarProb (unitaryGroup κ ℂ) := by
          refine integral_mono (hint _ _) (integrable_const _) fun U ↦ ?_
          dsimp only
          gcongr
          refine (norm_trace_mul_conj_le U _ _).trans ?_
          gcongr <;> apply frobenius_norm_sub_normalizedTraceCLM_smul_one_le
      _ = (Fintype.card κ : ℝ) ^ (2 * d) * (‖A‖ * ‖B‖ / Fintype.card κ) ^ (2 * d) := by
          rw [← mul_pow, mul_div_cancel₀ _ hn.ne']
          simp
      _ ≤ _ := by
          gcongr
          exact (pow_le_pow_left₀ hn.le (by exact_mod_cast hd.le) _).trans (le_max_right _ _)

end TauCeti
