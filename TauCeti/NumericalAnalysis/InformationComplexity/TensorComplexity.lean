/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.NumericalAnalysis.InformationComplexity.Tractability
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Tractability of tensor product problems

Consider a linear tensor product problem whose univariate operator has the eigenvalues
`λ₀ ≥ λ₁ ≥ ⋯ ≥ 0` of `S* S`, indexed from `0` (the function `lam`, so `λᵢ = lam i`). The
eigenvalues of the `d`-variate problem are the products `λ_{j 0} ⋯ λ_{j (d-1)}` over multi-indices
`j : Fin d → ℕ`. This file studies the number of these products above `ε²`,
`tensorComplexity lam d ε`, as a function of an arbitrary real sequence `lam` alone. For the
eigenvalues of `S* S`, this count is the absolute-error information complexity on the unit ball
with arbitrary continuous linear functionals (Novak–Wozniakowski, §5.2); that identification with
an operator is not formalized here.

Two regimes appear. If `λ₀, λ₁ ≥ 1`, the `2^d` multi-indices with entries in `{0, 1}` all count,
and the problem suffers from the curse of dimensionality. If `λ₀ < 1`, a multi-index can count
only when `λ₀^d > ε²`, so only dimensions `d = O(ε⁻²)` contribute; then polynomial and strong
polynomial tractability coincide, and both hold exactly when the eigenvalues decay polynomially,
`λᵢ ≤ C (i + 1)^{-r}` for some `r > 0`.

The main estimate is a Chebyshev-type count: for `τ ≥ 0`, each counted multi-index has
`(λ_{j 0} ⋯ λ_{j (d-1)})^τ ≥ ε^{2τ}`, so the count times `ε^{2τ}` is at most `(∑ᵢ λᵢ^τ)^d`; for
`ε ≠ 0`, the count is at most `ε^{-2τ} (∑ᵢ λᵢ^τ)^d`. When
`λᵢ ≤ C (i + 1)^{-r}` and `λ₀ < 1`, a large enough `τ` makes `∑ᵢ λᵢ^τ ≤ 1`, and the count is at
most `ε^{-2τ}` in every dimension.

## Main definitions

* `TauCeti.tensorComplexity lam d ε`: the number of multi-indices `j : Fin d → ℕ` with
  `ε² < ∏ₖ lam (j k)`.

## Main results

* `TauCeti.tensorComplexity_mul_le_tsum_rpow_pow`: the count times `ε^{2τ}` is at most
  `(∑ᵢ λᵢ^τ)^d`, so for `ε ≠ 0` the count is at most `ε^{-2τ} (∑ᵢ λᵢ^τ)^d`.
* `TauCeti.tensorComplexity_eq_zero_of_pow_le`: no multi-index counts once `λ₀^d ≤ ε²`.
* `TauCeti.two_pow_le_tensorComplexity`, `TauCeti.not_isWeaklyTractable_tensorComplexity`: if
  `λ₀, λ₁ ≥ 1`, the count is at least `2^d` for every `ε` with `ε² < 1`, and the problem is not
  weakly tractable.
* `TauCeti.isPolynomiallyTractable_tensorComplexity_iff`: for nonnegative `λ` with `λᵢ ≤ λ₀` and
  `λ₀ < 1`, polynomial tractability is equivalent to strong polynomial tractability.
* `TauCeti.isStronglyPolynomiallyTractable_tensorComplexity_iff`: for antitone nonnegative `λ` with
  `λ₀ < 1`, strong polynomial tractability holds exactly when `λᵢ ≤ C (i + 1)^{-r}` for some
  `r > 0`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, §5.2,
  Theorem 5.5, pp. 176–177.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- The number of multi-indices `j : Fin d → ℕ` with `ε² < lam (j 0) ⋯ lam (j (d - 1))`, or `⊤`
when there are infinitely many. When `lam` lists the eigenvalues of `S* S` for a univariate
operator `S`, this is the absolute-error information complexity of the `d`-fold tensor product
problem (Novak–Wozniakowski, §5.2); that identification is not formalized here. -/
def tensorComplexity (lam : ℕ → ℝ) (d : ℕ) (ε : ℝ) : ℕ∞ :=
  {j : Fin d → ℕ | ε ^ 2 < ∏ k, lam (j k)}.encard

variable {lam : ℕ → ℝ} {d : ℕ} {ε : ℝ}

/-- The defining count of `tensorComplexity`. -/
theorem tensorComplexity_def (lam : ℕ → ℝ) (d : ℕ) (ε : ℝ) :
    tensorComplexity lam d ε = {j : Fin d → ℕ | ε ^ 2 < ∏ k, lam (j k)}.encard :=
  (rfl)

/-- In one dimension the count is the number of eigenvalues above `ε²`. -/
theorem tensorComplexity_one (lam : ℕ → ℝ) (ε : ℝ) :
    tensorComplexity lam 1 ε = {j : ℕ | ε ^ 2 < lam j}.encard := by
  rw [tensorComplexity_def, ← encard_preimage_of_injective_subset_range
    (Equiv.funUnique (Fin 1) ℕ).injective (by simp)]
  congr 1
  ext j
  simp only [preimage_ofPred_eq, mem_ofPred_eq, Equiv.funUnique_apply, Fin.prod_univ_one,
    Fin.default_eq_zero]

/-- **Chebyshev bound for the tensor complexity.** For nonnegative eigenvalues and `τ ≥ 0`, the
number of multi-indices `j` with `∏ₖ lam (j k) > ε²`, times `(ε²)^τ`, is at most
`(∑ᵢ lam i ^ τ)^d`. For `ε ≠ 0` this bounds the count by `ε^{-2τ} (∑ᵢ lam i ^ τ)^d`. -/
theorem tensorComplexity_mul_le_tsum_rpow_pow (hlam : ∀ j, 0 ≤ lam j) {τ : ℝ} (hτ : 0 ≤ τ)
    (d : ℕ) (ε : ℝ) :
    (tensorComplexity lam d ε : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) ^ τ ≤
      (∑' j, ENNReal.ofReal (lam j) ^ τ) ^ d := by
  set A := {j : Fin d → ℕ | ε ^ 2 < ∏ k, lam (j k)}
  -- Each counted multi-index contributes at least `ε^{2τ}` to the sum of `∏ₖ λ_{jₖ}^τ`.
  have hA : ∀ j : A, ENNReal.ofReal (ε ^ 2) ^ τ ≤ ∏ k, ENNReal.ofReal (lam (j.val k)) ^ τ := by
    intro j
    rw [ENNReal.prod_rpow_of_nonneg hτ, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hlam _]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal j.property.le) hτ
  calc (tensorComplexity lam d ε : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) ^ τ
      = ∑' _ : A, ENNReal.ofReal (ε ^ 2) ^ τ := (ENNReal.tsum_set_const A _).symm
    _ ≤ ∑' j : A, ∏ k, ENNReal.ofReal (lam (j.val k)) ^ τ := tsum_le_tsum hA
    _ ≤ ∑' j : Fin d → ℕ, ∏ k, ENNReal.ofReal (lam (j k)) ^ τ :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun j : Fin d → ℕ ↦ ∏ k, ENNReal.ofReal (lam (j k)) ^ τ
    _ = ∏ _k : Fin d, ∑' j, ENNReal.ofReal (lam j) ^ τ :=
        (ENNReal.prod_tsum fun _ j ↦ ENNReal.ofReal (lam j) ^ τ).symm
    _ = (∑' j, ENNReal.ofReal (lam j) ^ τ) ^ d := by simp

/-- If `lam 0` is the largest eigenvalue, a multi-index counts only if `ε² < lam 0 ^ d`: once
`lam 0 ^ d ≤ ε²`, the count vanishes. -/
theorem tensorComplexity_eq_zero_of_pow_le (hlam : ∀ j, 0 ≤ lam j) (hle : ∀ j, lam j ≤ lam 0)
    (h : lam 0 ^ d ≤ ε ^ 2) : tensorComplexity lam d ε = 0 := by
  rw [tensorComplexity_def, encard_eq_zero, eq_empty_iff_forall_notMem]
  intro j hj
  have : ∏ k, lam (j k) ≤ lam 0 ^ d := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ ↦ hlam (j k)) fun k _ ↦ hle (j k)
  exact (h.trans_lt (hj.trans_le this)).false

/-- **Curse of dimensionality, count.** If `lam 0` and `lam 1` are at least `1`, the `2^d`
multi-indices with entries in `{0, 1}` all count at every tolerance with `ε² < 1`. -/
theorem two_pow_le_tensorComplexity (h₀ : 1 ≤ lam 0) (h₁ : 1 ≤ lam 1) (d : ℕ)
    (hε : ε ^ 2 < 1) : (2 ^ d : ℕ∞) ≤ tensorComplexity lam d ε := by
  classical
  let B : Finset (Fin d → ℕ) := Fintype.piFinset fun _ ↦ Finset.range 2
  have hB : (B : Set (Fin d → ℕ)) ⊆ {j | ε ^ 2 < ∏ k, lam (j k)} := by
    intro j hj
    have hj' : ∀ k, j k < 2 := by simpa [B] using hj
    have hle : ∀ k, 1 ≤ lam (j k) := fun k ↦ by
      obtain h | h : j k = 0 ∨ j k = 1 := by have := hj' k; omega
      · simpa [h] using h₀
      · simpa [h] using h₁
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ zero_le_one) fun k _ ↦ hle k
    rw [Finset.prod_const_one] at this
    exact hε.trans_le this
  calc (2 ^ d : ℕ∞) = (B : Set (Fin d → ℕ)).encard := by
        rw [encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
        simp
    _ ≤ tensorComplexity lam d ε := encard_le_encard hB

/-- **Curse of dimensionality.** If `lam 0` and `lam 1` are at least `1`, the tensor product
problem is not weakly tractable. -/
theorem not_isWeaklyTractable_tensorComplexity (h₀ : 1 ≤ lam 0) (h₁ : 1 ≤ lam 1) :
    ¬ IsWeaklyTractable (tensorComplexity lam) :=
  not_isWeaklyTractable_of_two_pow_le (ε := 1 / 2) ⟨by norm_num, by norm_num⟩
    fun d _ ↦ two_pow_le_tensorComplexity h₀ h₁ d (by norm_num)

/-- If `lam 0 < 1` is the largest eigenvalue, a polynomial bound `C d^q ε^{-p}` on the count
becomes the dimension-free bound `C (1 - lam 0)^{-q} ε^{-(p + 2q)}`, because only dimensions
`d ≤ (1 - lam 0)⁻¹ ε⁻²` contribute. -/
private theorem isStronglyPolynomiallyTractable_tensorComplexity_of_isPolynomiallyTractable
    (hlam : ∀ j, 0 ≤ lam j) (hle : ∀ j, lam j ≤ lam 0) (h₀ : lam 0 < 1)
    (h : IsPolynomiallyTractable (tensorComplexity lam)) :
    IsStronglyPolynomiallyTractable (tensorComplexity lam) := by
  obtain ⟨C, p, q, hC, hp, hq, hN⟩ := (isPolynomiallyTractable_def _).1 h
  have hb : 0 < 1 - lam 0 := sub_pos.2 h₀
  refine (isStronglyPolynomiallyTractable_def _).2
    ⟨C * (1 - lam 0)⁻¹ ^ q, p + 2 * q, mul_nonneg hC (Real.rpow_nonneg (inv_nonneg.2 hb.le) q),
      by positivity, fun d hd ε hε ↦ ?_⟩
  by_cases hd0 : lam 0 ^ d ≤ ε ^ 2
  · simp [tensorComplexity_eq_zero_of_pow_le hlam hle hd0]
  refine (hN d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hε₀ := hε.1
  have hdle :=
    natCast_le_inv_one_sub_mul_inv_of_lt_pow (hlam 0) h₀ (by positivity) (not_le.1 hd0)
  -- `d^q ≤ ((1 - λ₀)⁻¹ ε⁻²)^q = (1 - λ₀)^{-q} ε^{-2q}`.
  have hsq : ((ε ^ 2)⁻¹) ^ q = ε ^ (-(2 * q)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hε₀.le, Real.rpow_neg hε₀.le,
      Nat.cast_ofNat]
  calc C * (d : ℝ) ^ q * ε ^ (-p)
      ≤ C * ((1 - lam 0)⁻¹ * (ε ^ 2)⁻¹) ^ q * ε ^ (-p) := by gcongr
    _ = C * (1 - lam 0)⁻¹ ^ q * ε ^ (-(p + 2 * q)) := by
        rw [Real.mul_rpow (inv_nonneg.2 hb.le) (by positivity), hsq, neg_add, Real.rpow_add hε₀]
        ring

/-- **Polynomial and strong polynomial tractability coincide** for a tensor product problem with
nonnegative eigenvalues whose largest eigenvalue `lam 0` is below `1`. -/
theorem isPolynomiallyTractable_tensorComplexity_iff (hlam : ∀ j, 0 ≤ lam j)
    (hle : ∀ j, lam j ≤ lam 0) (h₀ : lam 0 < 1) :
    IsPolynomiallyTractable (tensorComplexity lam) ↔
      IsStronglyPolynomiallyTractable (tensorComplexity lam) :=
  ⟨isStronglyPolynomiallyTractable_tensorComplexity_of_isPolynomiallyTractable hlam hle h₀,
    IsStronglyPolynomiallyTractable.isPolynomiallyTractable⟩

/-- If `∑ᵢ lam i ^ τ ≤ 1` for some `τ ≥ 0`, the count is at most `ε^{-2τ}` in every
dimension. -/
private theorem isStronglyPolynomiallyTractable_tensorComplexity_of_tsum_le_one
    (hlam : ∀ j, 0 ≤ lam j) {τ : ℝ} (hτ : 0 ≤ τ)
    (hS : ∑' j, ENNReal.ofReal (lam j) ^ τ ≤ 1) :
    IsStronglyPolynomiallyTractable (tensorComplexity lam) := by
  refine (isStronglyPolynomiallyTractable_def _).2
    ⟨1, 2 * τ, zero_le_one, by positivity, fun d _ ε hε ↦ ?_⟩
  have hε2 : 0 < ε ^ 2 := by have := hε.1; positivity
  have hc : ENNReal.ofReal (ε ^ 2) ^ τ ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hε.1.ne', hτ.not_gt]
  have hc' : ENNReal.ofReal (ε ^ 2) ^ τ ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, hτ.not_gt]
  have hmul := (tensorComplexity_mul_le_tsum_rpow_pow hlam hτ d ε).trans
    (pow_le_one₀ (zero_le (α := ℝ≥0∞)) hS)
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hc'), one_div, ← ENNReal.rpow_neg,
    ENNReal.ofReal_rpow_of_pos hε2, ← Real.rpow_natCast_mul hε.1.le] at hmul
  simpa [mul_neg] using hmul

/-- For antitone eigenvalues, `lam j > ε²` forces the one-dimensional count to be at least
`j + 1`, since then `lam 0, …, lam j > ε²`. -/
theorem natCast_add_one_le_tensorComplexity_one (hanti : Antitone lam) {j : ℕ}
    (hj : ε ^ 2 < lam j) : ((j + 1 : ℕ) : ℕ∞) ≤ tensorComplexity lam 1 ε := by
  rw [tensorComplexity_one, ← Nat.card_Iic, ← encard_coe_eq_coe_finsetCard, Finset.coe_Iic]
  exact encard_le_encard fun i hi ↦ hj.trans_le (hanti hi)

/-- Strong polynomial tractability forces polynomial decay of antitone eigenvalues: from
`j + 1 ≤ n(1, ε) ≤ C ε^{-p}` whenever `min (lam j) (1 / 2) > ε²`, one gets
`min (lam j) (1 / 2) ≤ (C + 1)^{2/P} (j + 1)^{-2/P}` with `P = p + 1`, and `lam j ≤ lam 0`
handles the indices with `lam j > 1 / 2`. -/
private theorem exists_rpow_decay_of_isStronglyPolynomiallyTractable (hanti : Antitone lam)
    (h : IsStronglyPolynomiallyTractable (tensorComplexity lam)) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ j : ℕ, lam j ≤ C * ((j : ℝ) + 1) ^ (-r) := by
  obtain ⟨C, p, hC, hp, hN⟩ := (isStronglyPolynomiallyTractable_def _).1 h
  set P := p + 1
  have hP : 0 < P := by positivity
  have hC1 : 0 < C + 1 := by linarith
  -- It suffices to bound `min (lam j) (1 / 2)`: if `lam j > 1 / 2`, then `lam j ≤ lam 0`.
  suffices hmin : ∀ j : ℕ,
      min (lam j) (1 / 2) ≤ (C + 1) ^ (2 / P) * ((j : ℝ) + 1) ^ (-(2 / P)) by
    refine ⟨2 / P, by positivity, max 1 (2 * lam 0) * (C + 1) ^ (2 / P), fun j ↦ ?_⟩
    have hT : 0 ≤ (C + 1) ^ (2 / P) * ((j : ℝ) + 1) ^ (-(2 / P)) := by positivity
    have hj := hmin j
    rw [mul_assoc]
    rcases le_or_gt (lam j) (1 / 2) with hj' | hj'
    · rw [min_eq_left hj'] at hj
      nlinarith [le_max_left 1 (2 * lam 0)]
    · rw [min_eq_right hj'.le] at hj
      nlinarith [le_max_right 1 (2 * lam 0), hanti (Nat.zero_le j)]
  intro j
  set t := (C + 1) ^ (2 / P) * ((j : ℝ) + 1) ^ (-(2 / P)) with ht_def
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hC1 _) (by positivity)
  by_contra! hlt
  -- Test the bound at `ε = √((t + m) / 2)` with `m = min (lam j) (1 / 2)`, so `t < ε² < m`.
  set ε := √((t + min (lam j) (1 / 2)) / 2)
  have hε2 : ε ^ 2 = (t + min (lam j) (1 / 2)) / 2 := Real.sq_sqrt (by linarith)
  have hε₀ : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε₁ : ε < 1 := by rw [Real.sqrt_lt' one_pos]; linarith [min_le_right (lam j) (1 / 2)]
  have hcount := (ENat.toENNReal_le.2 (natCast_add_one_le_tensorComplexity_one hanti
    (by linarith [min_le_left (lam j) (1 / 2)] : ε ^ 2 < lam j))).trans (hN 1 le_rfl ε ⟨hε₀, hε₁⟩)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcount
  -- So `(j + 1) ε^P ≤ C + 1`, and raising to the power `2 / P` gives `ε² ≤ t`.
  have hεP : ((j : ℝ) + 1) * ε ^ P ≤ C + 1 := by
    have hle : ε ^ (-p) ≤ ε ^ (-P) :=
      Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le (by simp [P])
    have h1 : ε ^ (-P) * ε ^ P = 1 := by
      rw [← Real.rpow_add hε₀, neg_add_cancel, Real.rpow_zero]
    push_cast at hcount
    calc ((j : ℝ) + 1) * ε ^ P ≤ C * ε ^ (-P) * ε ^ P := by
          gcongr
          exact hcount.trans (by gcongr)
      _ ≤ (C + 1) * ε ^ (-P) * ε ^ P := by gcongr; linarith
      _ = C + 1 := by rw [mul_assoc, h1, mul_one]
  have hεt : ε ^ 2 ≤ t := by
    have := Real.rpow_le_rpow (by positivity) ((le_div_iff₀' (by positivity)).2 hεP)
      (by positivity : 0 ≤ 2 / P)
    rw [← Real.rpow_mul hε₀.le, mul_div_cancel₀ _ hP.ne', Real.div_rpow hC1.le (by positivity),
      Real.rpow_two] at this
    rwa [ht_def, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  linarith

/-- **Tractability of tensor product problems with `lam 0 < 1`.** For antitone nonnegative
eigenvalues with `lam 0 < 1`, the tensor product problem is strongly polynomially tractable
exactly when the eigenvalues decay polynomially, `lam j ≤ C (j + 1)^{-r}` for some `r > 0`. -/
theorem isStronglyPolynomiallyTractable_tensorComplexity_iff (hanti : Antitone lam)
    (hlam : ∀ j, 0 ≤ lam j) (h₀ : lam 0 < 1) :
    IsStronglyPolynomiallyTractable (tensorComplexity lam) ↔
      ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ j : ℕ, lam j ≤ C * ((j : ℝ) + 1) ^ (-r) := by
  refine ⟨exists_rpow_decay_of_isStronglyPolynomiallyTractable hanti, ?_⟩
  rintro ⟨r, hr, C, hC⟩
  obtain ⟨τ, hτ, hS⟩ :=
    exists_tsum_rpow_le_one (f := lam) (fun j ↦ hanti (Nat.zero_le j)) h₀ hr hC
  exact isStronglyPolynomiallyTractable_tensorComplexity_of_tsum_le_one hlam hτ hS

end TauCeti
