/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Conjugate

/-!
# Products of squared Hecke L-values

Besides the product of squared L-values at `1, …, n`, the normalization used in comparing theta
integrals includes the product of the selected prime norms to the power `n²`. When a second
character enlarges the selected set, its additional norm factor counts each new prime once.
The remaining change is the square of the product of ratios of real L-value moduli; for
unitary characters the ratios can be read on the inverse characters. Neither formula omits the
point `1` when `n ≥ 1`.

The normalization is that of `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq` in
[lsernau/grh-lean, New/Determinant/Chain/Moduli.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/Moduli.lean
-/

public noncomputable section

open Finset IsDedekindDomain NumberField

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-- The product of squared moduli of the presented L-values at the integers from `1` to `n`,
weighted by the product of the norms of the primes selected by `S` to the power `n²`. In a
theta integral `S` contains one side of the ramification support; the modulus of the
presentation, not `S`, determines which Euler factors are omitted from `lFunctionC`. -/
def lValueProd (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) : ℝ :=
  (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (n ^ 2) * ∏ j ∈ Icc 1 n, ‖χ.lFunctionC (j : ℂ)‖ ^ 2

/-- The prime-norm and special-value factors in the normalized product. -/
theorem lValueProd_def (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    χ.lValueProd S n = (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ (n ^ 2) *
      ∏ j ∈ Icc 1 n, ‖χ.lFunctionC (j : ℂ)‖ ^ 2 := (rfl)

/-- The normalized product over no critical points is one. -/
@[simp] theorem lValueProd_zero (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    χ.lValueProd S 0 = 1 := by
  simp [lValueProd_def]

/-- The normalized product is positive precisely when none of the included L-values vanishes. -/
theorem lValueProd_pos_iff (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : 0 < χ.lValueProd S n ↔ ∀ j ∈ Icc 1 n, χ.lFunctionC (j : ℂ) ≠ 0 := by
  have hS : 0 < ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) :=
    prod_pos fun v _ ↦ by exact_mod_cast (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top).pos
  have hL : 0 ≤ ∏ j ∈ Icc 1 n, ‖χ.lFunctionC (j : ℂ)‖ ^ 2 :=
    prod_nonneg fun _ _ ↦ sq_nonneg _
  rw [lValueProd_def, mul_pos_iff_of_pos_left (pow_pos hS _), lt_iff_le_and_ne']
  simp [hL, prod_ne_zero_iff]

/-- Inverting a unitary character preserves its normalized product. -/
@[simp] theorem lValueProd_inverse (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (hχ : χ.idealShift = 0) :
    χ.inverse.lValueProd S n = χ.lValueProd S n := by
  rw [lValueProd_def, lValueProd_def]
  congr 1
  refine prod_congr rfl fun j _ ↦ congrArg (· ^ (2 : ℕ)) ?_
  exact_mod_cast χ.norm_lFunctionC_inverse_of_idealShift_eq_zero hχ (j : ℝ)

open scoped Classical in
/-- Compare two normalized products by the squared product of L-value ratios. The additional
norm factor comes from the primes of `T` outside `S`. -/
theorem lValueProd_union_eq_mul_prod_div (χ : Grossencharacter K 𝔪) (ψ : Grossencharacter K 𝔫)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hnz : ∀ j ∈ Icc 1 n, χ.lFunctionC (j : ℂ) ≠ 0) :
    ψ.lValueProd (S ∪ T) n = χ.lValueProd S n *
      (∏ v ∈ T \ S, (v.asIdeal.absNorm : ℝ)) ^ (n ^ 2) *
      (∏ j ∈ Icc 1 n, ‖ψ.lFunctionC (j : ℂ)‖ / ‖χ.lFunctionC (j : ℂ)‖) ^ 2 := by
  have hp := prod_union (f := fun v : HeightOneSpectrum (𝓞 K) ↦ (v.asIdeal.absNorm : ℝ))
    (sdiff_disjoint.symm : Disjoint S (T \ S))
  rw [union_sdiff_self_eq_union] at hp
  have hprod : (∏ j ∈ Icc 1 n, ‖ψ.lFunctionC (j : ℂ)‖ ^ 2) =
      (∏ j ∈ Icc 1 n, ‖χ.lFunctionC (j : ℂ)‖ ^ 2) *
      (∏ j ∈ Icc 1 n, ‖ψ.lFunctionC (j : ℂ)‖ / ‖χ.lFunctionC (j : ℂ)‖) ^ 2 := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [← mul_pow, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hnz j hj))]
  rw [lValueProd_def, lValueProd_def, hp, mul_pow, hprod]
  ring

open scoped Classical in
/-- For unitary presentations the ratio in the normalized product comparison can be read on
inverse characters, as in the theta-lift exchange constants. In the twisting application, `S`
is the set of chosen places, `T` is the twist support, and `ψ` presents the twisted character. -/
theorem lValueProd_union_eq_mul_prod_div_inverse (χ : Grossencharacter K 𝔪)
    (ψ : Grossencharacter K 𝔫) (S T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hχ : χ.idealShift = 0) (hψ : ψ.idealShift = 0)
    (hnz : ∀ j ∈ Icc 1 n, χ.lFunctionC (j : ℂ) ≠ 0) :
    ψ.lValueProd (S ∪ T) n = χ.lValueProd S n *
      (∏ v ∈ T \ S, (v.asIdeal.absNorm : ℝ)) ^ (n ^ 2) *
      (∏ j ∈ Icc 1 n, ‖ψ.inverse.lFunctionC (j : ℂ)‖ / ‖χ.inverse.lFunctionC (j : ℂ)‖) ^ 2 := by
  simpa only [← Complex.ofReal_natCast, χ.norm_lFunctionC_inverse_of_idealShift_eq_zero hχ,
    ψ.norm_lFunctionC_inverse_of_idealShift_eq_zero hψ] using
    χ.lValueProd_union_eq_mul_prod_div ψ S T n hnz

end TauCeti.LFunctions.Grossencharacter
