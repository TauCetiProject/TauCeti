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
[lsernau/grh-lean, New/Determinant/Chain/Moduli.lean][short-proof]. The single-step factor
`lSharp`, the step recursion `lValueProd_succ`, and the integer-indexed extension `lValueProdInt`
follow `New.Exchange.lSharp`, `New.Exchange.lValueProd_succ`, `New.Exchange.lValueProdInt`,
`New.Exchange.lValueProdInt_pos`, `New.Exchange.lValueProdInt_succ`, and
`New.Exchange.lValueProdInt_neg` in
[lsernau/grh-lean, Lib/SiegelWeil/Tower/FiniteTateIntegral.lean][tate-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/Moduli.lean
[tate-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean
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

/-- The single-step factor `‖L(x, χ)‖ · ∏_{v ∈ S} N(v) ^ (x - 1/2)` associated with a real
argument `x` and a finite set of primes `S`. At `x = n + 1`, its square multiplies
`lValueProd S n` to give `lValueProd S (n + 1)`. -/
def lSharp (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  ‖χ.lFunctionC (x : ℂ)‖ * ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) ^ (x - 1 / 2)

/-- The defining formula of `lSharp`. -/
theorem lSharp_def (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    χ.lSharp S x = ‖χ.lFunctionC (x : ℂ)‖ * ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) ^ (x - 1 / 2) :=
  (rfl)

/-- The single-step factor `lSharp` is nonnegative. -/
theorem lSharp_nonneg (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    0 ≤ χ.lSharp S x :=
  mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The single-step factor `lSharp` is positive precisely when `χ.lFunctionC x ≠ 0`. -/
theorem lSharp_pos_iff (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    0 < χ.lSharp S x ↔ χ.lFunctionC (x : ℂ) ≠ 0 := by
  have hS : 0 < ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) ^ (x - 1 / 2) :=
    prod_pos fun v _ ↦ Real.rpow_pos_of_pos (by
      exact_mod_cast (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top).pos) _
  rw [lSharp_def, mul_pos_iff_of_pos_right hS, norm_pos_iff]

/-- Inverting a unitary character preserves `lSharp`. -/
@[simp] theorem lSharp_inverse (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : ℝ) (hχ : χ.idealShift = 0) :
    χ.inverse.lSharp S x = χ.lSharp S x := by
  rw [lSharp_def, lSharp_def, χ.norm_lFunctionC_inverse_of_idealShift_eq_zero hχ x]

/-- Step recursion for the normalized L-value product:
`lValueProd S (n + 1) = lSharp S (n + 1) ^ 2 * lValueProd S n`. -/
theorem lValueProd_succ (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) :
    χ.lValueProd S (n + 1) = χ.lSharp S (n + 1) ^ 2 * χ.lValueProd S n := by
  let Q : ℝ := ∏ v ∈ S, (v.asIdeal.absNorm : ℝ)
  have hQ_nonneg : 0 ≤ Q := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hQ_rpow :
      (∏ v ∈ S, (v.asIdeal.absNorm : ℝ) ^ (((n : ℝ) + 1) - 1 / 2)) =
        Q ^ (((n : ℝ) + 1) - 1 / 2) :=
    Real.finsetProd_rpow S _ (fun _ _ ↦ Nat.cast_nonneg _) _
  have hQ_sq : (Q ^ (((n : ℝ) + 1) - 1 / 2)) ^ 2 = Q ^ (2 * n + 1) := by
    rw [← Real.rpow_mul_natCast hQ_nonneg, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [lValueProd_def, lValueProd_def, lSharp_def, hQ_rpow, mul_pow, hQ_sq,
    Finset.prod_Icc_succ_top (Nat.succ_pos n)]
  have h_pow : Q ^ ((n + 1) ^ 2) = Q ^ (2 * n + 1) * Q ^ (n ^ 2) := by
    rw [← pow_add]
    congr 1
    ring
  simp only [Q] at h_pow ⊢
  rw [h_pow]
  push_cast
  ring

/-- The integer-indexed extension of `lValueProd`, defined by
`lValueProdInt S e = lValueProd S e.toNat / lValueProd S (-e).toNat`, so that
`lValueProdInt S (-e) = (lValueProdInt S e)⁻¹`. -/
def lValueProdInt (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K))) (e : ℤ) :
    ℝ :=
  χ.lValueProd S e.toNat / χ.lValueProd S (-e).toNat

/-- The defining formula of `lValueProdInt`. -/
theorem lValueProdInt_def (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (e : ℤ) :
    χ.lValueProdInt S e = χ.lValueProd S e.toNat / χ.lValueProd S (-e).toNat :=
  (rfl)

/-- The integer-indexed normalized product at `0` is `1`. -/
@[simp] theorem lValueProdInt_zero (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    χ.lValueProdInt S 0 = 1 := by
  simp [lValueProdInt_def]

/-- At a nonnegative integer `n`, `lValueProdInt S n` agrees with `lValueProd S n`. -/
@[simp] theorem lValueProdInt_natCast (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    χ.lValueProdInt S n = χ.lValueProd S n := by
  simp [lValueProdInt_def]

/-- Negating the integer index inverts `lValueProdInt`. -/
@[simp] theorem lValueProdInt_neg (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (e : ℤ) :
    χ.lValueProdInt S (-e) = (χ.lValueProdInt S e)⁻¹ := by
  rw [lValueProdInt_def, lValueProdInt_def, neg_neg, inv_div]

/-- Inverting a unitary character preserves `lValueProdInt`. -/
@[simp] theorem lValueProdInt_inverse (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (e : ℤ) (hχ : χ.idealShift = 0) :
    χ.inverse.lValueProdInt S e = χ.lValueProdInt S e := by
  simp [lValueProdInt_def, hχ]

/-- The integer-indexed normalized product is positive precisely when none of the L-values at
`1, …, |e|` vanishes. -/
theorem lValueProdInt_pos_iff (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (e : ℤ) :
    0 < χ.lValueProdInt S e ↔ ∀ j ∈ Icc 1 e.natAbs, χ.lFunctionC (j : ℂ) ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp [lValueProd_pos_iff]

/-- Upward recursion for `lValueProdInt` on nonnegative integers. -/
theorem lValueProdInt_succ (χ : Grossencharacter K 𝔪) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) :
    χ.lValueProdInt S (n + 1) = χ.lSharp S (n + 1) ^ 2 * χ.lValueProdInt S n := by
  rw [← Nat.cast_add_one, lValueProdInt_natCast, lValueProdInt_natCast, lValueProd_succ]

/-- Downward recursion for `lValueProdInt` on nonpositive integers: when `L(n + 1, χ) ≠ 0`,
`lValueProdInt S (-n) = lSharp S (n + 1) ^ 2 * lValueProdInt S (-(n + 1))`. -/
theorem lValueProdInt_neg_natCast_eq_mul (χ : Grossencharacter K 𝔪)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hnz : χ.lFunctionC ((n + 1 : ℕ) : ℂ) ≠ 0) :
    χ.lValueProdInt S (-n) = χ.lSharp S (n + 1) ^ 2 * χ.lValueProdInt S (-(n + 1 : ℕ)) := by
  have hpos : 0 < χ.lSharp S (n + 1) ^ 2 := by
    have h := (χ.lSharp_pos_iff S (n + 1)).2 (by push_cast at hnz ⊢; exact hnz)
    exact pow_pos h 2
  rw [lValueProdInt_neg, lValueProdInt_neg, Nat.cast_add_one, lValueProdInt_succ, mul_inv,
    mul_inv_cancel_left₀ hpos.ne']

end TauCeti.LFunctions.Grossencharacter
