/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Signed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.QuantumGroups.QuantumInteger.Gaussian
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas

/-!
# The `q`-Lucas theorem for an integer upper index

The Gaussian binomial `[n k]_t` with an integer upper index `n` is, for `t = v²`, the product of
`v^(k(n-k))` and the value at `v` of the signed Laurent Gaussian
`TauCeti.signedLaurentQuantumBinomial`. This file proves this comparison and uses it to transfer the
quantum Lucas theorem to the standard parameter. If `ζ` is a primitive `m`-th root of unity in a
field, `n = n₁ m + n₀` with `n₁ ∈ ℤ` and `0 ≤ n₀ < m`, and `k = k₁ m + k₀` with `0 ≤ k₀ < m`, then

`[n k]_ζ = binom(n₁, k₁) [n₀ k₀]_ζ`.

In the standard parameter there is no additional sign or power of `ζ`.

## Main results

* `TauCeti.signedGaussianBinomial_sq`: the comparison of the two parameters, over a commutative
  ring.
* `TauCeti.signedGaussianBinomial_mul_add_mul_add`: the `q`-Lucas theorem.

## References

* S. Formichella and A. Straub, *Gaussian binomial coefficients with negative arguments*,
  arXiv:1802.02684, Theorem 1.7.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- The comparison of the two parameters in a field. -/
private theorem signedGaussianBinomial_sq_of_field (v : Kˣ) (n : ℤ) (k : ℕ) :
    signedGaussianBinomial (v ^ 2) n k =
      (v : K) ^ (k * (n - k) : ℤ) * laurentEval v (signedLaurentQuantumBinomial n k) := by
  have hv := v.ne_zero
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, signedGaussianBinomial_natCast,
      signedLaurentQuantumBinomial_natCast, laurentEval_laurentQuantumBinomial,
      Units.val_pow_eq_pow_val, gaussianBinomial_sq hv]
    rcases le_or_gt k m with h | h
    · rw [← Nat.cast_sub h, ← Nat.cast_mul, zpow_natCast]
    · simp [quantumBinomial_eq_zero_of_lt _ h]
  · have hchoose : (2 * k.choose 2 : ℤ) = k * (k - 1) := by
      rcases k with _ | k
      · simp
      · have h := Nat.two_mul_choose_two (k + 1)
        rw [Nat.add_sub_cancel] at h
        rw [Nat.cast_succ, add_sub_cancel_right]
        exact_mod_cast h
    have hexp : (v : K) ^ (k * (-((m : ℤ) + 1) - k) : ℤ) =
        ((v : K) ^ 2) ^ (-((m + 1) * k + k.choose 2 : ℤ)) * (v : K) ^ (k * m) := by
      rw [← zpow_natCast (v : K) 2, ← zpow_mul, ← zpow_natCast (v : K) (k * m), ← zpow_add₀ hv]
      congr 1
      push_cast
      linear_combination hchoose
    rw [Int.negSucc_eq, signedGaussianBinomial_neg_succ, signedLaurentQuantumBinomial_neg_succ,
      map_mul, map_pow, map_neg, map_one, laurentEval_laurentQuantumBinomial,
      Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, gaussianBinomial_sq hv, Nat.add_sub_cancel, hexp]
    ring

/-- Evaluation at `v` sends the square of the Laurent variable to `v²`. -/
private theorem units_map_laurentEval_genericUnit_sq {R : Type*} [CommRing R] (v : Rˣ) :
    Units.map (laurentEval (R := ℤ) v : LaurentPolynomial ℤ →* R)
      (LaurentPolynomial.genericUnit ℤ ^ 2) = v ^ 2 :=
  Units.ext <| by
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val, map_pow,
      LaurentPolynomial.genericUnit_val, laurentEval_T_one]

/-- **Comparison of the two parameters**: for a unit `v` of a commutative ring and every integer
`n`, `[n k]_(v²) = v^(k(n-k)) [n choose k]_v`, where the right side is the signed Laurent Gaussian
at `v`. -/
theorem signedGaussianBinomial_sq {R : Type*} [CommRing R] (v : Rˣ) (n : ℤ) (k : ℕ) :
    signedGaussianBinomial (v ^ 2) n k =
      ((v ^ (k * (n - k) : ℤ) : Rˣ) : R) * laurentEval v (signedLaurentQuantumBinomial n k) := by
  -- The identity holds for the Laurent variable, because it holds at all units of fields.
  have h : signedGaussianBinomial (LaurentPolynomial.genericUnit ℤ ^ 2) n k =
      LaurentPolynomial.T (k * (n - k)) * signedLaurentQuantumBinomial n k :=
    eq_of_forall_laurentEval_eq fun K _ u _ ↦ by
      rw [map_signedGaussianBinomial, units_map_laurentEval_genericUnit_sq,
        signedGaussianBinomial_sq_of_field, map_mul, laurentEval_T, Units.val_zpow_eq_zpow_val]
  rw [← units_map_laurentEval_genericUnit_sq, ← map_signedGaussianBinomial, h, map_mul,
    laurentEval_T]

/-- **The `q`-Lucas theorem for an integer upper index.** Let `ζ` be a primitive `m`-th root of
unity in a field, `n₀ < m` and `k₀ < m`. Then for every integer `n₁` and natural number `k₁`,
`[n₁ m + n₀ k₁ m + k₀]_ζ = binom(n₁, k₁) [n₀ k₀]_ζ`. The factor `binom(n₁, k₁)` is the integer
`Ring.choose n₁ k₁`, cast to the field as in `TauCeti.signedGaussianBinomial_one`. -/
theorem signedGaussianBinomial_mul_add_mul_add {ζ : Kˣ} {m : ℕ} (hζ : IsPrimitiveRoot (ζ : K) m)
    (n₁ : ℤ) (k₁ : ℕ) {n₀ k₀ : ℕ} (hn₀ : n₀ < m) (hk₀ : k₀ < m) :
    signedGaussianBinomial ζ (n₁ * m + n₀) (k₁ * m + k₀ : ℕ) =
      ((Ring.choose n₁ k₁ : ℤ) : K) * gaussianBinomial (ζ : K) n₀ k₀ := by
  -- Both sides are compared in an algebraic closure, where `ζ` has a square root `v`.
  let f := algebraMap K (AlgebraicClosure K)
  refine f.injective ?_
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (f ζ) two_pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact (map_ne_zero f).2 ζ.ne_zero (by simpa using hw.symm)
  let v := Units.mk0 w hw0
  have hw' : (v : AlgebraicClosure K) ^ 2 = f ζ := by simpa [v] using hw
  have hv : v ^ 2 = Units.map (f : K →* AlgebraicClosure K) ζ := Units.ext (by simpa using hw')
  have hprim : IsPrimitiveRoot ((v : AlgebraicClosure K) ^ 2) m := by
    rw [hw']
    exact hζ.map_of_injective f.injective
  have hG := gaussianBinomial_sq v.ne_zero n₀ k₀
  rw [map_signedGaussianBinomial, map_mul, map_intCast, map_gaussianBinomial, ← hv,
    signedGaussianBinomial_sq, Units.val_zpow_eq_zpow_val,
    laurentEval_signedLaurentQuantumBinomial_mul_add_mul_add hprim n₁ k₁
      hn₀ hk₀, ← hw', hG]
  rcases le_or_gt k₀ n₀ with h | h
  · obtain ⟨c, hc⟩ : ∃ c : ℤ, (k₁ : ℤ) * (1 - k₁) = 2 * c := by
      obtain ⟨c, hc⟩ := Int.even_mul_pred_self k₁
      exact ⟨-c, by linear_combination -hc⟩
    have hexp : (v : AlgebraicClosure K) ^
          (((k₁ * m + k₀ : ℕ) : ℤ) * (n₁ * m + n₀ - (k₁ * m + k₀ : ℕ))) *
        (v : AlgebraicClosure K) ^ ((m : ℤ) * (k₁ * n₀ - n₁ * k₀) + (n₁ + 1) * k₁ * m ^ 2) =
        (v : AlgebraicClosure K) ^ (k₀ * (n₀ - k₀)) := by
      rw [← zpow_add₀ v.ne_zero, ← zpow_natCast]
      -- As `v ^ (2 * m) = 1`, a power of `v` only depends on the exponent modulo `2 * m`.
      refine zpow_eq_zpow_of_modEq (n := 2 * m) (by rw [pow_mul, hprim.pow_eq_one])
        (Int.modEq_iff_dvd.2 ⟨m * (k₁ * n₁ + c) + k₁ * (n₀ - k₀), ?_⟩).symm
      push_cast [Nat.cast_sub h]
      linear_combination (m : ℤ) ^ 2 * hc
    rw [← hexp]
    ring
  · simp [quantumBinomial_eq_zero_of_lt _ h]

end TauCeti
