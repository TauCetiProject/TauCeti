/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Decomposition

/-!
# The rank-one calculation in the Serre half algebra

Let `H` be the Serre half algebra (`TauCeti.HalfSerre`), fix a simple root `i`, and put
`t = qᵢ = q^(dᵢ)`, so that `χ i i = t²`. On an element `x` of degree `β`, with `m = ⟨β, hᵢ⟩`, the
diagonal scaling `σᵢ` acts by `t^m`, and the braided adjoint action `eᵢ = ad θᵢ` and the left skew
derivative `Lᵢ` satisfy

  `Lᵢ (eᵢ x) - t² eᵢ (Lᵢ x) = (1 - t^(2m)) x`,

the rank-one relation `[eᵢ, fᵢ] = (kᵢ - kᵢ⁻¹) / (t - t⁻¹)` for `fᵢ = t^(2 - m) / (t - t⁻¹) Lᵢ`.
Consequently, if `Lᵢ x = 0` and `r` is maximal with `eᵢ^r x ≠ 0`, then
`Lᵢ (eᵢ^(r + 1) x) = t^r [r + 1]_t (1 - t^(2(m + r))) eᵢ^r x` vanishes, which forces `m = -r ≤ 0`
when `t` is not a root of unity. This is the step of the proof of the Serre presentation theorem
that bounds the degrees of primitive elements.

The statements use the eigenvalue of `σᵢ` instead of a grading, so they apply to any element on
which `σᵢ` acts by `t^m`.

## Main results

* `TauCeti.halfSerreRemove_halfSerreAd`: `Lᵢ (ad θᵢ x) = t² ad θᵢ (Lᵢ x) + x - σᵢ² x`.
* `TauCeti.halfSerreRemove_halfSerreAd_iterate_succ`: if `Lᵢ x = 0` and `σᵢ x = t^m x`, then
  `Lᵢ (eᵢ^(n + 1) x) = t^n [n + 1]_t (1 - t^(2(m + n))) eᵢ^n x`.
* `TauCeti.eq_neg_of_halfSerreRemove_eq_zero_of_halfSerreAd_iterate`: if moreover
  `eᵢ^r x ≠ 0 = eᵢ^(r + 1) x` and `t` is not a root of unity, then `m = -r`.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemma 6.5.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.4 and §33.1.
-/

public section

noncomputable section

namespace TauCeti

open Finset QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable {D : CartanDatum I X Y} {q : K}

variable [DecidableEq I]
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- **The rank-one commutation relation**:
`Lᵢ (ad θᵢ x) = χ i i ad θᵢ (Lᵢ x) + x - σᵢ (σᵢ x)`. On an element where `σᵢ` acts by `t^m`, with
`χ i i = t²`, this is `Lᵢ eᵢ x - t² eᵢ Lᵢ x = (1 - t^(2m)) x`. -/
theorem halfSerreRemove_halfSerreAd (i : I) (x : HalfSerre D q) :
    halfSerreRemove D q hfac i (halfSerreAd D q i x) =
      cartanBraiding D q i i • halfSerreAd D q i (halfSerreRemove D q hfac i x) + x -
        halfSerreScale D q (cartanBraiding D q i)
          (halfSerreScale D q (cartanBraiding D q i) x) := by
  simp only [halfSerreAd_apply, map_sub, SigmaDerivation.leibniz, halfSerreScale_generator,
    halfSerreRemove_generator, ↓reduceIte, halfSerreRemove_halfSerreScale, smul_sub,
    smul_mul_assoc, mul_one, one_mul]
  abel

/-- The recursion of the lowering coefficients `(1 + χ + ⋯ + χⁿ) (1 - s² χⁿ)`. -/
private theorem lowering_coeff_succ (χ s : K) (n : ℕ) :
    χ * ((∑ k ∈ range (n + 1), χ ^ k) * (1 - s ^ 2 * χ ^ n)) + 1 -
        χ ^ (n + 1) * s * (χ ^ (n + 1) * s) =
      (∑ k ∈ range (n + 1 + 1), χ ^ k) * (1 - s ^ 2 * χ ^ (n + 1)) := by
  have h : ∑ k ∈ range (n + 1), χ ^ k + χ ^ (n + 1) = χ * ∑ k ∈ range (n + 1), χ ^ k + 1 := by
    rw [← sum_range_succ, geom_sum_succ]
  rw [sum_range_succ _ (n + 1)]
  linear_combination -h

/-- **Lowering an adjoint string.** If `Lᵢ x = 0` and `σᵢ x = s x`, then, with `χ = χ i i`,
`Lᵢ (eᵢ^(n + 1) x) = (1 + χ + ⋯ + χⁿ) (1 - s² χⁿ) eᵢ^n x`. For `χ = t²` and `s = t^m` the
coefficient is `t^n [n + 1]_t (1 - t^(2(m + n)))`. -/
theorem halfSerreRemove_halfSerreAd_iterate_succ {i : I} {s : K} {x : HalfSerre D q}
    (hL : halfSerreRemove D q hfac i x = 0)
    (hσ : halfSerreScale D q (cartanBraiding D q i) x = s • x) (n : ℕ) :
    halfSerreRemove D q hfac i ((halfSerreAd D q i)^[n + 1] x) =
      ((∑ k ∈ range (n + 1), cartanBraiding D q i i ^ k) *
        (1 - s ^ 2 * cartanBraiding D q i i ^ n)) • (halfSerreAd D q i)^[n] x := by
  induction n with
  | zero =>
    rw [Function.iterate_one, halfSerreRemove_halfSerreAd, hL, map_zero, smul_zero, zero_add, hσ,
      map_smul, hσ]
    simp only [Function.iterate_zero_apply, zero_add, sum_range_one, pow_zero]
    module
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1), halfSerreRemove_halfSerreAd, ih, map_smul,
      ← Function.iterate_succ_apply' (halfSerreAd D q i),
      halfSerreScale_halfSerreAd_iterate_of_eq_smul i hσ, map_smul,
      halfSerreScale_halfSerreAd_iterate_of_eq_smul i hσ, ← lowering_coeff_succ]
    module

/-- **The rank-one bound.** Let `t = qᵢ` not be a root of unity, let `Lᵢ x = 0` and
`σᵢ x = t^m x`, and let `r` be maximal with `eᵢ^r x ≠ 0`. Then `m = -r`; in particular `m ≤ 0`. -/
theorem eq_neg_of_halfSerreRemove_eq_zero_of_halfSerreAd_iterate {i : I} {m : ℤ}
    {x : HalfSerre D q}
    (ht : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hL : halfSerreRemove D q hfac i x = 0)
    (hσ : halfSerreScale D q (cartanBraiding D q i) x = (q ^ D.symmetrizer i) ^ m • x) {r : ℕ}
    (hr : (halfSerreAd D q i)^[r] x ≠ 0) (hr' : (halfSerreAd D q i)^[r + 1] x = 0) :
    m = -r := by
  have h := halfSerreRemove_halfSerreAd_iterate_succ hfac hL hσ r
  rw [hr', map_zero, eq_comm, smul_eq_zero] at h
  have hcoeff := h.resolve_right hr
  rw [cartanBraiding_self] at hcoeff
  generalize q ^ D.symmetrizer i = t at ht hcoeff
  have hsum : ∑ k ∈ range (r + 1), (t ^ 2) ^ k = t ^ r * quantumInteger t ((r : ℤ) + 1) := by
    rw [← sum_range_pow_two_mul_eq_pow_mul_quantumInteger ht.sub_inv_ne_zero]
    simp [pow_mul]
  rw [hsum] at hcoeff
  have hint : quantumInteger t ((r : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero ht (by omega)
  have hpow : t ^ (2 * (m + r)) = 1 := by
    have h1 : 1 - (t ^ m) ^ 2 * (t ^ 2) ^ r = 0 := by
      simpa [ht.ne_zero, hint] using hcoeff
    have e : t ^ (2 * (m + r)) = (t ^ m) ^ 2 * (t ^ 2) ^ r := by
      rw [mul_add, zpow_add₀ ht.ne_zero, mul_comm (2 : ℤ) m, zpow_mul, ← pow_mul,
        show (2 : ℤ) * r = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      norm_cast
    rw [e]
    linear_combination -h1
  have := ht.zpow_injective (hpow.trans (zpow_zero t).symm)
  omega

end TauCeti
