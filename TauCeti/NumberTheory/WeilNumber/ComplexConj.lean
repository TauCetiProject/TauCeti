/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Weil numbers of a CM field and complex conjugation

Let `K` be a CM number field with complex conjugation `c`, and let `q > 1` and `w` be natural
numbers. An element `x` of `K` is a Weil `q`-number of weight `w` exactly when `x * c x = q ^ w`.
So the ideal `I` of an integral Weil `q`-number `π` of weight `w` satisfies `I * c I = (q ^ w)`, and
at every prime `v` the multiplicities of `v` and of `c v` in `I` have the sum `w * ord_v q`.

The *slope* of `π` at a prime `v` that contains `q` is `ord_v π / ord_v q`. So the slopes at `v` and
at `c v` have the sum `w`. For example, let `K = ℚ(i)` and `q = 5`. The Weil `5`-number `2 + i` of
weight `1` has slope `1` at the prime `(2 + i)` and slope `0` at `(2 - i)`.

## Main results

* `TauCeti.isWeilNumber_iff_mul_complexConj_eq`: Weil numbers of a CM field in terms of complex
  conjugation, and `TauCeti.isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq` for integers.
* `TauCeti.IsWeilNumber.multiplicity_add_multiplicity_conjPlace`: the multiplicities of `v` and of
  `c v` in the ideal of a Weil `q`-number of weight `w` have the sum `w * ord_v q`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Field K]

/-- An element `x` of a CM field is a Weil `q`-number of weight `n`, for a rational number `q`, if
and only if `1 < q` and the product of `x` and its complex conjugate is `q ^ n`. -/
theorem isWeilNumber_iff_mul_complexConj_eq [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
    {q : ℚ} {n : ℤ} {x : K} :
    IsWeilNumber (q : ℝ) n x ↔ 1 < q ∧ x * complexConj K x = (q : K) ^ n := by
  rw [isWeilNumber_iff_forall_norm_apply_eq, ← Rat.cast_one, Rat.cast_lt]
  refine and_congr_right fun hq ↦ ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  -- Under each embedding `φ`, both conditions say that `‖φ x‖ ^ 2 = q ^ n`.
  have key (φ : K →+* ℂ) :
      ‖φ x‖ = (q : ℝ) ^ ((n : ℝ) / 2) ↔ x * complexConj K x = (q : K) ^ n := by
    have hsq : ((q : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (q : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_intCast]
      norm_num
    rw [← φ.injective.eq_iff, map_mul, complexEmbedding_complexConj, Complex.mul_conj', map_zpow₀,
      map_ratCast, ← sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq0.le _), hsq]
    exact_mod_cast Iff.rfl
  exact ⟨fun h ↦ (key (Classical.arbitrary _)).1 (h _), fun h φ ↦ (key φ).2 h⟩

variable [NumberField K] [IsCMField K]

/-- An integer `π` of a CM number field is a Weil `q`-number of weight `w`, for natural numbers `q`
and `w`, if and only if `1 < q` and the product of `π` and its complex conjugate is `q ^ w`. -/
theorem isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq {q w : ℕ} {π : 𝓞 K} :
    IsWeilNumber (q : ℝ) w (π : K) ↔
      1 < q ∧ π * ringOfIntegersComplexConj K π = (q : 𝓞 K) ^ w := by
  have h := isWeilNumber_iff_mul_complexConj_eq (K := K) (q := q) (n := w) (x := π)
  push_cast at h
  rw [h, Nat.one_lt_cast, RingOfIntegers.ext_iff]
  simp

/-- The multiplicity of `v` in the complex conjugate of an ideal `I` is the multiplicity of the
complex conjugate of `v` in `I`. -/
private theorem multiplicity_complexConj_smul (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) :
    multiplicity v.asIdeal (complexConj K • I) = multiplicity v.conjPlace.asIdeal I := by
  have hc : complexConj K * complexConj K = 1 := by
    ext x
    simp
  have h := multiplicity_map_eq (MulDistribMulAction.toMulEquiv (Ideal (𝓞 K)) (complexConj K))
    (a := complexConj K • v.asIdeal) (b := I)
  simpa [← mul_smul, hc] using h

/-- For a nonzero ideal `I`, the multiplicity of `v` in the product of `I` and its complex conjugate
is the sum of the multiplicities of `v` and of its complex conjugate in `I`. -/
private theorem multiplicity_mul_complexConj_smul (v : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) :
    multiplicity v.asIdeal (I * complexConj K • I) =
      multiplicity v.asIdeal I + multiplicity v.conjPlace.asIdeal I := by
  rw [multiplicity_mul v.prime (.of_prime_left v.prime
    (mul_ne_zero hI ((smul_ne_zero_iff_ne _).2 hI))), multiplicity_complexConj_smul]

/-- Let `π` be a Weil `q`-number of weight `w` in the ring of integers of a CM number field, for
natural numbers `q` and `w`. At every prime `v`, the multiplicities of `v` and of its complex
conjugate in `(π)` have the sum `w * ord_v q`. -/
theorem IsWeilNumber.multiplicity_add_multiplicity_conjPlace {q w : ℕ} {π : 𝓞 K}
    (h : IsWeilNumber (q : ℝ) w (π : K)) (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (Ideal.span {π}) +
        multiplicity v.conjPlace.asIdeal (Ideal.span {π}) =
      w * multiplicity v.asIdeal (Ideal.span {(q : 𝓞 K)}) := by
  have hπ : Ideal.span {π} ≠ 0 := by
    simpa using h.ne_zero
  rw [← multiplicity_mul_complexConj_smul v hπ, ← map_ringOfIntegersComplexConj_eq_smul,
    Ideal.map_span, Set.image_singleton, RingHom.coe_coe, Ideal.span_singleton_mul_span_singleton,
    (isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq.1 h).2, ← Ideal.span_singleton_pow,
    multiplicity_pow v.prime]

end TauCeti
