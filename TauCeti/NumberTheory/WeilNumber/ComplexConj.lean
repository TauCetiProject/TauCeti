/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Weil numbers and complex conjugation

Let `K` be a CM number field with complex conjugation `c`, and let `q > 1` and `w` be natural
numbers. An element `x` of `K` is a Weil `q`-number of weight `w` exactly when `x * c x = q ^ w`.
Similarly, let `Ω` be a normal algebraic extension of `ℚ`, such as `ℚ^al`, and let `c` be the
complex conjugation of an embedding `ι : Ω → ℂ`. Then `x ∈ Ω` is a Weil `q`-number of weight
`w` exactly when every Galois conjugate `y` of `x` satisfies `y * c y = q ^ w`.

In a CM field, the ideal `I` of an integral Weil `q`-number `π` of weight `w` satisfies
`I * c I = (q ^ w)`, and at every prime `v` the multiplicities of `v` and of `c v` in `I` have the
sum `w * ord_v q`.

The *slope* of `π` at a prime `v` that contains `q` is `ord_v π / ord_v q`. So the slopes at `v` and
at `c v` have the sum `w`. For example, let `K = ℚ(i)` and `q = 5`. The Weil `5`-number `2 + i` of
weight `1` has slope `1` at the prime `(2 + i)` and slope `0` at `(2 - i)`.

## Main results

* `TauCeti.isWeilNumber_iff_mul_complexConj_eq`: Weil numbers of a CM field in terms of complex
  conjugation, and `TauCeti.isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq` for integers.
* `TauCeti.isWeilNumber_iff_forall_mul_apply_eq`: Weil numbers of a normal algebraic extension of
  `ℚ` in terms of one complex conjugation and the Galois conjugates.
* `TauCeti.IsWeilNumber.multiplicity_add_multiplicity_conjPlace`: the multiplicities of `v` and of
  `c v` in the ideal of a Weil `q`-number of weight `w` have the sum `w * ord_v q`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Polynomial
open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Field K]

/-- If an embedding `φ` sends `z` to `‖φ y‖ ^ 2`, then for a positive rational number `q`,
`‖φ y‖ = q ^ (n / 2)` exactly when `z = q ^ n`. -/
private theorem norm_eq_rpow_iff_of_apply_eq {F : Type*} [Field F] (φ : F →+* ℂ) {q : ℚ} {n : ℤ}
    (hq : (0 : ℝ) < q) {y z : F} (h : φ z = (‖φ y‖ : ℂ) ^ 2) :
    ‖φ y‖ = (q : ℝ) ^ ((n : ℝ) / 2) ↔ z = (q : F) ^ n := by
  rw [← φ.injective.eq_iff, h, map_zpow₀, map_ratCast,
    ← sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq.le _), Real.rpow_div_two_sq hq.le,
    Real.rpow_intCast]
  exact_mod_cast Iff.rfl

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
      ‖φ x‖ = (q : ℝ) ^ ((n : ℝ) / 2) ↔ x * complexConj K x = (q : K) ^ n :=
    norm_eq_rpow_iff_of_apply_eq φ hq0 (by simp [Complex.mul_conj'])
  exact ⟨fun h ↦ (key (Classical.arbitrary _)).1 (h _), fun h φ ↦ (key φ).2 h⟩

/-- Let `Ω` be a normal algebraic extension of `ℚ` and `c` the complex conjugation of an embedding
`ι : Ω →+* ℂ`. An element `x` of `Ω` is a Weil `q`-number of weight `n`, for a rational number
`q`, if and only if `1 < q` and every Galois conjugate `y` of `x` satisfies `y * c y = q ^ n`. -/
theorem isWeilNumber_iff_forall_mul_apply_eq {Ω : Type*} [Field Ω] [CharZero Ω] [Normal ℚ Ω]
    {ι : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (hc : ComplexEmbedding.IsConj ι c) {q : ℚ} {n : ℤ} {x : Ω} :
    IsWeilNumber (q : ℝ) n x ↔ 1 < q ∧ ∀ g : Gal(Ω/ℚ), g x * c (g x) = (q : Ω) ^ n := by
  rw [isWeilNumber_iff_forall_norm_apply_eq, ← Rat.cast_one, Rat.cast_lt]
  refine and_congr_right fun hq ↦ ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  -- Under `ι`, `y * c y` is `‖ι y‖ ^ 2`, so both conditions say that `‖ι y‖ ^ 2 = q ^ n`.
  have key (y : Ω) : ‖ι y‖ = (q : ℝ) ^ ((n : ℝ) / 2) ↔ y * c y = (q : Ω) ^ n :=
    norm_eq_rpow_iff_of_apply_eq ι hq0 (hc.apply_mul_apply y)
  refine ⟨fun h g ↦ (key _).1 (h (ι.comp (g : Ω →+* Ω))), fun h φ ↦ ?_⟩
  -- Every embedding sends `x` to a root of its minimal polynomial, which is the image under `ι`
  -- of a Galois conjugate of `x`.
  have hφ : φ x ∈ ι.toRatAlgHom '' (minpoly ℚ x).rootSet Ω := by
    rw [(Normal.splits inferInstance x).image_rootSet, mem_rootSet',
      Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective, ← RingHom.toRatAlgHom_apply,
      aeval_algHom_apply, minpoly.aeval, map_zero]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), rfl⟩
  obtain ⟨y, hy, hyφ⟩ := hφ
  obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (mem_rootSet'.mp hy).2
  rw [← hyφ]
  exact (key _).2 (h g)

/-- An integer `π` of a CM number field is a Weil `q`-number of weight `w`, for natural numbers `q`
and `w`, if and only if `1 < q` and the product of `π` and its complex conjugate is `q ^ w`. -/
theorem isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq [CharZero K] [IsCMField K]
    [Algebra.IsIntegral ℚ K] {q w : ℕ} {π : 𝓞 K} :
    IsWeilNumber (q : ℝ) w (π : K) ↔
      1 < q ∧ π * ringOfIntegersComplexConj K π = (q : 𝓞 K) ^ w := by
  have h := isWeilNumber_iff_mul_complexConj_eq (K := K) (q := q) (n := w) (x := π)
  push_cast at h
  rw [h, Nat.one_lt_cast, RingOfIntegers.ext_iff]
  simp

variable [NumberField K] [IsCMField K]

/-- Let `π` be a Weil `q`-number of weight `w` in the ring of integers of a CM number field, for
natural numbers `q` and `w`. At every prime `v`, the multiplicities of `v` and of its complex
conjugate in `(π)` have the sum `w * ord_v q`. -/
theorem IsWeilNumber.multiplicity_add_multiplicity_conjPlace {q w : ℕ} {π : 𝓞 K}
    (h : IsWeilNumber (q : ℝ) w (π : K)) (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal (Ideal.span {π}) +
        multiplicity v.conjPlace.asIdeal (Ideal.span {π}) =
      w * multiplicity v.asIdeal (Ideal.span {(q : 𝓞 K)}) := by
  have hmul : Ideal.span {π} * complexConj K • Ideal.span {π} = Ideal.span {(q : 𝓞 K)} ^ w := by
    rw [← map_ringOfIntegersComplexConj_eq_smul]
    simp [Ideal.map_span, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow,
      (isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq.1 h).2]
  rw [← v.multiplicity_mul_complexConj_smul (Ideal.span {π}), hmul, multiplicity_pow v.prime]

end TauCeti
