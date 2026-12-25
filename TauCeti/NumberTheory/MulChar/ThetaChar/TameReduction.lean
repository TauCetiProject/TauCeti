/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Evaluating a power of a character on the image of `thetaCharMulEquiv`

Let `k` be a finite field with `q` elements, `T` a multiplicative character of a nontrivial
commutative `k`-algebra `K` that is injective on `kˣ`, and `χ` a character of `k`. If `T z` is the
`a`-th power of the standard primitive `(q ^ f - 1)`-st root of unity in `ℂ` and
`z ^ (1 + q + ⋯ + q ^ (f - 1))` is a `u ∈ k`, then `T ^ a` takes the value `χ u` at
`T.thetaCharMulEquiv hT χ` (`MulChar.pow_apply_thetaCharMulEquiv_of_pow_geom_sum_eq`).

`MulChar.pow_apply_thetaCharMulEquiv_of_valuation_pow_geom_sum_sub_lt_one` derives the hypothesis
on `z` from a congruence: `z` is the image `φ t` of an integral element `t` under a map `φ` that
kills the maximal ideal of a valuation subring, and `t ^ (1 + q + ⋯ + q ^ (f - 1))` is congruent
to a lift of `u` modulo that maximal ideal.

## Main results

* `MulChar.pow_apply_thetaCharMulEquiv_of_pow_geom_sum_eq`: from
  `z ^ (1 + q + ⋯ + q ^ (f - 1)) = u`.
* `MulChar.pow_apply_thetaCharMulEquiv_of_valuation_pow_geom_sum_sub_lt_one`: from a congruence
  modulo the maximal ideal of a valuation subring.

Adapted from the final character calculation of `New.GaloisRep.IsTameExponent.pow_apply_charName`
in `src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MulChar

/-- If `T z` is the `a`-th power of the standard primitive `(q ^ f - 1)`-st root of unity, where
`q` is the cardinality of `k`, and `z ^ (1 + q + ⋯ + q ^ (f - 1)) = u`, then
`(T ^ a) (thetaCharMulEquiv χ) = χ u`. -/
theorem pow_apply_thetaCharMulEquiv_of_pow_geom_sum_eq
    {k K : Type*} [Field k] [Finite k] [CommRing K] [Nontrivial K] [Algebra k K]
    (T : MulChar K ℂ) (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) (χ : MulChar k ℂ)
    {f a : ℕ} (hf : f ≠ 0) {z : K} {u : k}
    (hz : T z = Complex.exp (2 * Real.pi * Complex.I / (Nat.card k ^ f - 1 : ℕ)) ^ a)
    (hres : z ^ (∑ i ∈ Finset.range f, Nat.card k ^ i) = algebraMap k K u) :
    (T ^ a) (algebraMap k K (T.thetaCharMulEquiv hT χ)) = χ u := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hN : Nat.card k ^ f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf hq)
  have hsum : Nat.card k ^ f - 1 = (Nat.card k - 1) * ∑ i ∈ Finset.range f, Nat.card k ^ i := by
    rw [mul_comm, geom_sum_mul_of_one_le hq.le]
  let x := T.thetaCharMulEquiv hT χ
  have hx : algebraMap k K (x : k) ^ (Nat.card k - 1) = 1 :=
    ((algebraMap k K : k →* K).comp (Units.coeHom k)).apply_pow_eq_one_of_card_eq
      (Nat.card_units k) x
  have hpair := T.thetaChar_apply_pow hx hN hsum hz
  rw [hres, T.thetaChar_thetaCharMulEquiv hT χ u] at hpair
  exact hpair.symm

/-- Let `φ : integralClosure R Ω →ₐ[R] F` vanish on the elements of valuation `< 1` for a
valuation subring `A` of `Ω`. If `T (φ t)` is the `a`-th power of the standard primitive
`(q ^ f - 1)`-st root of unity, and `t ^ (1 + q + ⋯ + q ^ (f - 1)) - x` has valuation `< 1` for an
`x : R` whose image in `F` is that of `u ∈ k`, then `(T ^ a) (thetaCharMulEquiv χ) = χ u`. -/
theorem pow_apply_thetaCharMulEquiv_of_valuation_pow_geom_sum_sub_lt_one
    {R Ω k F : Type*} [CommRing R] [Field Ω] [Algebra R Ω] [Field k] [Finite k]
    [CommRing F] [Nontrivial F] [Algebra R F] [Algebra k F] {A : ValuationSubring Ω}
    (T : MulChar F ℂ) (hT : ∀ x : kˣ, T (algebraMap k F x) = 1 → x = 1)
    (χ : MulChar k ℂ) {f a : ℕ} (hf : f ≠ 0) {u : k} {x : R}
    (hx : algebraMap R F x = algebraMap k F u)
    (φ : integralClosure R Ω →ₐ[R] F)
    (hφ : ∀ z : integralClosure R Ω, A.valuation (z : Ω) < 1 → φ z = 0)
    (t : integralClosure R Ω)
    (ht : T (φ t) = Complex.exp (2 * Real.pi * Complex.I / (Nat.card k ^ f - 1 : ℕ)) ^ a)
    (hcongr : A.valuation ((t : Ω) ^ (∑ i ∈ Finset.range f, Nat.card k ^ i) -
      algebraMap R Ω x) < 1) :
    (T ^ a) (algebraMap k F (T.thetaCharMulEquiv hT χ)) = χ u := by
  -- `φ` kills `t ^ (∑ q ^ i) - x`, whose image in `Ω` is the element of `hcongr`.
  have hz := hφ (t ^ (∑ i ∈ Finset.range f, Nat.card k ^ i) -
    algebraMap R (integralClosure R Ω) x)
    (by rwa [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_algebraMap])
  have hres : φ t ^ (∑ i ∈ Finset.range f, Nat.card k ^ i) = algebraMap k F u := by
    rw [map_sub, map_pow, φ.commutes, hx, sub_eq_zero] at hz
    exact hz
  exact T.pow_apply_thetaCharMulEquiv_of_pow_geom_sum_eq hT χ hf ht hres

end MulChar
