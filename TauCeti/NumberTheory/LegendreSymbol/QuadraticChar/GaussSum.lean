/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.ExponentialSum.Quadratic
public import TauCeti.NumberTheory.GaussSum.Canonical
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.GaussSum.HasseDavenport
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Quadratic exponential sums and quadratic Gauss sums

The quadratic exponential sum of an additive character `ψ` is `S(a) = ∑_x ψ(a x²)`
(`TauCeti.quadraticExpSum`, in `TauCeti.NumberTheory.ExponentialSum.Quadratic`).

Let `F` be a finite field of odd characteristic, `χ` its quadratic character, read in `R` through
`ℤ → R`, and `ψ` a nontrivial additive character of `F` with values in an integral domain `R`.
Grouping the terms of `S(c)` by `a = c x²`, which has `1 + χ(c a)` preimages `x`, turns the sum
into `∑_a χ(c a) ψ(a)`, since `ψ` sums to zero. For `c ≠ 0`, multiplicativity of `χ` then gives
`S(c) = χ(c) g(χ, ψ)` with the Gauss sum `g(χ, ψ)`. Thus `S(1) = g(χ, ψ)`, `S(c) = χ(c) S(1)`, and
`S(1)² = χ(-1) q` with `q = #F`. The file also records `∑_a χ(a) ψ(a b) = χ(b) S(1)` for every `b`.

These identities, together with `∑_x χ(c - x²) = -χ(-1)` for `c ≠ 0`
(`TauCeti.sum_quadraticChar_sub_sq`), are the inputs of Ghosh and Sarnak's point counts on
Markoff surfaces over `𝔽_p`.

Over a prime field `𝔽_p` (`p ≠ 2`), this expresses the canonical quadratic Gauss sum `g(η_{𝔽_p})`
as `∑ r < p, exp(2πi r² / p)`, whose exact value `(1 + i) / 2 · (1 + (-i) ^ p) √p` is evaluated
by `TauCeti.sum_range_cexp_two_pi_I_sq_div` (`TauCeti.gauss_quadraticChar_zmod`). Lifting from
`𝔽_p` to a general finite field `F` of cardinality `q = p ^ f` via the Hasse–Davenport relation
(`MulChar.gauss_liftNorm`) and `MulChar.liftNorm_quadraticChar` yields the explicit sign of the
canonical quadratic Gauss sum over every finite field of odd characteristic:
`g(η_F) = (-1) ^ (f - 1) · (ε_p √p) ^ f`, where `ε_p = 1` for `p ≡ 1 (mod 4)` and `ε_p = i` for
`p ≡ 3 (mod 4)` (`TauCeti.gauss_quadraticChar`).

## Main results

* `TauCeti.quadraticExpSum_eq_quadraticChar_mul_gaussSum`: `S(c) = χ(c) g(χ, ψ)` for `c ≠ 0`.
* `TauCeti.quadraticExpSum_one_eq_gaussSum`: `S(1) = g(χ, ψ)`.
* `TauCeti.quadraticExpSum_eq_quadraticChar_mul`: `S(c) = χ(c) S(1)` for `c ≠ 0`, in every
  characteristic.
* `TauCeti.quadraticExpSum_one_sq`: `S(1)² = χ(-1) q`.
* `TauCeti.sum_quadraticChar_mul_addChar_mul`: `∑_a χ(a) ψ(a b) = χ(b) S(1)`.
* `TauCeti.gauss_quadraticChar_zmod`: evaluation of the canonical quadratic Gauss sum over `ZMod p`
  for an odd prime `p`.
* `TauCeti.gauss_quadraticChar`: evaluation of the canonical quadratic Gauss sum over any finite
  field of odd characteristic.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 6 and
  Chapter 11, §4.
* A. Ghosh and P. Sarnak, *Integral points on Markoff type cubic surfaces*, §6, proof of
  Lemma 6.4.
* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 5, §5.2.
-/

public section

open Finset

namespace TauCeti

section QuadraticExpSum

variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]

/-- **The quadratic exponential sum is a twisted Gauss sum**: for a nontrivial additive character
`ψ` of a finite field of odd characteristic with values in an integral domain `R` and `c ≠ 0`,
`S(c) = χ(c) g(χ, ψ)`, with the quadratic character `χ` read in `R`. -/
theorem quadraticExpSum_eq_quadraticChar_mul_gaussSum (hF : ringChar F ≠ 2) {ψ : AddChar F R}
    (hψ : ψ ≠ 1) {c : F} (hc : c ≠ 0) :
    quadraticExpSum ψ c =
      quadraticChar F c * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ := by
  -- Group `x` by `a = c x²`, which has `1 + χ(c a)` preimages, and use `∑_a ψ(a) = 0`.
  rw [quadraticExpSum_def, sum_comp_mul_sq hF hc fun a ↦ ψ a, gaussSum, mul_sum]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul, sum_add_distrib,
    AddChar.sum_eq_zero_of_ne_one hψ, zero_add, map_mul, Int.cast_mul, mul_assoc,
    MulChar.ringHomComp_apply, eq_intCast]

/-- **The quadratic exponential sum is a Gauss sum**: for a nontrivial additive character `ψ` of a
finite field of odd characteristic with values in an integral domain `R`, `S(1) = g(χ, ψ)`, with
the quadratic character `χ` read in `R`. -/
theorem quadraticExpSum_one_eq_gaussSum (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    quadraticExpSum ψ 1 = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ := by
  rw [quadraticExpSum_eq_quadraticChar_mul_gaussSum hF hψ one_ne_zero, map_one, Int.cast_one,
    one_mul]

/-- **Twisting a quadratic exponential sum by the quadratic character**: for a nontrivial
additive character `ψ` of a finite field with values in an integral domain and `c ≠ 0`,
`S(c) = χ(c) S(1)`. -/
theorem quadraticExpSum_eq_quadraticChar_mul {ψ : AddChar F R} (hψ : ψ ≠ 1) {c : F}
    (hc : c ≠ 0) : quadraticExpSum ψ c = quadraticChar F c * quadraticExpSum ψ 1 := by
  rcases eq_or_ne (ringChar F) 2 with hF | hF
  · -- In characteristic `2`, `x ↦ x²` is a bijection, so `S(a) = ∑_y ψ(a y) = 0` for `a ≠ 0`.
    have : CharP F 2 := ringChar.of_eq hF
    have h0 {a : F} (ha : a ≠ 0) : quadraticExpSum ψ a = 0 := by
      rw [quadraticExpSum_def, Fintype.sum_bijective (frobenius F 2)
        (Finite.injective_iff_bijective.mp (frobenius_inj F 2)) _ (fun y ↦ ψ (a * y))
        fun x ↦ by rw [frobenius_def]]
      simpa only [AddChar.mulShift_apply] using
        AddChar.sum_eq_zero_of_ne_one (AddChar.IsPrimitive.of_ne_one hψ ha)
    rw [h0 hc, h0 one_ne_zero, mul_zero]
  rw [quadraticExpSum_eq_quadraticChar_mul_gaussSum hF hψ hc,
    quadraticExpSum_one_eq_gaussSum hF hψ]

/-- **The square of the quadratic Gauss sum**: for a nontrivial additive character `ψ` of a
finite field of odd characteristic with `q` elements, with values in an integral domain `R`,
`S(1)² = χ(-1) q`, with `χ(-1)` and `q` read in `R`. -/
theorem quadraticExpSum_one_sq (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    quadraticExpSum ψ 1 ^ 2 = quadraticChar F (-1) * Fintype.card F := by
  have hχ := (quadraticChar_isQuadratic F).comp (Int.castRingHom R)
  rw [quadraticExpSum_one_eq_gaussSum hF hψ]
  rcases eq_or_ne (ringChar R) 2 with hR | hR
  · -- In characteristic `2`, `χ` read in `R` is trivial and `q` is odd, so both sides are `1`.
    have : CharP R 2 := ringChar.of_eq hR
    have h1 := hχ.eq_one_of_two_eq_zero CharTwo.two_eq_zero
    have hn := congr($h1 (-1))
    rw [MulChar.ringHomComp_apply, eq_intCast, MulChar.one_apply isUnit_neg_one] at hn
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
    rw [h1, gaussSum_one_left hψ, hn, hk]
    simp [CharTwo.two_eq_zero]
  rw [gaussSum_sq (quadraticChar_ringHomComp_ne_one hF hR) hχ (AddChar.IsPrimitive.of_ne_one hψ),
    MulChar.ringHomComp_apply, eq_intCast]

/-- For a nontrivial additive character `ψ` of a finite field of odd characteristic with values in
an integral domain `R` and every `b`, `∑_a χ(a) ψ(a b) = χ(b) S(1)`, with the quadratic character
`χ` read in `R`. -/
theorem sum_quadraticChar_mul_addChar_mul (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1)
    (b : F) :
    ∑ a, (quadraticChar F a : R) * ψ (a * b) = quadraticChar F b * quadraticExpSum ψ 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · -- Both sides vanish, since `∑_a χ(a) = 0` and `χ(0) = 0`.
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero,
      zero_mul]
    rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  -- The left side is `g(χ, ψ_b) = χ⁻¹(b) g(χ, ψ)` for the shift `ψ_b(x) = ψ(b x)`, and `χ⁻¹ = χ`.
  have h := gaussSum_mulShift_eq ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ
    (Units.mk0 b hb)
  rw [((quadraticChar_isQuadratic F).comp _).inv, Units.val_mk0, MulChar.ringHomComp_apply,
    eq_intCast, gaussSum] at h
  simp only [AddChar.mulShift_apply, MulChar.ringHomComp_apply, eq_intCast] at h
  rw [quadraticExpSum_one_eq_gaussSum hF hψ, ← h]
  simp_rw [mul_comm b]

end QuadraticExpSum

/-- Simplifies `(1 + i) / 2 * (1 + (-i) ^ p)` to `1` when `p ≡ 1 (mod 4)` and `i` when
`p ≡ 3 (mod 4)` for an odd prime `p`. -/
private theorem one_add_I_div_two_mul_one_add_neg_I_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (1 + Complex.I) / 2 * (1 + (-Complex.I) ^ p) =
      if p % 4 = 1 then (1 : ℂ) else Complex.I := by
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hI4 : (-Complex.I) ^ 4 = 1 := by ring_nf; rw [Complex.I_pow_four]
  have hpow : (-Complex.I) ^ p = (-Complex.I) ^ (p % 4) := by
    conv_lhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  rw [hpow]
  rcases hp4 with h | h <;> rw [h]
  · simp only [↓reduceIte, pow_one]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  · have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      ring_nf
      rw [Complex.I_pow_three]
      ring
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, hI3]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- **The canonical quadratic Gauss sum over `ZMod p`.** For an odd prime `p`, the canonical Gauss
sum of the quadratic character of `ZMod p` equals `√p` when `p ≡ 1 (mod 4)` and `i √p` when
`p ≡ 3 (mod 4)`. -/
theorem gauss_quadraticChar_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).gauss =
      (if p % 4 = 1 then (1 : ℂ) else Complex.I) * √p := by
  rw [MulChar.gauss_zmod]
  have hZp : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hsum : ∑ u : ZMod p, ZMod.stdAddChar u = 0 :=
    AddChar.sum_eq_zero_of_ne_one fun h ↦ hprim one_ne_zero (by simp [h])
  have hsq := sum_comp_mul_sq (F := ZMod p) (M := ℂ) hZp (a := 1) one_ne_zero ZMod.stdAddChar
  simp only [one_mul, add_smul, one_smul, zsmul_eq_mul, sum_add_distrib, hsum, zero_add] at hsq
  have hgauss : gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
      ZMod.stdAddChar = ∑ t : ZMod p, ZMod.stdAddChar (t ^ 2) := by
    rw [gaussSum]
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    exact hsq.symm
  have hrange : ∑ t : ZMod p, ZMod.stdAddChar (t ^ 2) =
      ∑ r ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / p) := by
    rw [← (ZMod.finEquiv p).toEquiv.sum_comp, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (ZMod.finEquiv p).toEquiv i = ((i : ℕ) : ZMod p) := ZMod.finEquiv_apply i
    rw [hi, ← Int.cast_natCast (i : ℕ), ← Int.cast_pow, ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [hgauss, hrange, sum_range_cexp_two_pi_I_sq_div p,
    one_add_I_div_two_mul_one_add_neg_I_pow hp]

/-- **The sign of the quadratic Gauss sum over a finite field.** For a finite field `F` of odd
characteristic with `#F = p ^ f` (`p` prime), the canonical Gauss sum of the quadratic character
of `F` equals `(-1) ^ (f - 1) * (ε_p * √p) ^ f`, where `ε_p = 1` if `p ≡ 1 (mod 4)` and
`ε_p = i` if `p ≡ 3 (mod 4)`. -/
theorem gauss_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {p f : ℕ} [Fact p.Prime] (hq : Nat.card F = p ^ f) :
    ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss =
      (-1) ^ (f - 1) * ((if p % 4 = 1 then (1 : ℂ) else Complex.I) * √p) ^ f := by
  let q := ringChar F
  have hqPrime : Fact q.Prime := ⟨CharP.char_is_prime F q⟩
  let : Algebra (ZMod q) F := ZMod.algebra F q
  have hcard : q ^ Module.finrank (ZMod q) F = p ^ f := by
    nth_rw 1 [← Nat.card_zmod q]
    rw [← Module.natCard_eq_pow_finrank (K := ZMod q) (V := F), hq]
  have hm : 0 < Module.finrank (ZMod q) F := Module.finrank_pos
  have hf0 : f ≠ 0 := by
    intro hf0
    rw [hf0, pow_zero] at hcard
    have := one_lt_pow₀ hqPrime.out.one_lt hm.ne'
    omega
  obtain ⟨hqp, hf⟩ := hqPrime.out.pow_inj' (Fact.out : p.Prime) hm.ne' hf0 hcard
  subst hqp
  have hlift := MulChar.gauss_liftNorm F
    ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ))
  rw [MulChar.liftNorm_ringHomComp, MulChar.liftNorm_quadraticChar, hf,
    gauss_quadraticChar_zmod q hF] at hlift
  have hneg := congrArg Neg.neg hlift
  rw [neg_neg, neg_eq_neg_one_mul ((if q % 4 = 1 then (1 : ℂ) else Complex.I) * √q),
    mul_pow] at hneg
  have hfpos : 1 ≤ f := hf ▸ hm
  have hsign : -((-1 : ℂ) ^ f) = (-1 : ℂ) ^ (f - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hfpos, pow_add, pow_one]
    ring
  rw [hneg, ← neg_mul, hsign]

end TauCeti
