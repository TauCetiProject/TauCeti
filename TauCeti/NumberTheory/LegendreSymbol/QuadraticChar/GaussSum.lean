/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.GaussSum.Canonical
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.GaussSum.HasseDavenport
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# Quadratic Gauss sums over finite fields

Let `F` be a finite field of odd characteristic, `χ` its quadratic character and `ψ` a primitive
additive character of `F`. For `c ≠ 0`, the quadratic exponential sum `∑_x ψ(c x²)` is
`χ(c) ∑_x ψ(x²)` (`TauCeti.sum_addChar_mul_sq`). Grouping the terms by `a = c x²`, which has
`1 + χ(c a)` preimages `x`, turns the sum into `∑_a χ(c a) ψ(a)`, since `ψ` sums to zero;
multiplicativity of `χ` then extracts the factor `χ(c)` from this Gauss sum of `χ`.

Over a prime field `𝔽_p` (`p ≠ 2`), this expresses the canonical quadratic Gauss sum `g(η_{𝔽_p})`
as `∑ r < p, exp(2πi r² / p)`, whose exact value `(1 + i) / 2 · (1 + (-i) ^ p) √p` is evaluated
by `TauCeti.sum_range_cexp_two_pi_I_sq_div` (`TauCeti.gauss_quadraticChar_zmod`). Lifting from
`𝔽_p` to a general finite field `F` of cardinality `q = p ^ f` via the Hasse–Davenport relation
(`MulChar.gauss_liftNorm`) and `MulChar.liftNorm_quadraticChar` yields the explicit sign of the
canonical quadratic Gauss sum over every finite field of odd characteristic:
`g(η_F) = (-1) ^ (f - 1) · (ε_p √p) ^ f`, where `ε_p = 1` for `p ≡ 1 (mod 4)` and `ε_p = i` for
`p ≡ 3 (mod 4)` (`TauCeti.gauss_quadraticChar`).

## Main results

* `TauCeti.sum_addChar_mul_sq`: `∑_x ψ(c x²) = χ(c) ∑_x ψ(x²)` for `c ≠ 0`.
* `TauCeti.gauss_quadraticChar_zmod`: evaluation of the canonical quadratic Gauss sum over `ZMod p`
  for an odd prime `p`.
* `TauCeti.gauss_quadraticChar`: evaluation of the canonical quadratic Gauss sum over any finite
  field of odd characteristic.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 6 and
  Chapter 11, §4.
* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 5, §5.2.
-/

public section

open Finset

namespace TauCeti

/-- **Twisting a quadratic exponential sum by the quadratic character**: for a primitive additive
character `ψ` of a finite field of odd characteristic and `c ≠ 0`,
`∑_x ψ(c x²) = χ(c) ∑_x ψ(x²)`. -/
theorem sum_addChar_mul_sq {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R]
    [IsDomain R] (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ.IsPrimitive) {c : F}
    (hc : c ≠ 0) : ∑ x, ψ (c * x ^ 2) = quadraticChar F c * ∑ x, ψ (x ^ 2) := by
  have hsum : ∑ a, ψ a = 0 := by
    simpa using AddChar.sum_mulShift 1 hψ
  -- Grouping by the value `a = b x²` weights `ψ a` by `1 + χ (b * a)`.
  have htwist (b : F) (hb : b ≠ 0) :
      ∑ x, ψ (b * x ^ 2) = ∑ a, (quadraticChar F (b * a) : R) * ψ a := by
    simp only [sum_comp_mul_sq hF hb ψ, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul,
      sum_add_distrib, hsum, zero_add]
  have h1 := htwist 1 one_ne_zero
  simp only [one_mul] at h1
  rw [htwist c hc, h1, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, Int.cast_mul, mul_assoc]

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
