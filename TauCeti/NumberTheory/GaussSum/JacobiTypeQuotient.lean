/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.GaussSum.Stickelberger
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Jacobi-type quotients of Gauss sums

Let `χ` be a multiplicative and `ψ` an additive character of a finite commutative ring, with
values in a field `K`, and let `c` be a natural number. This file studies the quotients

  `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` and `J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)`

of Gauss sums (`TauCeti.gaussSumPowDiv` and `TauCeti.jacobiTypeQuotient`). Over the prime field
`𝔽_p`, the numbers `J_c(χ, ψ)` are the elements from which Kolyvagin's Euler system of Gauss sums
is built. Over any finite field they do not depend on the primitive additive character, the
Galois group acts on them through its action on the values of `χ`, they have absolute value `1`
when the values are complex numbers, they are units away from the characteristic `p`,
Stickelberger's theorem gives their valuation above `p`, and changing `χ` by a character of prime
order `ℓ` changes `J_c(χ, ψ)` by a factor congruent to `1` above `ℓ`.

Write `⟨x⟩ = x - ⌊x⌋` for the fractional part. For a prime `p`, a Teichmüller character `ω` of
`𝔽_p` and `x = a / (p - 1)` with `0 ≤ a < p - 1`, the valuation of `J_c(ω⁻ᵃ, ψ)` at a prime `P`
above `p`, normalised by `v_P(ζ_p - 1) = 1`, is `(p - 1) · m_c(x)` with
`m_c(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`.

## Main results

* `TauCeti.jacobiTypeQuotient_mulShift`: `J_c(χ, ψ)` does not change when `ψ` is replaced by a
  shift `x ↦ ψ (b x)`, `b` a unit.
* `TauCeti.jacobiTypeQuotient_inv`: `J_c(χ⁻¹, ψ) = J_c(χ, ψ)⁻¹`.
* `TauCeti.map_jacobiTypeQuotient`, `TauCeti.map_jacobiTypeQuotient_of_apply_eq_pow`: a ring
  homomorphism `σ` of the values sends `J_c(χ, ψ)` to `J_c(σ ∘ χ, σ ∘ ψ)`; if `σ` raises the
  values of `χ` to the `t`-th power, then `σ (J_c(χ, ψ)) = J_c(χ ^ t, ψ)`.
* `TauCeti.norm_jacobiTypeQuotient`: `‖J_c(χ, ψ)‖ = 1` for complex characters of a finite field.
* `Valuation.map_jacobiTypeQuotient_eq_one`: `J_c(χ, ψ)` is a unit at every place not above the
  characteristic, as Gauss sums are (`Valuation.map_gaussSum_eq_one`).
* `TauCeti.valuation_gaussSumPowDiv_inv_pow`: Stickelberger's valuation of `j_c(ω⁻ᵃ, ψ)` above
  `p`, through base-`p` digit sums.
* `TauCeti.valuation_jacobiTypeQuotient_inv_pow`: over `𝔽_p`, the valuation of `J_c(ω⁻ᵃ, ψ)`
  above `p` is `(p - 1) · (⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋)` with `x = a / (p - 1)`.
* `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one`: if `η` is congruent to `1` at a
  place not above the characteristic, then so is `J_c(χ η, ψ) / J_c(χ, ψ)`.
* `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one`: if `η ^ ℓ = 1` for a
  prime `ℓ`, then `J_c(χ η, ψ) / J_c(χ, ψ)` is congruent to `1` at every place above `ℓ` that is
  not above the characteristic.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Chapter 15 (the Euler system of Gauss sums).
* K. Rubin, *The main conjecture*, appendix to S. Lang, *Cyclotomic Fields I and II* (1990).
* The quotients `J_c` and the properties proved here correspond to `New.OddPart.IsJacobiFamily`
  and `New.OddPart.exists_isJacobiFamily` in `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC); here the quotients are defined for arbitrary
  characters of a finite ring.
-/

public section

open AddChar MulChar

namespace TauCeti

section Ring

variable {R K : Type*} [CommRing R] [Fintype R] [Field K]

/-- The quotient `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` of Gauss sums. -/
noncomputable def gaussSumPowDiv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) : K :=
  gaussSum χ ψ ^ c / gaussSum (χ ^ c) ψ

theorem gaussSumPowDiv_def (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    gaussSumPowDiv c χ ψ = gaussSum χ ψ ^ c / gaussSum (χ ^ c) ψ := by
  unfold gaussSumPowDiv; rfl

/-- The Jacobi-type quotient `J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)`, where
`j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)`. -/
noncomputable def jacobiTypeQuotient (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) : K :=
  gaussSumPowDiv c χ ψ / gaussSumPowDiv c χ⁻¹ ψ

theorem jacobiTypeQuotient_def (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    jacobiTypeQuotient c χ ψ = gaussSumPowDiv c χ ψ / gaussSumPowDiv c χ⁻¹ ψ := by
  unfold jacobiTypeQuotient; rfl

/-- `j_c(χ, ψ)` does not change when `ψ` is replaced by a shift `x ↦ ψ (b x)`, `b` a unit: both
Gauss sums acquire the factor `χ⁻¹ (b)`, to the powers `c` and `1` of `χ⁻¹ (b) ^ c`. -/
@[simp]
theorem gaussSumPowDiv_mulShift (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (b : Rˣ) :
    gaussSumPowDiv c χ (ψ.mulShift b) = gaussSumPowDiv c χ ψ := by
  have hb : χ⁻¹ b ≠ 0 := (b.isUnit.map χ⁻¹).ne_zero
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, gaussSum_mulShift_eq, gaussSum_mulShift_eq,
    ← inv_pow, MulChar.pow_apply_coe, mul_pow, mul_div_mul_left _ _ (pow_ne_zero c hb)]

/-- `J_c(χ, ψ)` does not change when `ψ` is replaced by a shift `x ↦ ψ (b x)`, `b` a unit. Over a
finite field every primitive additive character is such a shift of any other, so `J_c(χ, ψ)` is
the same for all primitive `ψ`. -/
@[simp]
theorem jacobiTypeQuotient_mulShift (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (b : Rˣ) :
    jacobiTypeQuotient c χ (ψ.mulShift b) = jacobiTypeQuotient c χ ψ := by
  simp only [jacobiTypeQuotient_def, gaussSumPowDiv_mulShift]

/-- Inverting the character inverts `J_c(χ, ψ)`. -/
@[simp]
theorem jacobiTypeQuotient_inv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) :
    jacobiTypeQuotient c χ⁻¹ ψ = (jacobiTypeQuotient c χ ψ)⁻¹ := by
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, inv_inv, inv_div]

variable {L : Type*} [Field L]

/-- A ring homomorphism `σ` of the values sends `j_c(χ, ψ)` to `j_c(σ ∘ χ, σ ∘ ψ)`. -/
theorem map_gaussSumPowDiv (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (σ : K →+* L) :
    σ (gaussSumPowDiv c χ ψ) =
      gaussSumPowDiv c (χ.ringHomComp σ) (σ.toMonoidHom.compAddChar ψ) := by
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, map_div₀, map_pow, ← MulChar.gaussSum_ringHomComp,
    ← MulChar.gaussSum_ringHomComp, MulChar.ringHomComp_pow]

/-- A ring homomorphism `σ` of the values sends `J_c(χ, ψ)` to `J_c(σ ∘ χ, σ ∘ ψ)`. -/
theorem map_jacobiTypeQuotient (c : ℕ) (χ : MulChar R K) (ψ : AddChar R K) (σ : K →+* L) :
    σ (jacobiTypeQuotient c χ ψ) =
      jacobiTypeQuotient c (χ.ringHomComp σ) (σ.toMonoidHom.compAddChar ψ) := by
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, map_div₀, map_gaussSumPowDiv,
    map_gaussSumPowDiv, MulChar.ringHomComp_inv]

/-- **The Galois action on `J_c(χ, ψ)`.** If an endomorphism `σ` of the values sends `χ` to `χ'`
and `ψ` to `ψ ^ b` with `b` a unit, then `σ (J_c(χ, ψ)) = J_c(χ', ψ)`. -/
theorem map_jacobiTypeQuotient_of_compAddChar_eq_pow {σ : K →+* K} {χ χ' : MulChar R K}
    {ψ : AddChar R K} {b : ℕ} (hχ : χ.ringHomComp σ = χ')
    (hψ : σ.toMonoidHom.compAddChar ψ = ψ ^ b) (hb : IsUnit (b : R)) (c : ℕ) :
    σ (jacobiTypeQuotient c χ ψ) = jacobiTypeQuotient c χ' ψ := by
  rw [map_jacobiTypeQuotient, hχ, hψ, AddChar.pow_mulShift, ← hb.unit_spec,
    jacobiTypeQuotient_mulShift]

/-- **The Galois action on `J_c(χ, ψ)`, read on roots of unity.** Let `χ ^ m = 1` and
`ψ ^ n = 1`, and let `μ` and `ζ` be primitive `m`-th and `n`-th roots of unity. If an
endomorphism `σ` of the values sends `μ` to `μ ^ t` and `ζ` to `ζ ^ b` with `b` a unit, then
`σ (J_c(χ, ψ)) = J_c(χ ^ t, ψ)`. -/
theorem map_jacobiTypeQuotient_of_apply_eq_pow {χ : MulChar R K} {ψ : AddChar R K} {m n : ℕ}
    [NeZero m] [NeZero n] (hχ : χ ^ m = 1) (hψ : ψ ^ n = 1) {μ ζ : K} (hμ : IsPrimitiveRoot μ m)
    (hζ : IsPrimitiveRoot ζ n) {σ : K →+* K} {t b : ℕ} (hσμ : σ μ = μ ^ t) (hσζ : σ ζ = ζ ^ b)
    (hb : IsUnit (b : R)) (c : ℕ) :
    σ (jacobiTypeQuotient c χ ψ) = jacobiTypeQuotient c (χ ^ t) ψ :=
  map_jacobiTypeQuotient_of_compAddChar_eq_pow (MulChar.ringHomComp_eq_pow hχ hμ hσμ)
    (MonoidHom.compAddChar_eq_pow hψ hζ (σ := σ.toMonoidHom) hσζ) hb c

end Ring

section Field

variable {F K : Type*} [Field F] [Fintype F] [Field K]

/-- `j_c(χ, ψ) ≠ 0` when `ψ` is primitive and `#F ≠ 0` in `K`. -/
theorem gaussSumPowDiv_ne_zero (h : (Fintype.card F : K) ≠ 0) (c : ℕ) (χ : MulChar F K)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) : gaussSumPowDiv c χ ψ ≠ 0 := by
  rw [gaussSumPowDiv_def]
  exact div_ne_zero (pow_ne_zero c (gaussSum_ne_zero h χ hψ)) (gaussSum_ne_zero h _ hψ)

/-- `J_c(χ, ψ) ≠ 0` when `ψ` is primitive and `#F ≠ 0` in `K`. -/
theorem jacobiTypeQuotient_ne_zero (h : (Fintype.card F : K) ≠ 0) (c : ℕ) (χ : MulChar F K)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) : jacobiTypeQuotient c χ ψ ≠ 0 := by
  rw [jacobiTypeQuotient_def]
  exact div_ne_zero (gaussSumPowDiv_ne_zero h c χ hψ) (gaussSumPowDiv_ne_zero h c χ⁻¹ hψ)

/-- **`J_c(χ, ψ)` has absolute value `1`.** For complex characters of a finite field with `ψ`
primitive, `j_c(χ, ψ)` and `j_c(χ⁻¹, ψ)` have the same absolute value, since
`‖g(χ⁻¹, ψ)‖ = ‖g(χ, ψ)‖` for every `χ`. -/
theorem norm_jacobiTypeQuotient (c : ℕ) (χ : MulChar F ℂ) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖jacobiTypeQuotient c χ ψ‖ = 1 := by
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ‖gaussSumPowDiv c χ⁻¹ ψ‖ = ‖gaussSumPowDiv c χ ψ‖ := by
    rw [gaussSumPowDiv_def, gaussSumPowDiv_def, norm_div, norm_div, norm_pow, norm_pow, inv_pow,
      MulChar.norm_gaussSum_inv, MulChar.norm_gaussSum_inv]
  rw [jacobiTypeQuotient_def, norm_div, h,
    div_self (norm_ne_zero_iff.mpr (gaussSumPowDiv_ne_zero hcard c χ hψ))]

end Field

end TauCeti

namespace Valuation

open TauCeti

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {F : Type*} [Field F] [Fintype F]

/-- **`J_c(χ, ψ)` is a unit away from the characteristic.** For a primitive additive character
`ψ` of a finite field and a valuation `v` with `v p = 1`, `p` the characteristic, the quotient
`J_c(χ, ψ)` has valuation `1`. -/
theorem map_jacobiTypeQuotient_eq_one (hv : v (ringChar F : K) = 1) (c : ℕ) (χ : MulChar F K)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) : v (jacobiTypeQuotient c χ ψ) = 1 := by
  simp only [jacobiTypeQuotient_def, gaussSumPowDiv_def, map_div₀, map_pow,
    v.map_gaussSum_eq_one hv _ hψ, one_pow, div_one]

/-- Changing `χ` by a character `η` that is congruent to `1` at `v` on the units changes
`J_c(χ, ψ)` by a factor congruent to `1` at `v`, when `v p = 1` for the characteristic `p`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one (hv : v (ringChar F : K) = 1) (c : ℕ)
    (χ : MulChar F K) {η : MulChar F K} (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  -- The characters `η ^ c`, `η⁻¹` and `η⁻¹ ^ c` are again congruent to `1` on the units.
  have hηpow (k : ℕ) : ∀ a : Fˣ, v ((η ^ k) a - 1) < 1 := fun a ↦ by
    rw [MulChar.pow_apply_coe]; exact v.map_pow_sub_one_lt_one (hη a) k
  have hηinv : ∀ a : Fˣ, v (η⁻¹ a - 1) < 1 := fun a ↦ by
    rw [MulChar.inv_apply_eq_inv']; exact v.map_inv_sub_one_lt_one (hη a)
  have hηinvpow (k : ℕ) : ∀ a : Fˣ, v ((η⁻¹ ^ k) a - 1) < 1 := fun a ↦ by
    rw [MulChar.pow_apply_coe]; exact v.map_pow_sub_one_lt_one (hηinv a) k
  have h₁ := v.map_gaussSum_mul_div_sub_one_lt_one hv χ hη hψ
  have h₂ := v.map_gaussSum_mul_div_sub_one_lt_one hv (χ ^ c) (hηpow c) hψ
  have h₃ := v.map_gaussSum_mul_div_sub_one_lt_one hv χ⁻¹ hηinv hψ
  have h₄ := v.map_gaussSum_mul_div_sub_one_lt_one hv (χ⁻¹ ^ c) (hηinvpow c) hψ
  -- Write the quotient through the four quotients of Gauss sums `h₁`–`h₄`.
  have hne (φ : MulChar F K) : gaussSum φ ψ ≠ 0 := by
    intro h; simpa [h] using v.map_gaussSum_eq_one hv φ hψ
  have key : jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ =
      (gaussSum (χ * η) ψ / gaussSum χ ψ) ^ c /
        (gaussSum (χ ^ c * η ^ c) ψ / gaussSum (χ ^ c) ψ) /
          ((gaussSum (χ⁻¹ * η⁻¹) ψ / gaussSum χ⁻¹ ψ) ^ c /
            (gaussSum (χ⁻¹ ^ c * η⁻¹ ^ c) ψ / gaussSum (χ⁻¹ ^ c) ψ)) := by
    have e₁ : (χ * η) ^ c = χ ^ c * η ^ c := mul_pow χ η c
    have e₂ : (χ * η)⁻¹ = χ⁻¹ * η⁻¹ := mul_inv χ η
    simp only [jacobiTypeQuotient_def, gaussSumPowDiv_def, e₁, e₂, mul_pow]
    have := hne (χ * η); have := hne (χ ^ c * η ^ c); have := hne (χ⁻¹ * η⁻¹)
    have := hne (χ⁻¹ ^ c * η⁻¹ ^ c); have := hne χ; have := hne (χ ^ c); have := hne χ⁻¹
    have := hne (χ⁻¹ ^ c)
    simp only [div_pow]
    field_simp
  rw [key]
  exact v.map_div_sub_one_lt_one
    (v.map_div_sub_one_lt_one (v.map_pow_sub_one_lt_one h₁ c) h₂)
    (v.map_div_sub_one_lt_one (v.map_pow_sub_one_lt_one h₃ c) h₄)

/-- **The congruence of `J_c` at a prime `ℓ`.** If `η ^ ℓ = 1` for a prime `ℓ` and `v` is a
valuation with `v ℓ < 1` and `v p = 1`, `p` the characteristic, then `J_c(χ η, ψ) / J_c(χ, ψ)`
is congruent to `1` at `v`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one
    (hv : v (ringChar F : K) = 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (hvℓ : v ℓ < 1) (c : ℕ)
    (χ : MulChar F K) {η : MulChar F K} (hη : η ^ ℓ = 1) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  refine v.map_jacobiTypeQuotient_mul_div_sub_one_lt_one hv c χ (fun a ↦ ?_) hψ
  refine v.map_sub_one_lt_one_of_pow_eq_one hℓ hvℓ ?_
  rw [← MulChar.pow_apply_coe, hη, MulChar.one_apply_coe]

end Valuation

namespace TauCeti

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- Reading `j_c(χ, ψ)` for characters with values in `R` through the fraction field. -/
private theorem gaussSumPowDiv_ringHomComp {F : Type*} [Field F] [Fintype F] (c : ℕ)
    (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSumPowDiv c (χ.ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ) =
      algebraMap R K (gaussSum χ ψ) ^ c / algebraMap R K (gaussSum (χ ^ c) ψ) := by
  rw [gaussSumPowDiv_def, MulChar.ringHomComp_pow, MulChar.gaussSum_ringHomComp,
    MulChar.gaussSum_ringHomComp]

/-- **Stickelberger's valuation of `j_c`.** Let `F` be a finite field with `q` elements and
characteristic `p`, `ω` a Teichmüller character with values in a Dedekind domain `R`, reducing to
`f` modulo the prime `v`, and `ψ(x) = ζ ^ Tr(x)` with `v(ζ - 1) = 1`. For `0 ≤ a < q - 1`, the
quotient `j_c(ω⁻ᵃ, ψ) = g(ω⁻ᵃ, ψ) ^ c / g(ω⁻ᶜᵃ, ψ)`, read in the fraction field, has valuation
`c s(a) - s(c a mod (q - 1))`, where `s` is the base-`p` digit sum. -/
theorem valuation_gaussSumPowDiv_inv_pow {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {f : F →+* R ⧸ v.asIdeal} {ω : MulChar F R} {ζ : R} {ψ : AddChar F R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val)
    (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1)) (c : ℕ) {a : ℕ}
    (ha : a < Fintype.card F - 1) :
    v.valuation K (gaussSumPowDiv c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-(c * (Nat.digits p a).sum -
        (Nat.digits p (c * a % (Fintype.card F - 1))).sum : ℤ)) := by
  classical
  have hord : ω⁻¹ ^ (Fintype.card F - 1) = 1 := by
    rw [← Fintype.card_units]; exact ω⁻¹.pow_card_eq_one
  have hpow : (ω⁻¹ ^ a) ^ c = ω⁻¹ ^ (c * a % (Fintype.card F - 1)) := by
    rw [← pow_mul, mul_comm a c, ← pow_eq_pow_mod _ hord]
  rw [gaussSumPowDiv_ringHomComp, hpow, map_div₀, map_pow,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_gaussSum_inv_pow hω hψ hζ ha,
    intValuation_gaussSum_inv_pow hω hψ hζ (Nat.mod_lt _ (by omega)), ← WithZero.exp_nsmul,
    ← WithZero.exp_sub]
  congr 1
  push_cast
  ring

omit [Fact p.Prime] in
/-- A natural number below the base is its own digit sum. -/
private theorem digits_sum_eq_self_of_lt {b : ℕ} (hb : b < p) : (Nat.digits p b).sum = b := by
  rcases eq_or_ne b 0 with rfl | h0
  · simp
  · rw [Nat.digits_of_lt p b h0 hb, List.sum_singleton]

/-- The valuation of `J_c(ω⁻ᵃ, ψ)` above `p`, for `a < p - 1`. -/
private theorem valuation_jacobiTypeQuotient_inv_pow_of_lt {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) (ZMod p) x).val)
    (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1)) (c : ℕ) {a : ℕ} (ha : a < p - 1) :
    v.valuation K (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-((p - 1 : ℕ) * (⌊(c : ℚ) * Int.fract ((a : ℚ) / (p - 1 : ℕ))⌋ -
        ⌊(c : ℚ) * Int.fract (-((a : ℚ) / (p - 1 : ℕ)))⌋) : ℤ)) := by
  classical
  set n := p - 1
  have hcard : Fintype.card (ZMod p) - 1 = n := by rw [ZMod.card]
  have hn0 : 0 < n := by omega
  have hnp : n < p := by omega
  have hord : ω⁻¹ ^ n = 1 := by
    rw [← hcard, ← Fintype.card_units]; exact ω⁻¹.pow_card_eq_one
  -- the complementary exponent `a'`, with `ω⁻ᵃ'` the inverse of `ω⁻ᵃ`
  set a' := (n - a) % n with ha'
  have ha'lt : a' < n := Nat.mod_lt _ hn0
  have hinv : (ω⁻¹ ^ a)⁻¹ = ω⁻¹ ^ a' := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, pow_eq_pow_mod _ hord, ha', Nat.add_mod_mod, Nat.add_sub_cancel' ha.le,
      Nat.mod_self, pow_zero]
  rw [jacobiTypeQuotient_def, map_div₀, MulChar.ringHomComp_inv, hinv,
    valuation_gaussSumPowDiv_inv_pow hω hψ hζ c (hcard ▸ ha),
    valuation_gaussSumPowDiv_inv_pow hω hψ hζ c (hcard ▸ ha'lt), ← WithZero.exp_sub, hcard,
    digits_sum_eq_self_of_lt (ha.trans hnp), digits_sum_eq_self_of_lt (ha'lt.trans hnp),
    digits_sum_eq_self_of_lt ((Nat.mod_lt _ hn0).trans hnp),
    digits_sum_eq_self_of_lt ((Nat.mod_lt _ hn0).trans hnp)]
  congr 1
  -- the fractional parts of `± a / n` are `a / n` and `a' / n`
  have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hfr : Int.fract ((a : ℚ) / n) = (a : ℚ) / n := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one (by exact_mod_cast hn0)).mpr (by exact_mod_cast ha)⟩
  have hfr' : Int.fract (-((a : ℚ) / n)) = (a' : ℚ) / n := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [ha', Nat.mod_self]
    · have hlt : a' = n - a := by rw [ha']; exact Nat.mod_eq_of_lt (by omega)
      rw [Int.fract_neg (by rw [hfr]; positivity), hfr, hlt, Nat.cast_sub ha.le]
      field_simp
  have hfloor (b : ℕ) : ⌊(c : ℚ) * ((b : ℚ) / n)⌋ = ((c * b / n : ℕ) : ℤ) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Rat.floor_natCast_div_natCast, Int.natCast_div]
  rw [hfr, hfr', hfloor, hfloor]
  have h₁ : ((c * a / n : ℕ) : ℤ) * n + ((c * a % n : ℕ) : ℤ) = c * a := by
    exact_mod_cast Nat.div_add_mod' (c * a) n
  have h₂ : ((c * a' / n : ℕ) : ℤ) * n + ((c * a' % n : ℕ) : ℤ) = c * a' := by
    exact_mod_cast Nat.div_add_mod' (c * a') n
  linear_combination h₁ - h₂

/-- **The valuation of `J_c` above `p`.** Let `ω` be a Teichmüller character of `𝔽_p` with values
in a Dedekind domain `R`, reducing to `f` modulo the prime `v`, and `ψ(x) = ζ ^ x` with
`v(ζ - 1) = 1`. For every natural number `a` and `x = a / (p - 1)`, the quotient `J_c(ω⁻ᵃ, ψ)`,
read in the fraction field, has valuation `(p - 1) · (⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋)`, where `⟨·⟩` is the
fractional part. -/
theorem valuation_jacobiTypeQuotient_inv_pow {f : ZMod p →+* R ⧸ v.asIdeal}
    {ω : MulChar (ZMod p) R} {ζ : R} {ψ : AddChar (ZMod p) R}
    (hω : ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x)
    (hψ : ∀ x, ψ x = ζ ^ x.val) (hζ : v.intValuation (ζ - 1) = WithZero.exp (-1))
    (c a : ℕ) :
    v.valuation K (jacobiTypeQuotient c ((ω⁻¹ ^ a).ringHomComp (algebraMap R K))
        ((algebraMap R K).toMonoidHom.compAddChar ψ)) =
      WithZero.exp (-((p - 1 : ℕ) * (⌊(c : ℚ) * Int.fract ((a : ℚ) / (p - 1 : ℕ))⌋ -
        ⌊(c : ℚ) * Int.fract (-((a : ℚ) / (p - 1 : ℕ)))⌋) : ℤ)) := by
  classical
  replace hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) (ZMod p) x).val := fun x ↦ by
    rw [Algebra.trace_self_apply, hψ]
  set n := p - 1
  have hn0 : 0 < n := by have := (Fact.out : p.Prime).two_le; omega
  have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hord : ω⁻¹ ^ n = 1 := by
    rw [show n = Fintype.card (ZMod p)ˣ by rw [Fintype.card_units, ZMod.card]]
    exact ω⁻¹.pow_card_eq_one
  -- Both sides only depend on `a` modulo `n`.
  have hfrac : Int.fract ((a : ℚ) / n) = Int.fract (((a % n : ℕ) : ℚ) / n) := by
    rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod,
      Nat.mod_mod]
  have hfrac' : Int.fract (-((a : ℚ) / n)) = Int.fract (-(((a % n : ℕ) : ℚ) / n)) := by
    have ha : (a : ℚ) = ((a % n : ℕ) : ℚ) + ((a / n : ℕ) : ℚ) * n := by
      exact_mod_cast (Nat.mod_add_div' a n).symm
    have h : -((a : ℚ) / n) = -(((a % n : ℕ) : ℚ) / n) - ((a / n : ℕ) : ℚ) := by
      rw [ha]
      field_simp
      ring
    rw [h, Int.fract_sub_natCast]
  rw [pow_eq_pow_mod a hord, hfrac, hfrac']
  exact valuation_jacobiTypeQuotient_inv_pow_of_lt hω hψ hζ c (Nat.mod_lt _ hn0)

end TauCeti
