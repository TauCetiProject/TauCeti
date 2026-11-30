/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder
import TauCeti.RingTheory.Valuation.Basic

/-!
# Jacobi-type quotients of Gauss sums

Let `χ` be a multiplicative and `ψ` an additive character of a finite commutative ring, with
values in a field `K`, and let `c` be a natural number. This file studies the quotients

  `j_c(χ, ψ) = g(χ, ψ) ^ c / g(χ ^ c, ψ)` and `J_c(χ, ψ) = j_c(χ, ψ) / j_c(χ⁻¹, ψ)`

of Gauss sums (`TauCeti.gaussSumPowDiv` and `TauCeti.jacobiTypeQuotient`). Over the prime field
`𝔽_p`, the numbers `J_c(χ, ψ)` are the elements from which Kolyvagin's Euler system of Gauss sums
is built. They do not change when `ψ` is replaced by a shift `x ↦ ψ (b x)` by a unit `b`; over a
finite field every primitive additive character is such a shift of any other, and the Galois
group acts on `J_c(χ, ψ)` through its action on the values of `χ`. When `ψ` is primitive, they
have absolute value `1` when the values are complex numbers and they are units away from the
characteristic `p`. For `ψ` primitive, changing `χ` by a character of prime order `ℓ` changes
`J_c(χ, ψ)` by a factor congruent to `1` at every place above `ℓ`. Their valuation above `p`, from
Stickelberger's theorem, is in `TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`.

## Main results

* `TauCeti.jacobiTypeQuotient_mulShift`: `J_c(χ, ψ)` does not change when `ψ` is replaced by a
  shift `x ↦ ψ (b x)`, `b` a unit.
* `TauCeti.jacobiTypeQuotient_inv`: `J_c(χ⁻¹, ψ) = J_c(χ, ψ)⁻¹`.
* `TauCeti.map_jacobiTypeQuotient`, `TauCeti.map_jacobiTypeQuotient_of_apply_eq_pow`: a ring
  homomorphism `σ` of the values sends `J_c(χ, ψ)` to `J_c(σ ∘ χ, σ ∘ ψ)`; over a finite field,
  if `σ` raises the values of `χ` to the `t`-th power, then `σ (J_c(χ, ψ)) = J_c(χ ^ t, ψ)`,
  whatever `σ` does to the values of `ψ`.
* `TauCeti.norm_jacobiTypeQuotient_of_ne_zero`, `TauCeti.norm_jacobiTypeQuotient`:
  `‖J_c(χ, ψ)‖ = 1` for complex characters of a finite ring when `J_c(χ, ψ) ≠ 0`, in particular for
  complex characters of a finite field with `ψ` primitive.
* `Valuation.map_jacobiTypeQuotient_eq_one`: for `ψ` primitive, `J_c(χ, ψ)` is a unit at every
  place not above the characteristic, as Gauss sums are (`Valuation.map_gaussSum_eq_one`).
* `Valuation.map_gaussSumPowDiv_mul_div_sub_one_lt_one`,
  `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one`: for `ψ` primitive, if `η` is
  congruent to `1` at a place on the units, then so are `j_c(χ η, ψ) / j_c(χ, ψ)` and
  `J_c(χ η, ψ) / J_c(χ, ψ)`.
* `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one`: for `ψ` primitive, if
  `η ^ ℓ = 1` for a prime `ℓ`, then `J_c(χ η, ψ) / J_c(χ, ψ)` is congruent to `1` at every place
  above `ℓ`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Chapter 15 (the Euler system of
  Gauss sums).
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

/-- `j_c(χ, ψ)` does not change when `ψ` is replaced by a shift `x ↦ ψ (b x)`, `b` a unit: the
numerator `g(χ, ψ) ^ c` and the denominator `g(χ ^ c, ψ)` both acquire the factor
`χ⁻¹ (b) ^ c`. -/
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

/-- **`J_c(χ, ψ)` has absolute value `1` unless it vanishes.** For complex characters of a finite
ring, `j_c(χ, ψ)` and `j_c(χ⁻¹, ψ)` have the same absolute value, since `‖g(χ⁻¹, ψ)‖ = ‖g(χ, ψ)‖`
for every `χ`. -/
theorem norm_jacobiTypeQuotient_of_ne_zero {c : ℕ} {χ : MulChar R ℂ} {ψ : AddChar R ℂ}
    (h : jacobiTypeQuotient c χ ψ ≠ 0) : ‖jacobiTypeQuotient c χ ψ‖ = 1 := by
  have hnorm : ‖gaussSumPowDiv c χ⁻¹ ψ‖ = ‖gaussSumPowDiv c χ ψ‖ := by
    rw [gaussSumPowDiv_def, gaussSumPowDiv_def, norm_div, norm_div, norm_pow, norm_pow, inv_pow,
      MulChar.norm_gaussSum_inv, MulChar.norm_gaussSum_inv]
  rw [jacobiTypeQuotient_def] at h ⊢
  rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (div_ne_zero_iff.1 h).1)]

end Ring

section Field

variable {F K : Type*} [Field F] [Fintype F] [Field K]

/-- `j_c(χ, ψ) ≠ 0` when `ψ` is primitive. -/
theorem gaussSumPowDiv_ne_zero (c : ℕ) (χ : MulChar F K) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) : gaussSumPowDiv c χ ψ ≠ 0 := by
  have h := hψ.natCast_card_ne_zero
  rw [gaussSumPowDiv_def]
  exact div_ne_zero (pow_ne_zero c (gaussSum_ne_zero h χ hψ)) (gaussSum_ne_zero h _ hψ)

/-- `J_c(χ, ψ) ≠ 0` when `ψ` is primitive. -/
theorem jacobiTypeQuotient_ne_zero (c : ℕ) (χ : MulChar F K) {ψ : AddChar F K}
    (hψ : ψ.IsPrimitive) : jacobiTypeQuotient c χ ψ ≠ 0 := by
  rw [jacobiTypeQuotient_def]
  exact div_ne_zero (gaussSumPowDiv_ne_zero c χ hψ) (gaussSumPowDiv_ne_zero c χ⁻¹ hψ)

/-- **The Galois action on `J_c(χ, ψ)`, read on the values of `χ`.** Let `χ ^ m = 1` and let `μ`
be a primitive `m`-th root of unity. If an endomorphism `σ` of the values sends `μ` to `μ ^ t`,
then `σ (J_c(χ, ψ)) = J_c(χ ^ t, ψ)` for every additive character `ψ`: the values of `ψ` are
`p`-th roots of unity, `p` the characteristic, on which `σ` acts by a power prime to `p`, and
`J_c` does not see such a change of `ψ` (`jacobiTypeQuotient_mulShift`). -/
theorem map_jacobiTypeQuotient_of_apply_eq_pow {χ : MulChar F K} {m : ℕ} [NeZero m]
    (hχ : χ ^ m = 1) {μ : K} (hμ : IsPrimitiveRoot μ m) {σ : K →+* K} {t : ℕ}
    (hσμ : σ μ = μ ^ t) (c : ℕ) (ψ : AddChar F K) :
    σ (jacobiTypeQuotient c χ ψ) = jacobiTypeQuotient c (χ ^ t) ψ := by
  have hσχ := MulChar.ringHomComp_eq_pow hχ hμ hσμ
  rcases eq_or_ne ψ 1 with rfl | hψ
  · refine map_jacobiTypeQuotient_of_compAddChar_eq_pow hσχ ?_ (b := 1) (by simp) c
    ext x
    simp
  -- `σ` sends a value `ζ ≠ 1` of `ψ`, a primitive `p`-th root of unity, to a power `ζ ^ b`.
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra! h
    exact hψ (by ext y; simp [h])
  set p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hψp : ψ ^ p = 1 := by
    ext y
    rw [_root_.pow_apply, _root_.one_apply, ψ.pow_char_eq_one p]
  have hζ : IsPrimitiveRoot (ψ x) p :=
    IsPrimitiveRoot.of_pow_eq_one_of_ne_one (ψ.pow_char_eq_one p x) hx
  obtain ⟨b, hbp, hσζ⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ (ψ x)) <| by
    rw [← map_pow, ψ.pow_char_eq_one p, map_one]
  -- `b` is prime to `p`, since `σ (ζ) ≠ 1`.
  have hb : IsUnit (b : F) := by
    refine Ne.isUnit fun h ↦ hx (σ.injective ?_)
    rw [map_one, ← hσζ, Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff F p b).1 h) hbp,
      pow_zero]
  exact map_jacobiTypeQuotient_of_compAddChar_eq_pow hσχ
    (MonoidHom.compAddChar_eq_pow hψp hζ (σ := σ.toMonoidHom) hσζ.symm) hb c

/-- **`J_c(χ, ψ)` has absolute value `1`.** For complex characters of a finite field with `ψ`
primitive, `J_c(χ, ψ) ≠ 0`, so `norm_jacobiTypeQuotient_of_ne_zero` applies. -/
theorem norm_jacobiTypeQuotient (c : ℕ) (χ : MulChar F ℂ) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖jacobiTypeQuotient c χ ψ‖ = 1 :=
  norm_jacobiTypeQuotient_of_ne_zero (jacobiTypeQuotient_ne_zero c χ hψ)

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

/-- For a primitive additive character `ψ`, changing `χ` by a character `η` that is congruent to
`1` at `v` on the units changes `j_c(χ, ψ)` by a factor congruent to `1` at `v`: the quotient is
`(g(χ η, ψ) / g(χ, ψ)) ^ c / (g(χ ^ c η ^ c, ψ) / g(χ ^ c, ψ))`. -/
theorem map_gaussSumPowDiv_mul_div_sub_one_lt_one (c : ℕ) (χ : MulChar F K) {η : MulChar F K}
    (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (gaussSumPowDiv c (χ * η) ψ / gaussSumPowDiv c χ ψ - 1) < 1 := by
  have hηc : ∀ a : Fˣ, v ((η ^ c) a - 1) < 1 := fun a ↦ by
    rw [MulChar.pow_apply_coe]; exact v.map_pow_sub_one_lt_one (hη a) c
  rw [gaussSumPowDiv_def, gaussSumPowDiv_def, mul_pow, div_div_div_comm, ← div_pow]
  exact v.map_div_sub_one_lt_one
    (v.map_pow_sub_one_lt_one (v.map_gaussSum_mul_div_sub_one_lt_one χ hη hψ) c)
    (v.map_gaussSum_mul_div_sub_one_lt_one (χ ^ c) hηc hψ)

/-- For a primitive additive character `ψ`, changing `χ` by a character `η` that is congruent to
`1` at `v` on the units changes `J_c(χ, ψ)` by a factor congruent to `1` at `v`: the quotient is
`(j_c(χ η, ψ) / j_c(χ, ψ)) / (j_c(χ⁻¹ η⁻¹, ψ) / j_c(χ⁻¹, ψ))`, and `η⁻¹` is again congruent
to `1`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one (c : ℕ) (χ : MulChar F K)
    {η : MulChar F K} (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  have hηinv : ∀ a : Fˣ, v (η⁻¹ a - 1) < 1 := fun a ↦ by
    rw [MulChar.inv_apply_eq_inv']; exact v.map_inv_sub_one_lt_one (hη a)
  rw [jacobiTypeQuotient_def, jacobiTypeQuotient_def, mul_inv, div_div_div_comm]
  exact v.map_div_sub_one_lt_one (v.map_gaussSumPowDiv_mul_div_sub_one_lt_one c χ hη hψ)
    (v.map_gaussSumPowDiv_mul_div_sub_one_lt_one c χ⁻¹ hηinv hψ)

/-- **The congruence of `J_c` at a prime `ℓ`.** If `ψ` is primitive, `η ^ ℓ = 1` for a prime `ℓ`
and `v` is a valuation with `v ℓ < 1`, then `J_c(χ η, ψ) / J_c(χ, ψ)` is congruent to `1`
at `v`. -/
theorem map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hvℓ : v ℓ < 1) (c : ℕ) (χ : MulChar F K) {η : MulChar F K} (hη : η ^ ℓ = 1)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (jacobiTypeQuotient c (χ * η) ψ / jacobiTypeQuotient c χ ψ - 1) < 1 := by
  refine v.map_jacobiTypeQuotient_mul_div_sub_one_lt_one c χ (fun a ↦ ?_) hψ
  refine v.map_sub_one_lt_one_of_pow_eq_one hℓ hvℓ ?_
  rw [← MulChar.pow_apply_coe, hη, MulChar.one_apply_coe]

end Valuation
