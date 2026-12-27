/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic
import TauCeti.NumberTheory.GaussSum.Valuation
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.RingTheory.Valuation.Basic

/-!
# Valuations of Jacobi-type quotients away from the characteristic

Let `F` be a finite field of characteristic `p` and `ψ` a primitive additive character of `F`,
with values in a field `K`. The Jacobi-type quotient `J_c(χ, ψ)` of
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Basic` is a unit at every place of `K` not above
`p`, and changing `χ` by a character of prime order `ℓ` changes `J_c(χ, ψ)` by a factor congruent
to `1` at every place above `ℓ`. The valuation of `J_c(χ, ψ)` above `p` is in
`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`.

## Main results

* `Valuation.map_jacobiTypeQuotient_eq_one`: over a finite field, for `ψ` primitive, `J_c(χ, ψ)`
  is a unit at every place not above the characteristic, as Gauss sums are
  (`Valuation.map_gaussSum_eq_one`).
* `Valuation.map_gaussSumPowDiv_mul_div_sub_one_lt_one`,
  `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one`: over a finite field, for `ψ`
  primitive, if `η` is congruent to `1` at a place on the units, then so are
  `j_c(χ η, ψ) / j_c(χ, ψ)` and `J_c(χ η, ψ) / J_c(χ, ψ)`.
* `Valuation.map_jacobiTypeQuotient_mul_div_sub_one_lt_one_of_pow_eq_one`: over a finite field,
  for `ψ` primitive, if `η ^ ℓ = 1` for a prime `ℓ`, then `J_c(χ η, ψ) / J_c(χ, ψ)` is congruent
  to `1` at every place above `ℓ`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2 (Stickelberger's theorem)
  and Theorem 15.1.
* K. Rubin, *Kolyvagin's system of Gauss sums*, in Arithmetic Algebraic Geometry (Texel, 1989),
  Progr. Math. 89 (1991), 309–324.
* These properties of `J_c` correspond to part of `New.OddPart.exists_isJacobiFamily` in
  `src/Lib/Cyclotomic/Stickelberger.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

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
