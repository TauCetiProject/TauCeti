/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Gauss-sum expansion of Kloosterman sums

Let `R` be a finite commutative ring, `χ` a multiplicative and `ψ` an additive character of `R`,
and `K(χ, ψ; a, b) = ∑_{x ∈ Rˣ} χ(x) ψ(a x + b x⁻¹)` the Kloosterman sum. Its multiplicative
Fourier transform in the second frequency factors into two Gauss sums: for every character `θ`,

  `∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)`,

with `ψ_a = ψ.mulShift a`. Fourier inversion on `Rˣ` then expresses the Kloosterman sum through
Gauss sums. Over a field `K` with enough roots of unity for the exponent of `Rˣ`, such as `ℂ`, for
units `a` and `b`,

  `K(χ, ψ; a, b) = #Rˣ⁻¹ ∑_θ θ(b)⁻¹ (χ θ)(a)⁻¹ g(θ, ψ) g(χ θ, ψ)`.

On a finite field with `q` elements `#Rˣ = q - 1`, and this is the classical expansion. The
hypothesis that `a` and `b` are units matters: for `b = 0` the right side vanishes while
`K(χ; a, 0)` is a Gauss sum.

## Main results

* `TauCeti.sum_mulChar_mul_kloostermanSum`: the transform in the second frequency is
  `g(θ, ψ) g(χ θ, ψ_a)`.
* `TauCeti.card_units_mul_kloostermanSum_eq_sum_gaussSum`: with values in a domain with enough
  roots of unity, `#Rˣ K(χ, ψ; a, b) = ∑_θ θ⁻¹(b) g(θ, ψ) g(χ θ, ψ_a)` for every `a` and every unit
  `b`. It has no division, so it holds also in positive characteristic.
* `TauCeti.kloostermanSum_eq_sum_gauss`: the normalized expansion over a field, for units `a`
  and `b`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §11.7.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §5.5.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [Fintype R]

/-- **The multiplicative transform in the second frequency.** For characters `χ`, `θ` and `ψ`,
`∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)`, where `ψ_a = ψ.mulShift a`. -/
theorem sum_mulChar_mul_kloostermanSum [Fintype Rˣ] {R' : Type*} [CommRing R']
    (χ θ : MulChar R R') (ψ : AddChar R R') (a : R) :
    ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
  -- For a unit `x`, the inner sum over `b` is `K(θ; x⁻¹, 0) = θ(x) g(θ, ψ)`.
  have inner (x : Rˣ) : ∑ b : Rˣ, θ b * ψ (b * ↑x⁻¹) = θ x * gaussSum θ ψ := by
    have h := kloostermanSum_unit_zero θ ψ x⁻¹
    rw [MulChar.inv_apply_coe, inv_inv, kloostermanSum_def] at h
    rw [← h]
    exact sum_congr rfl fun b _ ↦ by rw [zero_mul, add_zero, mul_comm (↑x⁻¹ : R)]
  calc ∑ b : Rˣ, θ b * kloostermanSum χ ψ a b
      = ∑ x : Rˣ, χ x * ψ (a * x) * ∑ b : Rˣ, θ b * ψ (b * ↑x⁻¹) := by
        simp_rw [kloostermanSum_def, mul_sum, AddChar.map_add_eq_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ = ∑ x : Rˣ, (χ * θ) x * ψ.mulShift a x * gaussSum θ ψ := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [inner, MulChar.mul_apply, AddChar.mulShift_apply]
        ring
    _ = gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a) := by
        rw [← sum_mul, mul_comm]
        simp only [gaussSum, MulChar.sum_mul_eq_sum_units]

section Domain

variable {R' : Type*} [CommRing R'] [IsDomain R'] [HasEnoughRootsOfUnity R' (Monoid.exponent Rˣ)]
  [Fintype (MulChar R R')]

/-- **Fourier inversion of the transform.** With values in a domain with enough roots of unity
for the exponent of `Rˣ`, for every `a` and every unit `b`,
`#Rˣ K(χ, ψ; a, b) = ∑_θ θ⁻¹(b) g(θ, ψ) g(χ θ, ψ_a)`, the sum over all characters `θ`. -/
theorem card_units_mul_kloostermanSum_eq_sum_gaussSum (χ : MulChar R R') (ψ : AddChar R R')
    (a : R) (b : Rˣ) :
    (Nat.card Rˣ : R') * kloostermanSum χ ψ a b =
      ∑ θ : MulChar R R', θ⁻¹ b * (gaussSum θ ψ * gaussSum (χ * θ) (ψ.mulShift a)) := by
  classical
  rw [card_units_mul_apply_eq_sum_mulChar_units (fun y : Rˣ ↦ kloostermanSum χ ψ a y) b]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun θ ↦ ?_
  simp_rw [Equiv.inv_apply, inv_inv, ← sum_mulChar_mul_kloostermanSum, mul_comm (θ⁻¹ _)]

end Domain

section Field

variable {K : Type*} [Field K] [HasEnoughRootsOfUnity K (Monoid.exponent Rˣ)]
  [Fintype (MulChar R K)]

/-- **The Gauss-sum expansion.** Over a field `K` with enough roots of unity for the exponent of
`Rˣ`, such as `ℂ`, for units `a` and `b`,
`K(χ, ψ; a, b) = #Rˣ⁻¹ ∑_θ θ(b)⁻¹ (χ θ)(a)⁻¹ g(θ, ψ) g(χ θ, ψ)`. On a finite field with `q`
elements, `#Rˣ = q - 1`. -/
theorem kloostermanSum_eq_sum_gauss (χ : MulChar R K) (ψ : AddChar R K) (a b : Rˣ) :
    kloostermanSum χ ψ a b = (Nat.card Rˣ : K)⁻¹ *
      ∑ θ : MulChar R K, (θ b)⁻¹ * ((χ * θ) a)⁻¹ * gaussSum θ ψ * gaussSum (χ * θ) ψ := by
  rw [← inv_mul_cancel_left₀ (natCast_card_ne_zero_of_hasEnoughRootsOfUnity K (G := Rˣ))
    (kloostermanSum χ ψ a b), card_units_mul_kloostermanSum_eq_sum_gaussSum]
  refine congrArg _ (sum_congr rfl fun θ _ ↦ ?_)
  rw [gaussSum_mulShift_eq, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
  ring

end Field

end TauCeti
