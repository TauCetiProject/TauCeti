/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Gauss-sum expansion of Kloosterman sums

Let `R` be a finite commutative ring, `χ` a multiplicative and `ψ` an additive character of `R`,
and `K(χ, ψ; a, b) = ∑_{x ∈ Rˣ} χ(x) ψ(a x + b x⁻¹)` the Kloosterman sum. Its multiplicative
Fourier transform in the second frequency is a product of two Gauss sums,
`∑_{b ∈ Rˣ} θ(b) K(χ, ψ; a, b) = g(θ, ψ) g(χ θ, ψ_a)` with `ψ_a = ψ.mulShift a`
(`TauCeti.sum_mulChar_mul_kloostermanSum`). This file inverts the transform with Tau Ceti's
Fourier expansion on the units, `TauCeti.card_units_mul_apply_eq_sum_mulChar_units`. With values
in a domain with enough roots of unity for the exponent of `Rˣ`, for every `a` and every unit `b`,

  `#Rˣ K(χ, ψ; a, b) = ∑_θ θ⁻¹(b) g(θ, ψ) g(χ θ, ψ_a)`,

the sum over all multiplicative characters `θ`. Over a field `K` with enough roots of unity for
the exponent of `Rˣ`, such as `ℂ`, one may divide by `#Rˣ`, and for a unit `a` Mathlib's
`gaussSum_mulShift_eq` gives `g(χ θ, ψ_a) = (χ θ)(a)⁻¹ g(χ θ, ψ)`. So for units `a` and `b`,

  `K(χ, ψ; a, b) = #Rˣ⁻¹ ∑_θ θ(b)⁻¹ (χ θ)(a)⁻¹ g(θ, ψ) g(χ θ, ψ)`.

On a finite field with `q` elements `#Rˣ = q - 1`, and this is the classical expansion: Katz
describes Kloosterman sums over a finite field as inverse multiplicative Fourier transforms of
products of Gauss sums.

The first formula needs a domain but not a field, and it holds for every first frequency `a`.
Neither formula assumes characteristic zero: both hold in positive characteristic under their
roots-of-unity hypothesis, which already makes the cast of `#Rˣ` nonzero in the value ring
(`TauCeti.natCast_card_ne_zero_of_hasEnoughRootsOfUnity`). The hypothesis that `b` is a unit
matters: for a nonunit `b`, in particular for `b = 0` in a nontrivial ring, every `θ(b)` vanishes
and both right sides are `0`, while `K(χ, ψ; a, 0)` is the Gauss sum `g(χ, ψ_a)`
(`TauCeti.kloostermanSum_zero_right`). In the same way the second formula needs `a` to be a unit:
for a nonunit `a`, such as `a = 0` in a nontrivial ring, its right side is `0`, while
`K(χ, ψ; 0, b) = χ(b) g(χ⁻¹, ψ)` for a unit `b` (`TauCeti.kloostermanSum_zero_unit`).

## Main results

* `TauCeti.card_units_mul_kloostermanSum_eq_sum_gaussSum`: with values in a domain with enough
  roots of unity for the exponent of `Rˣ`, `#Rˣ K(χ, ψ; a, b) = ∑_θ θ⁻¹(b) g(θ, ψ) g(χ θ, ψ_a)`
  for every `a` and every unit `b`.
* `TauCeti.kloostermanSum_eq_inv_mul_sum_gaussSum`: over a field with enough roots of unity for
  the exponent of `Rˣ`, the normalized expansion
  `K(χ, ψ; a, b) = #Rˣ⁻¹ ∑_θ θ(b)⁻¹ (χ θ)(a)⁻¹ g(θ, ψ) g(χ θ, ψ)` for units `a` and `b`.

## References

* N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Annals of Mathematics
  Studies 116, Princeton University Press, 1988, §4.0.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §5.5, for Kloosterman sums over
  finite fields.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [Fintype R]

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
theorem kloostermanSum_eq_inv_mul_sum_gaussSum (χ : MulChar R K) (ψ : AddChar R K) (a b : Rˣ) :
    kloostermanSum χ ψ a b = (Nat.card Rˣ : K)⁻¹ *
      ∑ θ : MulChar R K, (θ b)⁻¹ * ((χ * θ) a)⁻¹ * gaussSum θ ψ * gaussSum (χ * θ) ψ := by
  rw [← inv_mul_cancel_left₀ (natCast_card_ne_zero_of_hasEnoughRootsOfUnity K (G := Rˣ))
    (kloostermanSum χ ψ a b), card_units_mul_kloostermanSum_eq_sum_gaussSum]
  refine congrArg _ (sum_congr rfl fun θ _ ↦ ?_)
  rw [gaussSum_mulShift_eq, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
  ring

end Field

end TauCeti
