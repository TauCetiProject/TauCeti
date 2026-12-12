/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.LiftTrace
public import TauCeti.NumberTheory.HyperKloosterman.OrthogonalSum
import TauCeti.Algebra.CharP.Two
import TauCeti.NumberTheory.AddCharacter.Binary

/-!
# Carlitz's identity and the characteristic-two orthogonal identity

Let `F` be a finite field of characteristic two with `q` elements, `ψ₀` a nontrivial additive
character of `ZMod 2` with values in a domain `K`, and `ψ = ψ₀ ∘ Tr` (`AddChar.liftTrace`) the
trace character of `F`, where `Tr` is the trace to `ZMod 2`. For a unit `a` of `F`, Carlitz's
identity relates the classical Kloosterman sum `Kl₂(ψ, a) = ∑_{x ∈ Fˣ} ψ (x + a x⁻¹)` to the
hyper-Kloosterman sum of rank three,

  `Kl₂(ψ, a)² - q = Kl₃(ψ, a)`.

Together with the convolution identity for the even orthogonal sums
(`TauCeti.orthogonalSum_sub_card_eq_hyperKloosterman_of_one`) it gives, for every `n ≥ 1`,

  `U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)`,

where

  `U_n(ψ, a) = ∑_{x₁, …, x_{2n} ∈ Fˣ} ψ (x₁ + ⋯ + x_{2n} + a (x₁ + x₂) / (x₁ ⋯ x_{2n}))`.

This is the trace identity of the isomorphism, found by Xu and Zhu, between the Bessel
F-isocrystal of rank `2n + 1` and the standard representation of the odd orthogonal Bessel
F-isocrystal in characteristic two.

The proof of Carlitz's identity is elementary. Writing the pairs `(x, y)` of
`Kl₂(ψ, a)² = ∑_{x, y} ψ (x + y + a (x + y) / (x y))` as `(s z, s (1 - z))`
(`TauCeti.sq_hyperKloosterman_two_sub_card_eq_one_add_sum`) gives
`Kl₂(ψ, a)² - q = 1 + ∑_{s ∈ Fˣ} ∑_{z ∈ F} ψ (s + a / (s z (1 - z)))`, with `0⁻¹ = 0`, and
`z (1 - z) = z² + z` in characteristic two. The fiber of `z ↦ z² + z` over `w` has `1 + ψ w`
elements (`TauCeti.FiniteField.sum_comp_sq_add_self`), so the sum over `z` becomes a sum over `w`
weighted by `1 + ψ w`; the weight `1` contributes nothing, and the weight `ψ w` gives the sum
`∑_{s, w} ψ (w + s + a / (s w))` over `s ∈ Fˣ` and `w ∈ F`. Its terms with `w = 0` add up to
`∑_{s ∈ Fˣ} ψ s = -1` and the others to `Kl₃(ψ, a)`, so it is `Kl₃(ψ, a) - 1`
(`TauCeti.sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one`), leaving
`Kl₂(ψ, a)² - q = Kl₃(ψ, a)`.

## Main statements

* `TauCeti.sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three`: Carlitz's identity
  `Kl₂(ψ, a)² - q = Kl₃(ψ, a)` for the trace character.
* `TauCeti.orthogonalSum_sub_card_eq_hyperKloosterman`: `U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)` for
  `n ≥ 1` and the trace character.

## References

* L. Carlitz, *A note on exponential sums*, Pacific J. Math. 30 (1969), 35–37, identity (4).
* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §1.2.9 and Corollary 5.3.11.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] {K : Type*} [CommRing K]
  [IsDomain K] {ψ₀ : AddChar (ZMod 2) K}

/-- **Carlitz's identity.** Over a finite field `F` of characteristic two with `q` elements, for
the trace character `ψ = ψ₀ ∘ Tr` of a nontrivial character `ψ₀` of `ZMod 2` with values in a
domain, and for every unit `a`, `Kl₂(ψ, a)² - q = Kl₃(ψ, a)`. -/
theorem sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three (hψ₀ : ψ₀ ≠ 1) (a : Fˣ) :
    hyperKloosterman F 2 (ψ₀.liftTrace F) a ^ 2 - Nat.card F =
      hyperKloosterman F 3 (ψ₀.liftTrace F) a := by
  classical
  have := Fintype.ofFinite F
  have := charP_two_of_algebra_zmod_two F
  set ψ := ψ₀.liftTrace F
  have hψ : ψ ≠ 1 := AddChar.liftTrace_eq_one_iff.not.mpr hψ₀
  -- in characteristic two `z (1 - z) = z² + z`, and the sum over the fiber of `z ↦ z² + z` over
  -- `w` is weighted by `1 + ψ w`; the weight `1` gives `ψ s ∑_w ψ (a / (s w)) = 0`
  have h₃ (s : Fˣ) : ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) =
      ∑ w : F, ψ (w + s + a * (s * w)⁻¹) := by
    simp_rw [show ∀ z : F, z * (1 - z) = z ^ 2 + z from fun z ↦ by
      linear_combination (-z ^ 2) * CharTwo.two_eq_zero (R := F)]
    rw [FiniteField.sum_comp_sq_add_self hψ₀ fun w : F ↦ ψ (s + a * (s * w)⁻¹)]
    have h₀ : ∑ w : F, ψ (a * (s * w)⁻¹) = 0 := by
      rw [← AddChar.sum_eq_zero_of_ne_one hψ]
      refine Fintype.sum_equiv ((Equiv.inv F).trans (Units.mulLeft (a * s⁻¹))) _ _ fun w ↦ ?_
      simp only [Equiv.trans_apply, Equiv.inv_apply, Units.mulLeft_apply, Units.val_mul,
        Units.val_inv_eq_inv_val, mul_inv]
      ring_nf
    simp only [add_mul, one_mul, sum_add_distrib, AddChar.map_add_eq_mul (ψ := ψ) (s : F),
      ← mul_sum, h₀, mul_zero, zero_add]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [add_assoc, AddChar.map_add_eq_mul ψ w, AddChar.liftTrace_apply ψ₀ w,
      AddChar.map_add_eq_mul ψ (s : F)]
  rw [sq_hyperKloosterman_two_sub_card_eq_one_add_sum hψ, sum_congr rfl fun s _ ↦ h₃ s,
    sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one hψ]
  ring

/-- **The characteristic-two orthogonal identity.** Over a finite field `F` of characteristic two
with `q` elements, for the trace character `ψ = ψ₀ ∘ Tr` of a nontrivial character `ψ₀` of
`ZMod 2` with values in a domain, every `n ≥ 1` and every unit `a`,
`U_n(ψ, a) - q = Kl_{2n+1}(ψ, a)`. At `n = 1` this is Carlitz's identity. -/
theorem orthogonalSum_sub_card_eq_hyperKloosterman (hψ₀ : ψ₀ ≠ 1) {n : ℕ} (hn : 1 ≤ n)
    (a : Fˣ) :
    orthogonalSum F n (ψ₀.liftTrace F) a - Nat.card F =
      hyperKloosterman F (2 * n + 1) (ψ₀.liftTrace F) a :=
  orthogonalSum_sub_card_eq_hyperKloosterman_of_one (fun u ↦ by
    rw [orthogonalSum_one]
    exact sq_hyperKloosterman_two_sub_card_eq_hyperKloosterman_three hψ₀ u) hn a

end TauCeti
