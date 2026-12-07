/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.HyperKloosterman.OrthogonalSum
public import TauCeti.NumberTheory.HyperKloosterman.QuadraticHypergeometric
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# The odd-characteristic orthogonal identity

Let `F` be a finite field of odd characteristic with `q` elements, `ρ` its quadratic character,
`ψ` an additive character of `F` with values in a domain `K`, and
`g = ∑_y ρ(y) ψ (-y)` the quadratic Gauss sum of `ψ⁻¹`. For a unit `a` of `F`, the square of the
classical Kloosterman sum `Kl₂(ψ, a) = ∑_{x ∈ Fˣ} ψ (x + a x⁻¹)` is related to the quadratic
hypergeometric sum `H₃(ψ, b) = ∑_{x₁ x₂ x₃ = b y} ψ (x₁ + x₂ + x₃ - y) ρ(y)`
(`TauCeti.quadraticHypergeometricSum`) by

  `g (Kl₂(ψ, a)² - q) = H₃(ψ, 4a)`.

Together with the convolution identity for the even orthogonal sums
(`TauCeti.orthogonalSum_sub_card_eq_sum`) and for the quadratic hypergeometric sums
(`TauCeti.quadraticHypergeometricSum_add`) it gives, for every `n ≥ 1`,

  `g (U_n(ψ, a) - q) = H_{2n+1}(ψ, 4a)`,

where `U_n(ψ, a) = ∑_{x₁, …, x_{2n} ∈ Fˣ} ψ (x₁ + ⋯ + x_{2n} + a (x₁ + x₂) / (x₁ ⋯ x_{2n}))`.
This is the trace identity of the comparison, found by Xu and Zhu, between the standard
representation of the odd orthogonal Bessel F-isocrystal and a hypergeometric F-isocrystal in odd
characteristic. For the trivial character both sides vanish.

The proof of the case `n = 1` is elementary. Writing the pairs `(x, y)` of
`Kl₂(ψ, a)² = ∑_{x, y} ψ (x + y + a (x + y) / (x y))` as `(s z, s (1 - z))`
(`TauCeti.sq_hyperKloosterman_two_sub_card_eq_one_add_sum`) gives
`Kl₂(ψ, a)² - q = 1 + ∑_{s ∈ Fˣ} ∑_{z ∈ F} ψ (s + a / (s z (1 - z)))`, with `0⁻¹ = 0`. Since
`4 z (1 - z) = 1 - w²` for `w = 2 z - 1`, and `v = w²` has `1 + ρ(v)` square roots `w`, the inner
sum is `∑_v ρ(v) ψ (s + 4a / (s (1 - v)))`; the weight `1` contributes nothing, as `ψ` sums to
zero. Multiplying by `g` and expanding `g ρ(v) = ∑_y ρ(y) ψ (-y v)`, the substitution
`v = 1 - t` turns the sum into `∑_y ρ(y) ψ (-y) ∑_{s ∈ Fˣ} ∑_{t ∈ F} ψ (y t + s + 4a / (s t))`.
For a unit `y` the double sum is `Kl₃(ψ, 4a y) - 1`
(`TauCeti.sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one`), so the whole is
`H₃(ψ, 4a) - g`, and adding `g` gives the identity.

## Main statements

* `TauCeti.gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum`:
  `g (Kl₂(ψ, a)² - q) = H₃(ψ, 4a)`.
* `TauCeti.gaussSum_mul_orthogonalSum_sub_card_eq_quadraticHypergeometricSum`:
  `g (U_n(ψ, a) - q) = H_{2n+1}(ψ, 4a)` for `n ≥ 1`.

## References

* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §1.2.9 and Corollary 5.3.11.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K : Type*} [CommRing K] [IsDomain K]
  {ψ : AddChar F K}

omit [IsDomain K] in
/-- In odd characteristic the quadratic Gauss sum of the trivial additive character vanishes, as
`ρ` sums to zero. -/
private theorem gaussSum_quadraticChar_inv_one (hF : ringChar F ≠ 2) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) (1 : AddChar F K)⁻¹ = 0 := by
  simp only [gaussSum, inv_one, one_apply, mul_one, MulChar.ringHomComp_apply, eq_intCast]
  rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]

/-- The quadratic Gauss sum `g = ∑_y ρ(y) ψ (-y)` times `ρ(v)` is the shifted Gauss sum
`∑_y ρ(y) ψ (-(y v))`. -/
private theorem gaussSum_mul_quadraticChar (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) (v : F) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ * quadraticChar F v =
      ∑ y : F, (quadraticChar F y : K) * ψ (-(y * v)) := by
  have h := sum_quadraticChar_mul_addChar_mul hF hψ (-v)
  have h₁ := sum_quadraticChar_mul_addChar_mul hF hψ (-1)
  simp only [mul_neg, mul_one] at h h₁
  simp only [gaussSum, AddChar.inv_apply, MulChar.ringHomComp_apply, eq_intCast]
  rw [h₁, h, neg_eq_neg_one_mul v, map_mul, Int.cast_mul]
  ring

/-- For a unit `b = 4a`, substituting `z = (1 + w) / 2`, so that `z (1 - z) = (1 - w²) / 4`, and
grouping `w` by `v = w²`, which has `1 + ρ(v)` square roots, gives
`∑_z ψ (s + a / (s z (1 - z))) = ∑_v ρ(v) ψ (s + b / (s (1 - v)))`; the weight `1` contributes
`ψ s ∑_v ψ (b / (s (1 - v))) = 0`. -/
private theorem sum_addChar_add_mul_mul_one_sub_inv (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1)
    {a b : Fˣ} (hb : (b : F) = 4 * a) (s : Fˣ) :
    ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) =
      ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using h2
  have h₁ : ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) =
      ∑ w : F, ψ (s + b * (s * (1 - 1 * w ^ 2))⁻¹) := by
    refine (Fintype.sum_equiv ((Equiv.addLeft 1).trans (Equiv.divRight₀ 2 h2))
      (fun w ↦ ψ (s + b * (s * (1 - 1 * w ^ 2))⁻¹)) (fun z ↦ ψ (s + a * (s * (z * (1 - z)))⁻¹))
      fun w ↦ congrArg ψ ?_).symm
    rw [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.divRight₀_apply,
      show (1 + w) / 2 * (1 - (1 + w) / 2) = (1 - 1 * w ^ 2) * 4⁻¹ by field_simp; ring,
      ← mul_assoc, mul_inv (s * (1 - 1 * w ^ 2) : F), inv_inv, hb]
    ring
  have h₀ : ∑ v : F, ψ (s + b * (s * (1 - v))⁻¹) = 0 := by
    simp_rw [AddChar.map_add_eq_mul, ← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    rw [← AddChar.sum_eq_zero_of_ne_one hψ]
    refine Fintype.sum_equiv ((Equiv.subLeft 1).trans ((Equiv.inv F).trans
      (Units.mulLeft (b * s⁻¹)))) _ _ fun v ↦ congrArg ψ ?_
    simp only [Equiv.trans_apply, Equiv.subLeft_apply, Equiv.inv_apply, Units.mulLeft_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
    ring
  rw [h₁, sum_comp_mul_sq hF one_ne_zero fun v ↦ ψ (s + b * (s * (1 - v))⁻¹)]
  simp only [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, sum_add_distrib, h₀,
    zero_add]

/-- For units `b` and `y`, substituting `w = y t` gives
`∑_{s ∈ Fˣ} ∑_{t ∈ F} ψ (y t + s + b / (s t)) = Kl₃(ψ, b y) - 1`. -/
private theorem sum_units_sum_mul_add_add_mul_inv (hψ : ψ ≠ 1) (b y : Fˣ) :
    ∑ s : Fˣ, ∑ t : F, ψ (y * t + s + b * (s * t)⁻¹) = hyperKloosterman F 3 ψ (b * y) - 1 := by
  rw [← sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one hψ]
  refine sum_congr rfl fun s _ ↦ Fintype.sum_equiv (Units.mulLeft y) _ _ fun t ↦ congrArg ψ ?_
  simp only [Units.mulLeft_apply, Units.val_mul, mul_inv]
  linear_combination (-(b * (s : F)⁻¹ * t⁻¹)) * mul_inv_cancel₀ y.ne_zero

/-- Multiplying the double sum `∑_{s ∈ Fˣ} ∑_v ρ(v) ψ (s + b / (s (1 - v)))` by the Gauss sum
`g = ∑_y ρ(y) ψ (-y)` gives `H₃(ψ, b) - g`, written as `∑_{y ∈ Fˣ} ρ(y) ψ (-y) Kl₃(ψ, b y) - g`. -/
private theorem gaussSum_mul_sum_sum_eq_sub (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) (b : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        ∑ s : Fˣ, ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) =
      ∑ y : Fˣ, quadraticChar F y * ψ (-y) * hyperKloosterman F 3 ψ (b * y) -
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ := by
  have hg : gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ =
      ∑ y : Fˣ, (quadraticChar F y : K) * ψ (-y) := by
    rw [gaussSum, Fintype.sum_eq_add_sum_units]
    simp
  have hgρ (v : F) := gaussSum_mul_quadraticChar hF hψ v
  set g := gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹
  -- expand `g ρ(v) = ∑_y ρ(y) ψ (-(y v))` and substitute `v = 1 - t`
  have h₁ (s : Fˣ) : g * ∑ v : F, (quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹) =
      ∑ y : F, quadraticChar F y * ψ (-y) * ∑ t : F, ψ (y * t + s + b * (s * t)⁻¹) := by
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.subLeft 1)
      (fun t ↦ g * ((quadraticChar F (1 - t) : K) * ψ (s + b * (s * t)⁻¹)))
      (fun v ↦ g * ((quadraticChar F v : K) * ψ (s + b * (s * (1 - v))⁻¹)))
      fun t ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel]]
    simp_rw [← mul_assoc, hgρ, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  -- the term `y = 0` vanishes, and for a unit `y` the double sum is `Kl₃(ψ, b y) - 1`
  rw [mul_sum, sum_congr rfl fun s _ ↦ h₁ s, sum_comm]
  simp_rw [← mul_sum]
  rw [Fintype.sum_eq_add_sum_units, quadraticChar_zero, Int.cast_zero, zero_mul, zero_mul,
    zero_add]
  simp_rw [sum_units_sum_mul_add_add_mul_inv hψ b, mul_sub, mul_one, sum_sub_distrib, ← hg]

/-- **The orthogonal identity for `n = 1`.** Over a finite field `F` of odd characteristic with
`q` elements, with quadratic character `ρ`, for every additive character `ψ` with values in a
domain and every unit `a`, the quadratic Gauss sum `g = ∑_y ρ(y) ψ (-y)` satisfies
`g (Kl₂(ψ, a)² - q) = H₃(ψ, 4a)`. -/
theorem gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum
    (hF : ringChar F ≠ 2) (ψ : AddChar F K) (a : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        (hyperKloosterman F 2 ψ a ^ 2 - Nat.card F) =
      quadraticHypergeometricSum F 3 ψ (4 * a) := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [gaussSum_quadraticChar_inv_one hF, zero_mul, quadraticHypergeometricSum_one_addChar hF]
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 * 2 by norm_num] using Ring.two_ne_zero hF
  have hb : ((Units.mk0 4 h4 * a : Fˣ) : F) = 4 * a := by rw [Units.val_mul, Units.val_mk0]
  rw [← hb, quadraticHypergeometricSum_eq_sum_mul_hyperKloosterman,
    sq_hyperKloosterman_two_sub_card_eq_one_add_sum hψ,
    sum_congr rfl fun s _ ↦ sum_addChar_add_mul_mul_one_sub_inv hF hψ hb s, mul_add, mul_one,
    gaussSum_mul_sum_sum_eq_sub hF hψ]
  ring

/-- **The odd-characteristic orthogonal identity.** Over a finite field `F` of odd characteristic
with `q` elements, with quadratic character `ρ`, for every additive character `ψ` with values in a
domain, every `n ≥ 1` and every unit `a`, the quadratic Gauss sum `g = ∑_y ρ(y) ψ (-y)` satisfies
`g (U_n(ψ, a) - q) = H_{2n+1}(ψ, 4a)`. -/
theorem gaussSum_mul_orthogonalSum_sub_card_eq_quadraticHypergeometricSum (hF : ringChar F ≠ 2)
    (ψ : AddChar F K) {n : ℕ} (hn : 1 ≤ n) (a : Fˣ) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ⁻¹ *
        (orthogonalSum F n ψ a - Nat.card F) =
      quadraticHypergeometricSum F (2 * n + 1) ψ (4 * a) := by
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [gaussSum_quadraticChar_inv_one hF, zero_mul, quadraticHypergeometricSum_one_addChar hF]
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 * 2 by norm_num] using Ring.two_ne_zero hF
  -- both sides are convolutions with the hyper-Kloosterman sums of rank `2n - 2`; substitute
  -- `u ↦ 4 u` in the convolution for `H_{2n+1}`
  have hb (u : Fˣ) : ((Units.mk0 4 h4 * u : Fˣ) : F) = 4 * u := by
    rw [Units.val_mul, Units.val_mk0]
  rw [orthogonalSum_sub_card_eq_sum hψ, mul_sum, show 2 * n + 1 = 3 + (2 * n - 2) by omega,
    ← hb, quadraticHypergeometricSum_add]
  refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 4 h4)) _ _ fun u ↦ ?_
  rw [← mul_assoc, gaussSum_mul_sq_hyperKloosterman_two_sub_card_eq_quadraticHypergeometricSum hF,
    Equiv.coe_mulLeft, hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end TauCeti
