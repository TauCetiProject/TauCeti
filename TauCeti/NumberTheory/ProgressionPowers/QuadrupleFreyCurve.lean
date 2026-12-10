/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import TauCeti.NumberTheory.ProgressionPowers.SignedFactorization
import TauCeti.Data.Nat.Prime.Basic

/-!
# The Frey curve of an equal-sum quadruple

Write `t_r = n + r d`. For an equal-sum quadruple `(j₁, i₁, i₂, j₂)`, with outer product
`A = t_{j₁} t_{j₂}`, inner product `B = t_{i₁} t_{i₂}` and `κ = j₁ j₂ - i₁ i₂`, the equal-sum
condition `i₁ + i₂ = j₁ + j₂` cancels the linear terms of the two products, so

  `A - B = κ d²`.

The Frey curve of the quadruple is `Y² = X (X² + 2 κ d X + κ A)` over `ℚ`. Its discriminant and
`c₄` are

  `Δ = -64 κ³ A² B`,  `c₄ = 16 κ (4 κ d² - 3 A)`,

so it is elliptic when the four terms are nonzero and `κ ≠ 0`, in particular for an equal-sum
quadruple of a nontrivial primitive solution of `∏ (n + i d) = y^ℓ`. For such a solution, at a
prime `p` at least the length and not dividing `κ`, the exponent `ℓ` divides the valuation of `Δ`
at `p`. For a signed factorization `t_r = A_r z_r^ℓ` the identity `A - B = κ d²` becomes the
generalized Fermat equation
`A_{j₁} A_{j₂} (z_{j₁} z_{j₂})^ℓ - A_{i₁} A_{i₂} (z_{i₁} z_{i₂})^ℓ = κ d²`.

## Main definitions

* `TauCeti.ProgressionPowers.quadrupleFreyCurve`: the curve `Y² = X (X² + 2 κ d X + κ A)`.

## Main results

* `IsSignedFactorization.coeff_mul_coeff_mul_pow_sub_coeff_mul_coeff_mul_pow`: the generalized
  Fermat equation of an equal-sum quadruple.
* `quadrupleFreyCurve_Δ`, `quadrupleFreyCurve_c₄`: the discriminant and `c₄`.
* `PrimitiveSolution.isElliptic_quadrupleFreyCurve`: the Frey curve of an equal-sum quadruple of a
  primitive solution is elliptic.
* `padicValRat_quadrupleFreyCurve_Δ`: at an odd prime, when `Δ ≠ 0`,
  `v_p(Δ) = 3 v_p(κ) + 2 v_p(A) + v_p(B)`.
* `dvd_padicValRat_quadrupleFreyCurve_Δ`: at a prime at least the length and prime to `κ`, `ℓ`
  divides the valuation of the discriminant.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §3.2, equations (11)–(13), and Lemma 3.4.
-/

public section

namespace TauCeti.ProgressionPowers

open WeierstrassCurve

variable (n d : ℤ) (j₁ i₁ i₂ j₂ : ℕ)

/-- The Frey curve `Y² = X (X² + 2 κ d X + κ A)` over `ℚ` of the quadruple `(j₁, i₁, i₂, j₂)`, where
`κ = j₁ j₂ - i₁ i₂` and `A = t_{j₁} t_{j₂}` is the product of the outer terms. -/
def quadrupleFreyCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ)
  a₃ := 0
  a₄ := ((quadrupleKappa j₁ i₁ i₂ j₂ * (n.progressionTerm d j₁ * n.progressionTerm d j₂) : ℤ) : ℚ)
  a₆ := 0

@[simp] theorem quadrupleFreyCurve_a₁ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₁ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₂ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₂ =
    ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ) := (rfl)

@[simp] theorem quadrupleFreyCurve_a₃ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₃ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₄ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₄ =
    ((quadrupleKappa j₁ i₁ i₂ j₂ * (n.progressionTerm d j₁ * n.progressionTerm d j₂) : ℤ) : ℚ) :=
  (rfl)

@[simp] theorem quadrupleFreyCurve_a₆ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₆ = 0 := (rfl)

variable {n d j₁ i₁ i₂ j₂}

/-- **The discriminant of the Frey curve of an equal-sum quadruple is `-64 κ³ A² B`.** -/
theorem quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      ((-64 * quadrupleKappa j₁ i₁ i₂ j₂ ^ 3 *
          (n.progressionTerm d j₁ * n.progressionTerm d j₂) ^ 2 *
          (n.progressionTerm d i₁ * n.progressionTerm d i₂) : ℤ) : ℚ) := by
  have key :=
    progressionTerm_mul_sub_progressionTerm_mul_eq_quadrupleKappa_mul_sq (n := n) (d := d) hs
  rw [Δ, b₂, b₄, b₆, b₈]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄, quadrupleFreyCurve_a₆]
  push_cast
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  linear_combination
    (-64 * (quadrupleKappa j₁ i₁ i₂ j₂ : ℚ) ^ 3 *
      ((n.progressionTerm d j₁ : ℚ) * n.progressionTerm d j₂) ^ 2) * key'

/-- The `c₄` of the Frey curve of a quadruple is `16 κ (4 κ d² - 3 A)`. -/
theorem quadrupleFreyCurve_c₄ :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).c₄ =
      ((16 * quadrupleKappa j₁ i₁ i₂ j₂ * (4 * quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 -
          3 * (n.progressionTerm d j₁ * n.progressionTerm d j₂)) : ℤ) : ℚ) := by
  rw [c₄, b₂, b₄]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄]
  push_cast
  ring

/-- **The Frey curve of an equal-sum quadruple of nonzero terms with `κ ≠ 0` is elliptic.** -/
theorem isElliptic_quadrupleFreyCurve (hs : i₁ + i₂ = j₁ + j₂)
    (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ≠ 0) (hj₁ : n.progressionTerm d j₁ ≠ 0)
    (hi₁ : n.progressionTerm d i₁ ≠ 0) (hi₂ : n.progressionTerm d i₂ ≠ 0)
    (hj₂ : n.progressionTerm d j₂ ≠ 0) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  rw [isElliptic_iff, quadrupleFreyCurve_Δ hs, isUnit_iff_ne_zero, Int.cast_ne_zero]
  simp [hκ, hj₁, hi₁, hi₂, hj₂]

variable {k ℓ : ℕ} {y : ℤ}

/-- **The Frey curve of an equal-sum quadruple of a primitive solution is elliptic.** -/
theorem PrimitiveSolution.isElliptic_quadrupleFreyCurve (hS : PrimitiveSolution n d k y ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  have hm' := (mem_equalSumQuadruples ..).mp hm
  exact ProgressionPowers.isElliptic_quadrupleFreyCurve hm'.2.2.2.2.2.2.2
    (quadrupleKappa_ne_zero hm) (hS.progressionTerm_ne_zero hm'.1)
    (hS.progressionTerm_ne_zero hm'.2.1) (hS.progressionTerm_ne_zero hm'.2.2.1)
    (hS.progressionTerm_ne_zero hm'.2.2.2.1)

/-- **The generalized Fermat equation of an equal-sum quadruple.** For a signed factorization
`t_r = A_r z_r^ℓ` and index pairs with equal sums,
`A_{j₁} A_{j₂} (z_{j₁} z_{j₂})^ℓ - A_{i₁} A_{i₂} (z_{i₁} z_{i₂})^ℓ = κ d²`. -/
theorem IsSignedFactorization.coeff_mul_coeff_mul_pow_sub_coeff_mul_coeff_mul_pow
    {A : Fin k → ℕ} {z : Fin k → ℤ} (h : IsSignedFactorization n d k ℓ A z)
    {j₁ i₁ i₂ j₂ : Fin k} (hs : (i₁ : ℕ) + i₂ = j₁ + j₂) :
    ((A j₁ : ℤ) * A j₂) * (z j₁ * z j₂) ^ ℓ - ((A i₁ : ℤ) * A i₂) * (z i₁ * z i₂) ^ ℓ =
      quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 := by
  rw [← progressionTerm_mul_sub_progressionTerm_mul_eq_quadrupleKappa_mul_sq hs,
    h.term_eq, h.term_eq, h.term_eq, h.term_eq]
  ring

/-! ### Valuations of the discriminant -/

/-- At an odd prime, when the discriminant of the Frey curve of an equal-sum quadruple is nonzero,
its valuation is `3 v_p(κ) + 2 v_p(A) + v_p(B)`. -/
theorem padicValRat_quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hΔ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ ≠ 0) :
    padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      3 * padicValInt p (quadrupleKappa j₁ i₁ i₂ j₂) +
        2 * padicValInt p (n.progressionTerm d j₁ * n.progressionTerm d j₂) +
        padicValInt p (n.progressionTerm d i₁ * n.progressionTerm d i₂) := by
  rw [quadrupleFreyCurve_Δ hs] at hΔ ⊢
  generalize n.progressionTerm d j₁ * n.progressionTerm d j₂ = a at hΔ ⊢
  generalize n.progressionTerm d i₁ * n.progressionTerm d i₂ = b at hΔ ⊢
  generalize quadrupleKappa j₁ i₁ i₂ j₂ = κ at hΔ ⊢
  have hκ : κ ≠ 0 := by rintro rfl; simp at hΔ
  have ha : a ≠ 0 := by rintro rfl; simp at hΔ
  have hb : b ≠ 0 := by rintro rfl; simp at hΔ
  have h64 : padicValRat p 64 = 0 := by
    have h2 : ¬ (p : ℤ) ∣ 2 ^ 6 := by exact_mod_cast Nat.Prime.not_dvd_two_pow hp.out hp2 6
    have := padicValRat.of_int (p := p) (z := 2 ^ 6)
    rw [padicValInt.eq_zero_of_not_dvd h2] at this
    simpa using this
  push_cast
  simp [padicValRat.mul, h64, hκ, ha, hb]

/-- At a prime at least the length, the exponent of a primitive progression power divides the
valuation of the product of any two terms. -/
private theorem dvd_padicValInt_progressionTerm_mul_progressionTerm (hgcd : n.gcd d = 1)
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ) {p : ℕ} [hp : Fact p.Prime]
    (hk : k ≤ p) {r s : ℕ} (hr : r < k) (hs : s < k) :
    ℓ ∣ padicValInt p (n.progressionTerm d r * n.progressionTerm d s) := by
  rcases eq_or_ne (n.progressionTerm d r) 0 with h | h
  · simp [h]
  rcases eq_or_ne (n.progressionTerm d s) 0 with h' | h'
  · simp [h']
  rw [padicValInt.mul h h']
  exact dvd_add (dvd_padicValInt_progressionTerm hgcd hprod hp.out hk hr)
    (dvd_padicValInt_progressionTerm hgcd hprod hp.out hk hs)

/-- **At a prime at least the length and prime to `κ`, the exponent of a primitive progression
power divides the valuation of the discriminant of the Frey curve of each equal-sum
quadruple.** -/
theorem dvd_padicValRat_quadrupleFreyCurve_Δ (hgcd : n.gcd d = 1)
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) {p : ℕ} (hp : p.Prime) (hk : k ≤ p)
    (hκ : ¬ (p : ℤ) ∣ quadrupleKappa j₁ i₁ i₂ j₂) :
    (ℓ : ℤ) ∣ padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ := by
  have := Fact.mk hp
  have hm' := (mem_equalSumQuadruples ..).mp hm
  rcases eq_or_ne (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ 0 with h0 | h0
  · simp [h0]
  rw [padicValRat_quadrupleFreyCurve_Δ hm'.2.2.2.2.2.2.2 (by omega) h0,
    padicValInt.eq_zero_of_not_dvd hκ, Nat.cast_zero, mul_zero, zero_add]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
    (dvd_padicValInt_progressionTerm_mul_progressionTerm hgcd hprod hk hm'.1 hm'.2.2.2.1)) _)
    (Int.natCast_dvd_natCast.mpr
      (dvd_padicValInt_progressionTerm_mul_progressionTerm hgcd hprod hk hm'.2.1 hm'.2.2.1))

end TauCeti.ProgressionPowers
