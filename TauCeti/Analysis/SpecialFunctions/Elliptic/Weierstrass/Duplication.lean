/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Addition
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# Duplication formulas and symmetric addition theorems for the Weierstrass functions

Let `Λ` be a lattice of periods with Weierstrass functions `℘`, `ζ` and invariants `g₂`, `g₃`. The
addition theorems of `℘`, `℘'` and `ζ` at `(z, w)` require `℘(z) ≠ ℘(w)`. This file treats the
excluded case `z = w`: for `z, 2 z ∉ Λ`,

  `℘(2 z) = (℘''(z) / ℘'(z))² / 4 - 2 ℘(z)`,
  `℘(2 z) = (℘⁴ + g₂ ℘² / 2 + 2 g₃ ℘ + g₂² / 16) / (4 ℘³ - g₂ ℘ - g₃)`, with `℘ = ℘(z)`,
  `ζ(2 z) = 2 ζ(z) + ℘''(z) / (2 ℘'(z))`,

where `℘'' = 6 ℘² - g₂ / 2`. Together the two cases give forms of the addition theorem that are
symmetric in three arguments `u, v, w ∉ Λ` with `u + v + w ∈ Λ` and have no exceptions: the points
`(℘, ℘')` at `u`, `v`, `w` are the three intersections, with multiplicity, of the cubic
`Y² = 4 X³ - g₂ X - g₃` with a line.

## Main results

* `PeriodPair.weierstrassP_two_mul`, `PeriodPair.weierstrassP_two_mul_eq_div`,
  `PeriodPair.derivWeierstrassP_two_mul`: the duplication formulas for `℘` and `℘'`.
* `PeriodPair.weierstrassZeta_two_mul`: the duplication formula for `ζ`.
* `PeriodPair.exists_line_of_add_add_mem_lattice`: the line through the points at `u`, `v`, `w`.
* `PeriodPair.det_weierstrassP_eq_zero`: the addition theorem as a vanishing determinant.
* `PeriodPair.weierstrassP_add_add_mul_eq_sq`: the addition theorem as a symmetric polynomial
  relation between `℘(u)`, `℘(v)`, `℘(w)`.
* `PeriodPair.weierstrassZeta_add_add_sq`: `(ζ(u) + ζ(v) + ζ(w))² = ℘(u) + ℘(v) + ℘(w)` for
  `u + v + w = 0`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.3.
* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, London Mathematical Society Student
  Texts 67, Cambridge University Press, 2006, Exercise 7.5.5, p. 192.
* *NIST Digital Library of Mathematical Functions*, §23.10.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/Weierstrass/Addition/AdditionAndDuplication.lean`: statements of the duplication formulas,
  of the determinant and of the relation for `ζ`.
-/

public section

noncomputable section

open Complex
open scoped PeriodPair

namespace PeriodPair

variable (L : PeriodPair) {z u v w : ℂ}

/-! ### Duplication formulas -/

/-- The doubling of a point of the Weierstrass curve, in terms of `℘` and `℘'`. -/
private theorem weierstrassP_and_derivWeierstrassP_two_mul (h : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = ((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) ^ 2 / 4 - 2 * ℘[L] z ∧
      ℘'[L] (2 * z) = -((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) * (℘[L] (2 * z) - ℘[L] z) -
        ℘'[L] z := by
  have hz : z ∉ L.lattice := fun hz ↦ h (by simpa using L.intCast_mul_mem_lattice 2 hz)
  have hD : ℘'[L] z ≠ 0 := (L.derivWeierstrassP_eq_zero_iff z).not.2 h
  have hy : ℘'[L] z / 2 ≠ L.weierstrassCurve.toAffine.negY (℘[L] z) (℘'[L] z / 2) := by
    simp only [WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₃]
    intro h'
    exact hD (by linear_combination h')
  have hadd := L.weierstrassPoint_add z z
  rw [← two_mul, L.weierstrassPoint_of_notMem h, L.weierstrassPoint_of_notMem hz,
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
    WeierstrassCurve.Affine.Point.some.injEq] at hadd
  obtain ⟨hx, hy'⟩ := hadd
  have hden : ℘'[L] z / 2 - (-(℘'[L] z / 2) - 0 * ℘[L] z - 0) = ℘'[L] z := by ring
  have hs : L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] z) (℘'[L] z / 2) (℘'[L] z / 2) =
      (6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z / 2 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₂,
      L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, hden]
    ring
  rw [hs] at hx hy'
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← hx] at hy'
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁,
    L.weierstrassCurve_a₂, L.weierstrassCurve_a₃] at hx hy'
  exact ⟨by linear_combination hx, by linear_combination 2 * hy'⟩

/-- **The duplication formula for `℘`**: `℘(2 z) = (℘''(z) / ℘'(z))² / 4 - 2 ℘(z)` for `2 z ∉ Λ`,
with `℘'' = 6 ℘² - g₂ / 2`. -/
theorem weierstrassP_two_mul (h : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = ((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) ^ 2 / 4 - 2 * ℘[L] z :=
  (L.weierstrassP_and_derivWeierstrassP_two_mul h).1

/-- **The duplication formula for `℘'`**: the point `(℘, -℘')` at `2 z` lies on the tangent, of
slope `℘''(z) / ℘'(z)`, at the point `(℘(z), ℘'(z))` of the cubic. For `2 z ∈ Λ`, when `℘'(z) = 0`,
both sides are `0` by convention. -/
theorem derivWeierstrassP_two_mul (z : ℂ) :
    ℘'[L] (2 * z) =
      -((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) * (℘[L] (2 * z) - ℘[L] z) - ℘'[L] z := by
  by_cases h : 2 * z ∈ L.lattice
  · have h₂ : ℘'[L] (2 * z) = 0 := L.derivWeierstrassP_coe ⟨_, h⟩
    simp [h₂, (L.derivWeierstrassP_eq_zero_iff z).2 h]
  · exact (L.weierstrassP_and_derivWeierstrassP_two_mul h).2

/-- **The duplication formula for `℘` in rational form**: for `z ∉ Λ` and `℘ = ℘(z)`,
`℘(2 z) = (℘⁴ + g₂ ℘² / 2 + 2 g₃ ℘ + g₂² / 16) / (4 ℘³ - g₂ ℘ - g₃)`. For `2 z ∈ Λ` the denominator
vanishes and both sides are `0` by convention. -/
theorem weierstrassP_two_mul_eq_div (hz : z ∉ L.lattice) :
    ℘[L] (2 * z) =
      (℘[L] z ^ 4 + L.g₂ * ℘[L] z ^ 2 / 2 + 2 * L.g₃ * ℘[L] z + L.g₂ ^ 2 / 16) /
        (4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃) := by
  have hsq := L.derivWeierstrassP_sq z hz
  rw [← hsq]
  by_cases h : 2 * z ∈ L.lattice
  · have h₂ : ℘[L] (2 * z) = 0 := L.weierstrassP_coe ⟨_, h⟩
    simp [h₂, (L.derivWeierstrassP_eq_zero_iff z).2 h]
  have hD : ℘'[L] z ≠ 0 := (L.derivWeierstrassP_eq_zero_iff z).not.2 h
  rw [L.weierstrassP_two_mul h]
  field_simp
  linear_combination -512 * ℘[L] z * hsq

/-- **The duplication formula for `ζ`**: `ζ(2 z) = 2 ζ(z) + ℘''(z) / (2 ℘'(z))`, with
`℘'' = 6 ℘² - g₂ / 2`. For `2 z ∈ Λ`, when `℘'(z) = 0`, the quotient is `0` by convention and
`ζ(2 z) = 2 ζ(z)` is the quasi-period of `2 z`. -/
theorem weierstrassZeta_two_mul (z : ℂ) :
    L.weierstrassZeta (2 * z) =
      2 * L.weierstrassZeta z + (6 * ℘[L] z ^ 2 - L.g₂ / 2) / (2 * ℘'[L] z) := by
  by_cases h : 2 * z ∈ L.lattice
  · have h₁ := L.weierstrassZeta_add_coe (-z) ⟨2 * z, h⟩
    have h₂ : L.weierstrassZeta (2 * z) = L.quasiPeriod ⟨2 * z, h⟩ := L.weierstrassZeta_coe ⟨_, h⟩
    rw [show -z + 2 * z = z by ring, L.weierstrassZeta_neg, ← h₂] at h₁
    rw [(L.derivWeierstrassP_eq_zero_iff z).2 h, mul_zero, div_zero]
    linear_combination -h₁
  have hz : z ∉ L.lattice := fun hz ↦ h (by simpa using L.intCast_mul_mem_lattice 2 hz)
  have hD : ℘'[L] z ≠ 0 := (L.derivWeierstrassP_eq_zero_iff z).not.2 h
  have hσ := L.weierstrassSigma_ne_zero hz
  -- Compare the derivatives of the two sides of `σ(2 z) = -℘'(z) σ(z)⁴`.
  have h₁ := (L.hasDerivAt_weierstrassSigma h).comp z ((hasDerivAt_id z).const_mul 2)
  have h₂ := (L.hasDerivAt_derivWeierstrassP hz).neg.mul ((L.hasDerivAt_weierstrassSigma hz).pow 4)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun x ↦ L.weierstrassSigma_two_mul x))
  simp only [L.weierstrassSigma_two_mul, Pi.neg_apply, Pi.pow_apply] at h₃
  field_simp
  refine mul_left_cancel₀ (pow_ne_zero 4 hσ) ?_
  linear_combination -2 * h₃

/-! ### Symmetric forms of the addition theorem -/

open Polynomial in
private theorem exists_line_polynomial (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hw : w ∉ L.lattice) (h : u + v + w ∈ L.lattice) :
    ∃ a b : ℂ, ℘'[L] u / 2 = a * ℘[L] u + b ∧ ℘'[L] v / 2 = a * ℘[L] v + b ∧
      ℘'[L] w / 2 = a * ℘[L] w + b ∧
      L.weierstrassCurve.toAffine.polynomial.eval (C a * X + C b) =
        -((X - C (℘[L] u)) * (X - C (℘[L] v)) * (X - C (℘[L] w))) := by
  apply (WeierstrassCurve.Affine.Point.some_add_some_add_some_eq_zero_iff
    (L.nonsingular_weierstrassP hu) (L.nonsingular_weierstrassP hv)
    (L.nonsingular_weierstrassP hw)).mp
  rw [← L.weierstrassPoint_of_notMem hu, ← L.weierstrassPoint_of_notMem hv,
    ← L.weierstrassPoint_of_notMem hw, ← L.weierstrassPoint_add, ← L.weierstrassPoint_add,
    L.weierstrassPoint_of_mem h]

/-- **The addition theorem through a line.** Let `u, v, w ∉ Λ` with `u + v + w ∈ Λ`. Then the points
`(℘, ℘')` at `u`, `v` and `w` lie on a line `Y = a X + b`, and `℘(u)`, `℘(v)`, `℘(w)` are, with
multiplicity, the zeros of the cubic polynomial `4 X³ - g₂ X - g₃ - (a X + b)²`. -/
theorem exists_line_of_add_add_mem_lattice (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hw : w ∉ L.lattice) (h : u + v + w ∈ L.lattice) :
    ∃ a b : ℂ, ℘'[L] u = a * ℘[L] u + b ∧ ℘'[L] v = a * ℘[L] v + b ∧ ℘'[L] w = a * ℘[L] w + b ∧
      ∀ X, 4 * X ^ 3 - L.g₂ * X - L.g₃ - (a * X + b) ^ 2 =
        4 * (X - ℘[L] u) * (X - ℘[L] v) * (X - ℘[L] w) := by
  obtain ⟨a, b, h₁, h₂, h₃, hp⟩ := L.exists_line_polynomial hu hv hw h
  refine ⟨2 * a, 2 * b, by linear_combination 2 * h₁, by linear_combination 2 * h₂,
    by linear_combination 2 * h₃, fun x ↦ ?_⟩
  have he := congrArg (Polynomial.eval x) hp
  simp [WeierstrassCurve.Affine.polynomial] at he
  linear_combination -4 * he

/-- **The addition theorem as a determinant**: for `u, v, w ∉ Λ` with `u + v + w ∈ Λ`, the points
`(℘, ℘')` at `u`, `v` and `w` are collinear. -/
theorem det_weierstrassP_eq_zero (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : u + v + w ∈ L.lattice) :
    !![1, ℘[L] u, ℘'[L] u; 1, ℘[L] v, ℘'[L] v; 1, ℘[L] w, ℘'[L] w].det = 0 := by
  obtain ⟨a, b, h₁, h₂, h₃, -⟩ := L.exists_line_of_add_add_mem_lattice hu hv hw h
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, h₁, h₂, h₃]
  ring

/-- **The addition theorem for `℘` as a symmetric polynomial relation**: for `u, v, w ∉ Λ` with
`u + v + w ∈ Λ`, the values `x = ℘(u)`, `y = ℘(v)`, `t = ℘(w)` satisfy
`(x + y + t) (4 x y t - g₃) = (x y + y t + t x + g₂ / 4)²`. -/
theorem weierstrassP_add_add_mul_eq_sq (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hw : w ∉ L.lattice) (h : u + v + w ∈ L.lattice) :
    (℘[L] u + ℘[L] v + ℘[L] w) * (4 * ℘[L] u * ℘[L] v * ℘[L] w - L.g₃) =
      (℘[L] u * ℘[L] v + ℘[L] v * ℘[L] w + ℘[L] w * ℘[L] u + L.g₂ / 4) ^ 2 := by
  obtain ⟨a, b, hu', -, -, hp⟩ := L.exists_line_polynomial hu hv hw h
  obtain ⟨hs, hpairs, hprod⟩ := WeierstrassCurve.Affine.coeffs_of_addPolynomial_eq
    ((WeierstrassCurve.Affine.addPolynomial_eq_eval hu').trans hp)
  simp only [hu', L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
    L.weierstrassCurve_a₄, L.weierstrassCurve_a₆] at hs hpairs hprod
  have h₀ : 4 * ℘[L] u * ℘[L] v * ℘[L] w - L.g₃ = 4 * b ^ 2 := by
    linear_combination -4 * hprod
  have h₁ : ℘[L] u * ℘[L] v + ℘[L] v * ℘[L] w + ℘[L] w * ℘[L] u + L.g₂ / 4 = -2 * a * b := by
    linear_combination -hpairs
  rw [h₀, h₁, ← hs]
  ring

/-- For `u, v, w ∉ Λ` with `u + v + w = 0`, `(ζ(u) + ζ(v) + ζ(w))² = ℘(u) + ℘(v) + ℘(w)`. -/
theorem weierstrassZeta_add_add_sq (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : u + v + w = 0) :
    (L.weierstrassZeta u + L.weierstrassZeta v + L.weierstrassZeta w) ^ 2 =
      ℘[L] u + ℘[L] v + ℘[L] w := by
  obtain rfl : w = -(u + v) := by linear_combination h
  rw [L.weierstrassZeta_neg, L.weierstrassP_neg]
  have huv : u + v ∉ L.lattice := by rwa [neg_mem_iff] at hw
  by_cases he : ℘[L] u = ℘[L] v
  · have hl := ((L.weierstrassP_eq_weierstrassP_iff hu hv).1 he).resolve_right huv
    obtain ⟨l, rfl⟩ : ∃ l : L.lattice, u = v + l := ⟨⟨u - v, hl⟩, by simp⟩
    have h2v : 2 * v ∉ L.lattice := fun h' ↦ huv (by
      simpa [two_mul, add_right_comm] using add_mem h' l.property)
    rw [show v + l + v = 2 * v + l by ring, L.weierstrassZeta_add_coe,
      L.weierstrassZeta_add_coe, L.weierstrassP_add_coe, L.weierstrassP_add_coe,
      L.weierstrassZeta_two_mul, L.weierstrassP_two_mul h2v]
    ring
  · rw [L.weierstrassZeta_add hu hv he, L.weierstrassP_add hu hv he,
      mul_comm (2 : ℂ), ← div_div]
    ring

end PeriodPair
