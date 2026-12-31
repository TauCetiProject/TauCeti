/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Addition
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

private theorem notMem_lattice_of_two_mul (h : 2 * z ∉ L.lattice) : z ∉ L.lattice :=
  fun hz ↦ h (by simpa [two_mul] using add_mem hz hz)

/-! ### Duplication formulas -/

/-- The doubling of a point of the Weierstrass curve, in terms of `℘` and `℘'`. -/
private theorem weierstrassP_and_derivWeierstrassP_two_mul (h : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = ((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) ^ 2 / 4 - 2 * ℘[L] z ∧
      ℘'[L] (2 * z) = -((6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z) * (℘[L] (2 * z) - ℘[L] z) -
        ℘'[L] z := by
  have hz := L.notMem_lattice_of_two_mul h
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
  have hz := L.notMem_lattice_of_two_mul h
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

/-- If the line `Y = a X + b` meets the cubic `Y² = 4 X³ - g₂ X - g₃` at `x` and at `y`, with a
double contact when `x = y`, then its third intersection is at `a² / 4 - x - y`. -/
private theorem cubic_sub_sq_eq {a b g₂ g₃ x y : ℂ} (hx : (a * x + b) ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hxy : 4 * (x ^ 2 + x * y + y ^ 2) - a ^ 2 * (x + y) - 2 * a * b - g₂ = 0) (X : ℂ) :
    4 * X ^ 3 - g₂ * X - g₃ - (a * X + b) ^ 2 =
      4 * (X - x) * (X - y) * (X - (a ^ 2 / 4 - x - y)) := by
  linear_combination (X - x) * hxy - hx

/-- For `u, v, u + v ∉ Λ`, the line through the points of the cubic at `u` and `v`, tangent if they
coincide; half its slope is `ζ(u + v) - ζ(u) - ζ(v)`. -/
private theorem exists_line_add (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv : u + v ∉ L.lattice) :
    ∃ a b : ℂ, L.weierstrassZeta (u + v) = L.weierstrassZeta u + L.weierstrassZeta v + a / 2 ∧
      ℘'[L] u = a * ℘[L] u + b ∧ ℘'[L] v = a * ℘[L] v + b ∧
      -℘'[L] (u + v) = a * ℘[L] (u + v) + b ∧
      ∀ X, 4 * X ^ 3 - L.g₂ * X - L.g₃ - (a * X + b) ^ 2 =
        4 * (X - ℘[L] u) * (X - ℘[L] v) * (X - ℘[L] (u + v)) := by
  have hsu := L.derivWeierstrassP_sq u hu
  have hsv := L.derivWeierstrassP_sq v hv
  by_cases h : ℘[L] u = ℘[L] v
  · -- Then `u - v ∈ Λ`, and the line is the tangent at `v`.
    have hl := ((L.weierstrassP_eq_weierstrassP_iff hu hv).1 h).resolve_right huv
    obtain ⟨l, rfl⟩ : ∃ l : L.lattice, u = v + l := ⟨⟨u - v, hl⟩, by simp⟩
    have h2v : 2 * v ∉ L.lattice := fun h' ↦ huv (by
      simpa [two_mul, add_right_comm] using add_mem h' l.property)
    have hD : ℘'[L] v ≠ 0 := (L.derivWeierstrassP_eq_zero_iff v).not.2 h2v
    have hsum : v + l + v = 2 * v + l := by ring
    set a := (6 * ℘[L] v ^ 2 - L.g₂ / 2) / ℘'[L] v with ha
    have haD : a * ℘'[L] v = 6 * ℘[L] v ^ 2 - L.g₂ / 2 := div_mul_cancel₀ _ hD
    have hP := L.weierstrassP_two_mul h2v
    have hD2 := L.derivWeierstrassP_two_mul v
    have hζ := L.weierstrassZeta_two_mul v
    rw [mul_comm (2 : ℂ) (℘'[L] v), ← div_div, ← ha] at hζ
    rw [← ha] at hP hD2
    clear_value a
    simp only [hsum, L.weierstrassZeta_add_coe, L.weierstrassP_add_coe,
      L.derivWeierstrassP_add_coe]
    refine ⟨a, ℘'[L] v - a * ℘[L] v, by linear_combination hζ, by ring, by ring,
      by linear_combination -hD2, fun X ↦ ?_⟩
    rw [hP, cubic_sub_sq_eq (x := ℘[L] v) (y := ℘[L] v) (by linear_combination hsv)
      (by linear_combination -2 * haD)]
    ring
  · have hne := sub_ne_zero.2 h
    set a := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) with ha
    have haD : a * (℘[L] u - ℘[L] v) = ℘'[L] u - ℘'[L] v := div_mul_cancel₀ _ hne
    have hP := L.weierstrassP_add hu hv h
    have hD2 := L.derivWeierstrassP_add hu hv h
    have hζ := L.weierstrassZeta_add hu hv h
    rw [mul_comm (2 : ℂ), ← div_div, ← ha] at hζ
    rw [← ha] at hP hD2
    clear_value a
    refine ⟨a, ℘'[L] u - a * ℘[L] u, hζ, by ring, by linear_combination haD,
      by linear_combination -hD2, fun X ↦ ?_⟩
    rw [hP]
    refine cubic_sub_sq_eq (by linear_combination hsu) (mul_left_cancel₀ hne ?_) X
    linear_combination hsv - hsu + (a * (℘[L] u - ℘[L] v) - ℘'[L] u - ℘'[L] v) * haD

/-- **The addition theorem through a line.** Let `u, v, w ∉ Λ` with `u + v + w ∈ Λ`. Then the points
`(℘, ℘')` at `u`, `v` and `w` lie on a line `Y = a X + b`, and `℘(u)`, `℘(v)`, `℘(w)` are, with
multiplicity, the zeros of the cubic polynomial `4 X³ - g₂ X - g₃ - (a X + b)²`. -/
theorem exists_line_of_add_add_mem_lattice (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hw : w ∉ L.lattice) (h : u + v + w ∈ L.lattice) :
    ∃ a b : ℂ, ℘'[L] u = a * ℘[L] u + b ∧ ℘'[L] v = a * ℘[L] v + b ∧ ℘'[L] w = a * ℘[L] w + b ∧
      ∀ X, 4 * X ^ 3 - L.g₂ * X - L.g₃ - (a * X + b) ^ 2 =
        4 * (X - ℘[L] u) * (X - ℘[L] v) * (X - ℘[L] w) := by
  obtain ⟨l, hl⟩ : ∃ l : L.lattice, w = -(u + v) + l := ⟨⟨_, h⟩, by ring⟩
  have huv : u + v ∉ L.lattice := fun h' ↦ hw (hl ▸ add_mem (neg_mem h') l.property)
  obtain ⟨a, b, -, h₁, h₂, h₃, h₄⟩ := L.exists_line_add hu hv huv
  rw [hl, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe, L.weierstrassP_neg,
    L.derivWeierstrassP_neg]
  exact ⟨a, b, h₁, h₂, h₃, h₄⟩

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
  obtain ⟨a, b, -, -, -, hX⟩ := L.exists_line_of_add_add_mem_lattice hu hv hw h
  -- The coefficients of the cubic: the two sides are `(a² / 4) b²` and `(-a b / 2)²`.
  have h₀ : 4 * ℘[L] u * ℘[L] v * ℘[L] w - L.g₃ = b ^ 2 := by linear_combination hX 0
  have h₁ : ℘[L] u * ℘[L] v + ℘[L] v * ℘[L] w + ℘[L] w * ℘[L] u + L.g₂ / 4 = -(a * b / 2) := by
    linear_combination (hX (-1) - hX 1) / 8
  have h₂ : ℘[L] u + ℘[L] v + ℘[L] w = a ^ 2 / 4 := by
    linear_combination (hX 1 + hX (-1) - 2 * hX 0) / 8
  rw [h₀, h₁, h₂]
  ring

/-- For `u, v, w ∉ Λ` with `u + v + w = 0`, `(ζ(u) + ζ(v) + ζ(w))² = ℘(u) + ℘(v) + ℘(w)`. -/
theorem weierstrassZeta_add_add_sq (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : u + v + w = 0) :
    (L.weierstrassZeta u + L.weierstrassZeta v + L.weierstrassZeta w) ^ 2 =
      ℘[L] u + ℘[L] v + ℘[L] w := by
  obtain rfl : w = -(u + v) := by linear_combination h
  obtain ⟨a, b, hζ, -, -, -, hX⟩ := L.exists_line_add hu hv (by rwa [neg_mem_iff] at hw)
  have h₂ : ℘[L] u + ℘[L] v + ℘[L] (u + v) = a ^ 2 / 4 := by
    linear_combination (hX 1 + hX (-1) - 2 * hX 0) / 8
  rw [L.weierstrassZeta_neg, L.weierstrassP_neg, hζ, h₂]
  ring

end PeriodPair
