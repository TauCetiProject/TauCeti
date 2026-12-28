/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Framed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order

/-!
# The Weierstrass curve of a period lattice

A period pair `L` with lattice `Λ` has the lattice invariants `g₂ = 60 ∑' λ⁻⁴` and
`g₃ = 140 ∑' λ⁻⁶` (`PeriodPair.g₂`, `PeriodPair.g₃`), and Mathlib proves the differential equation
`℘'² = 4 ℘³ - g₂ ℘ - g₃` (`PeriodPair.derivWeierstrassP_sq`). Dividing `℘'` by `2` turns this into
a Weierstrass equation with leading coefficient one, so this file attaches to `L` the Weierstrass
curve

  `y² = x³ - (g₂ / 4) x - g₃ / 4`

(`PeriodPair.weierstrassCurve`) and the map `z ↦ (℘(z), ℘'(z) / 2)` from `ℂ` to its points, sending
the lattice to the point at infinity (`PeriodPair.weierstrassPoint`). These are the first steps of
the complex uniformization `ℂ / Λ ≃ E(ℂ)`.

The discriminant of the curve is `g₂³ - 27 g₃²`. For the lattice `ℤ τ + ℤ` of a point `τ` of the
upper half-plane, the lattice sums are Eisenstein series, `g₂ = (4 π⁴ / 3) E₄(τ)` and
`g₃ = (8 π⁶ / 27) E₆(τ)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`), so
the identity `E₄³ - E₆² = 1728 Δ` (`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq`) gives
`g₂³ - 27 g₃² = (2 π)¹² Δ(τ)`, which does not vanish. Every lattice is a nonzero multiple of such a
lattice, and rescaling a lattice by `c` multiplies `g₂` by `c⁻⁴` and `g₃` by `c⁻⁶`; so the
discriminant never vanishes and the curve is elliptic. Its `j`-invariant is
`1728 g₂³ / (g₂³ - 27 g₃²)`, which for `ℤ τ + ℤ` is the modular invariant `j(τ) = E₄(τ)³ / Δ(τ)`.

The point map has holomorphic lifts to projective coordinates. Off the lattice this is the
holomorphy of `℘` and `℘'` in the affine chart. Near the point at infinity the projective curve
is covered by the chart `Y ≠ 0`, with coordinates `x / y = 2 ℘ / ℘'` and `1 / y = 2 / ℘'`. Near a
lattice point `l₀` write `℘'(z) = ℘'_{l₀}(z) - 2 / (z - l₀)³` and `℘(z) = ℘_{l₀}(z) + 1 / (z - l₀)²
- 1 / l₀²`, with `℘_{l₀} = PeriodPair.weierstrassPExcept L l₀` and
`℘'_{l₀} = PeriodPair.derivWeierstrassPExcept L l₀` holomorphic at `l₀`; this gives

  `1 / ℘'(z) = (z - l₀)³ / ((z - l₀)³ ℘'_{l₀}(z) - 2)`,

whose denominator is `-2` at `l₀`, and similarly for `℘ / ℘'`. So both chart coordinates are
holomorphic at `l₀`, they vanish there, and `℘ / ℘'` has derivative `-1 / 2` at `l₀`. In particular
the point map is injective near every lattice point.

The point map is surjective. By Liouville's theorem `℘` takes every value `x`: otherwise
`1 / (℘ - x)`, which near a lattice point `l₀` is `(z - l₀)²` divided by a function with value `1`
at `l₀`, would extend by `0` on `Λ` to a bounded entire `Λ`-periodic function, hence a constant,
while it vanishes on `Λ` and nowhere else. A point `(x, y)` of the curve with `℘(z) = x` has
`y = ± ℘'(z) / 2`, and `z` or `-z` maps to it.

## Main definitions

* `PeriodPair.weierstrassCurve`: the Weierstrass curve `y² = x³ - (g₂ / 4) x - g₃ / 4`.
* `PeriodPair.weierstrassPoint`: the point `(℘(z), ℘'(z) / 2)`, or `0` for `z ∈ Λ`.
* `PeriodPair.pointAddEquivOfLatticeEq`: for `Λ' = c Λ`, the isomorphism `E_{Λ'}(ℂ) ≃+ E_Λ(ℂ)`
  given by the change of variables with `u = c`.

## Main results

* `PeriodPair.isShortNF_weierstrassCurve`: the curve is in short normal form.
* `PeriodPair.weierstrassCurve_smul`: rescaling the lattice by `c` changes the curve by the
  variable change with `u = c`.
* `UpperHalfPlane.weierstrassCurve_Δ_periodPair`: the discriminant of the curve of `ℤ τ + ℤ` is
  `(2 π)¹² Δ(τ)`.
* `UpperHalfPlane.weierstrassCurve_c₄_periodPair`,
  `UpperHalfPlane.weierstrassCurve_c₆_periodPair`,
  `UpperHalfPlane.weierstrassCurve_c₄_two_pi_I_smul_periodPair`,
  `UpperHalfPlane.weierstrassCurve_c₆_two_pi_I_smul_periodPair`,
  `UpperHalfPlane.weierstrassCurve_Δ_two_pi_I_smul_periodPair`: the curve of `ℤ τ + ℤ` has
  `c₄ = 16 π⁴ E₄(τ)` and `c₆ = 64 π⁶ E₆(τ)`, and the curve of `2 π i (ℤ τ + ℤ)`, the model adapted
  to `2 π i du`, has `c₄ = E₄(τ)`, `c₆ = -E₆(τ)` and discriminant `Δ(τ)`, with no powers of `π`.
* `PeriodPair.weierstrassCurve_Δ`, `PeriodPair.weierstrassCurve_Δ_ne_zero`: the discriminant is
  `g₂³ - 27 g₃²`, and it is nonzero.
* `PeriodPair.weierstrassCurve_c₄`, `PeriodPair.weierstrassCurve_c₆`: the invariants
  `c₄ = 12 g₂` and `c₆ = 216 g₃`.
* `PeriodPair.eval_Ψ₃_weierstrassCurve`: the `3`-division polynomial of the curve is
  `3 X⁴ - (3 / 2) g₂ X² - 3 g₃ X - g₂² / 16`.
* `PeriodPair.weierstrassCurve_j`, `UpperHalfPlane.weierstrassCurve_j_periodPair`: the
  `j`-invariant, and its identification with the modular invariant `TauCeti.ModularForm.j`.
* `PeriodPair.weierstrassCurve_j_eq_1728_iff`, `PeriodPair.weierstrassCurve_j_eq_zero_iff`: the
  `j`-invariant is `1728` exactly when `g₃ = 0`, and `0` exactly when `g₂ = 0`.
* `PeriodPair.weierstrassPoint_add_coe`, `PeriodPair.weierstrassPoint_neg`,
  `PeriodPair.weierstrassPoint_eq_zero_iff`: the point map is `Λ`-periodic, odd, and vanishes
  exactly on `Λ`.
* `PeriodPair.inv_derivWeierstrassP_eq`, `PeriodPair.weierstrassP_div_derivWeierstrassP_eq`:
  `1 / ℘'` and `℘ / ℘'` near a lattice point `l₀`, in terms of `℘_{l₀}` and `℘'_{l₀}`.
* `PeriodPair.analyticAt_weierstrassP_div_derivWeierstrassP`,
  `PeriodPair.analyticAt_inv_derivWeierstrassP`: the coordinates `℘ / ℘'` and `1 / ℘'` of the
  chart at infinity are holomorphic on its domain `{℘' ≠ 0} ∪ Λ`.
* `PeriodPair.hasDerivAt_weierstrassP_div_derivWeierstrassP`: `℘ / ℘'` has derivative `-1 / 2` at
  every lattice point.
* `PeriodPair.exists_analyticAt_toAffine_eq_weierstrassPoint`: near every point, the point map has
  a holomorphic lift to nonsingular projective coordinates.
* `PeriodPair.exists_mem_nhds_injOn_weierstrassPoint`: the point map is injective near every
  lattice point.
* `PeriodPair.exists_weierstrassP_eq`: `℘` takes every complex value off the lattice.
* `PeriodPair.weierstrassPoint_surjective`: every point of the curve is in the image of the
  point map.
* `PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq`,
  `PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul`: for `Λ' = c Λ`, the curve of `Λ'` is the
  change of variables of that of `Λ` with `u = c`, so homothetic lattices have the same
  `j`-invariant.
* `PeriodPair.pointAddEquivOfLatticeEq_weierstrassPoint`,
  `PeriodPair.pointAddEquivOfLatticeEq_symm_weierstrassPoint`: rescaling naturality of the point
  map, sending the point of `c z` on `E_{cΛ}` to the point of `z` on `E_Λ`. Since the curve only
  depends on the lattice, the same holds for any basis of `cΛ`.
* `PeriodPair.smul_mk_weierstrassPoint`: the same rescaling as an isomorphism of pointed curves
  (`TauCeti.PointedWeierstrassCurve`), carrying `E_Λ` with the point of `z` to `E_{cΛ}` with the
  point of `c z`.
* `PeriodPair.smul_mk_weierstrassPoint_weierstrassPoint`: the same for curves with an ordered pair
  of points (`TauCeti.FramedWeierstrassCurve`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3 and §VI.5.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.2.3 and §VII.3.3.
-/

public noncomputable section

open Complex ModularForm UpperHalfPlane WeierstrassCurve

open scoped Real

/-! ### The Weierstrass curve of a period lattice -/

namespace PeriodPair

variable (L : PeriodPair)

/-- The Weierstrass curve `y² = x³ - (g₂ / 4) x - g₃ / 4` of a period lattice. The point
`(℘(z), ℘'(z) / 2)` lies on it for `z ∉ Λ` (`PeriodPair.equation_weierstrassP`). -/
def weierstrassCurve : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -(L.g₂ / 4)
  a₆ := -(L.g₃ / 4)

lemma weierstrassCurve_a₁ : L.weierstrassCurve.a₁ = 0 := by unfold weierstrassCurve; rfl
lemma weierstrassCurve_a₂ : L.weierstrassCurve.a₂ = 0 := by unfold weierstrassCurve; rfl
lemma weierstrassCurve_a₃ : L.weierstrassCurve.a₃ = 0 := by unfold weierstrassCurve; rfl

/-- The Weierstrass curve of a lattice is in short normal form. -/
instance isShortNF_weierstrassCurve : L.weierstrassCurve.IsShortNF :=
  ⟨L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃⟩

@[simp] lemma weierstrassCurve_a₄ : L.weierstrassCurve.a₄ = -(L.g₂ / 4) := by
  unfold weierstrassCurve; rfl

@[simp] lemma weierstrassCurve_a₆ : L.weierstrassCurve.a₆ = -(L.g₃ / 4) := by
  unfold weierstrassCurve; rfl

/-- The discriminant of the Weierstrass curve of a lattice is `g₂³ - 27 g₃²`. -/
lemma weierstrassCurve_Δ : L.weierstrassCurve.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
    weierstrassCurve_a₄, weierstrassCurve_a₆]
  ring

/-- The invariant `c₄` of the Weierstrass curve of a lattice is `12 g₂`. -/
lemma weierstrassCurve_c₄ : L.weierstrassCurve.c₄ = 12 * L.g₂ := by
  rw [c₄_of_isShortNF, weierstrassCurve_a₄]
  ring

/-- The invariant `c₆` of the Weierstrass curve of a lattice is `216 g₃`. -/
lemma weierstrassCurve_c₆ : L.weierstrassCurve.c₆ = 216 * L.g₃ := by
  rw [c₆_of_isShortNF, weierstrassCurve_a₆]
  ring

/-- The `3`-division polynomial of the Weierstrass curve `Y² = X³ - (g₂ / 4) X - g₃ / 4` of a
lattice is `3 X⁴ - (3 / 2) g₂ X² - 3 g₃ X - g₂² / 16`. -/
lemma eval_Ψ₃_weierstrassCurve (x : ℂ) :
    L.weierstrassCurve.Ψ₃.eval x =
      3 * x ^ 4 - 3 / 2 * L.g₂ * x ^ 2 - 3 * L.g₃ * x - L.g₂ ^ 2 / 16 := by
  simp [WeierstrassCurve.eval_Ψ₃]
  ring

/-- Rescaling the lattice by `c` changes its Weierstrass curve by the variable change
`(x, y) ↦ (c⁻² x, c⁻³ y)`, that is, with `u = c` and `r = s = t = 0`. -/
lemma weierstrassCurve_smul (c : ℂˣ) :
    (c • L).weierstrassCurve = (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • L.weierstrassCurve := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, g₂_smul, g₃_smul] <;> ring

/-- The Weierstrass curve depends only on the lattice, not on the chosen basis. -/
lemma weierstrassCurve_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.weierstrassCurve = L'.weierstrassCurve := by
  ext <;> simp [g₂, g₃, G_eq_of_lattice_eq h]

end PeriodPair

namespace UpperHalfPlane

/-- The discriminant of the Weierstrass curve of `ℤ τ + ℤ` is `(2 π)¹² Δ(τ)`. -/
lemma weierstrassCurve_Δ_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.Δ = (2 * π) ^ 12 * discriminant τ := by
  rw [PeriodPair.weierstrassCurve_Δ, g₂_periodPair, g₃_periodPair,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- The Weierstrass curve of `ℤ τ + ℤ`, the model of `E_τ` adapted to the differential `du`, has
`c₄ = 12 g₂ = 16 π⁴ E₄(τ)`. -/
lemma weierstrassCurve_c₄_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.c₄ = 16 * π ^ 4 * E₄ τ := by
  rw [PeriodPair.weierstrassCurve_c₄, g₂_periodPair]
  ring

/-- The curve of `2 π i (ℤ τ + ℤ)`, the model of `E_τ` adapted to the differential `2 π i du`, is
the curve of `ℤ τ + ℤ` changed by `u = 2 π i` (`PeriodPair.weierstrassCurve_smul`), so it has
`c₄ = 16 π⁴ E₄(τ) / (2 π i)⁴ = E₄(τ)`. -/
lemma weierstrassCurve_c₄_two_pi_I_smul_periodPair (τ : ℍ) :
    (Units.mk0 (2 * π * I) two_pi_I_ne_zero • τ.periodPair).weierstrassCurve.c₄ = E₄ τ := by
  have h4 : (2 * π * I : ℂ) ^ 4 = 16 * π ^ 4 := by
    rw [mul_pow, I_pow_four]
    ring
  rw [PeriodPair.weierstrassCurve_smul, variableChange_c₄, weierstrassCurve_c₄_periodPair]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, h4]
  field_simp

/-- The Weierstrass curve of `ℤ τ + ℤ`, the model of `E_τ` adapted to the differential `du`, has
`c₆ = 216 g₃ = 64 π⁶ E₆(τ)`. -/
lemma weierstrassCurve_c₆_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.c₆ = 64 * π ^ 6 * E₆ τ := by
  rw [PeriodPair.weierstrassCurve_c₆, g₃_periodPair]
  ring

/-- The curve of `2 π i (ℤ τ + ℤ)`, the model of `E_τ` adapted to the differential `2 π i du`, is
the curve of `ℤ τ + ℤ` changed by `u = 2 π i` (`PeriodPair.weierstrassCurve_smul`), so it has
`c₆ = 64 π⁶ E₆(τ) / (2 π i)⁶ = -E₆(τ)`. -/
lemma weierstrassCurve_c₆_two_pi_I_smul_periodPair (τ : ℍ) :
    (Units.mk0 (2 * π * I) two_pi_I_ne_zero • τ.periodPair).weierstrassCurve.c₆ = -E₆ τ := by
  have h6 : (2 * π * I : ℂ) ^ 6 = -(64 * π ^ 6) := by
    rw [mul_pow, I_pow_eq_pow_mod 6, I_sq]
    ring
  rw [PeriodPair.weierstrassCurve_smul, variableChange_c₆, weierstrassCurve_c₆_periodPair]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, h6]
  field_simp

/-- The curve of `2 π i (ℤ τ + ℤ)`, the model of `E_τ` adapted to the differential `2 π i du`, is
the curve of `ℤ τ + ℤ` changed by `u = 2 π i` (`PeriodPair.weierstrassCurve_smul`), so it has
discriminant `(2 π)¹² Δ(τ) / (2 π i)¹² = Δ(τ)`. -/
lemma weierstrassCurve_Δ_two_pi_I_smul_periodPair (τ : ℍ) :
    (Units.mk0 (2 * π * I) two_pi_I_ne_zero • τ.periodPair).weierstrassCurve.Δ =
      discriminant τ := by
  have h12 : (2 * π * I : ℂ) ^ 12 = (2 * π) ^ 12 := by
    rw [mul_pow, show I ^ 12 = 1 by simp, mul_one]
  rw [PeriodPair.weierstrassCurve_smul, variableChange_Δ, weierstrassCurve_Δ_periodPair]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, h12]
  field_simp

end UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair)

/-- **The discriminant `g₂³ - 27 g₃²` of a lattice does not vanish.** -/
lemma weierstrassCurve_Δ_ne_zero : L.weierstrassCurve.Δ ≠ 0 := by
  obtain ⟨c, τ, h⟩ := L.exists_lattice_eq_smul_periodPair
  rw [weierstrassCurve_eq_of_lattice_eq h, weierstrassCurve_smul, variableChange_Δ,
    weierstrassCurve_Δ_periodPair]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (mul_ne_zero (by simp [Real.pi_ne_zero])
    (discriminant_ne_zero τ))

instance : L.weierstrassCurve.IsElliptic :=
  ⟨L.weierstrassCurve_Δ_ne_zero.isUnit⟩

/-- The `j`-invariant of the Weierstrass curve of a lattice is `1728 g₂³ / (g₂³ - 27 g₃²)`. -/
lemma weierstrassCurve_j :
    L.weierstrassCurve.j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  rw [j_eq, weierstrassCurve_Δ]
  simp only [c₄, b₂, b₄, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
    weierstrassCurve_a₄]
  ring

variable {L} in
/-- The `j`-invariant of `E_Λ` is `1728` exactly when `g₃(Λ) = 0`. -/
lemma weierstrassCurve_j_eq_1728_iff : L.weierstrassCurve.j = 1728 ↔ L.g₃ = 0 := by
  rw [WeierstrassCurve.j_eq_1728_iff]
  norm_num [c₆, b₂, b₄, b₆]

variable {L} in
/-- The `j`-invariant of `E_Λ` is `0` exactly when `g₂(Λ) = 0`. -/
lemma weierstrassCurve_j_eq_zero_iff : L.weierstrassCurve.j = 0 ↔ L.g₂ = 0 := by
  rw [WeierstrassCurve.j_eq_zero_iff]
  norm_num [c₄, b₂, b₄]

end PeriodPair

namespace UpperHalfPlane

/-- The `j`-invariant of the Weierstrass curve of `ℤ τ + ℤ` is the modular invariant
`j(τ) = E₄(τ)³ / Δ(τ)`. -/
lemma weierstrassCurve_j_periodPair (τ : ℍ) :
    τ.periodPair.weierstrassCurve.j = TauCeti.ModularForm.j τ := by
  rw [j_eq, weierstrassCurve_Δ_periodPair, TauCeti.ModularForm.j_apply]
  simp only [c₄, b₂, b₄, PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄, g₂_periodPair]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

end UpperHalfPlane

/-! ### The point `(℘(z), ℘'(z) / 2)` -/

namespace PeriodPair

variable (L : PeriodPair) {z : ℂ}

/-- For `z ∉ Λ` the point `(℘(z), ℘'(z) / 2)` lies on the Weierstrass curve of `L`: this is the
differential equation `℘'² = 4 ℘³ - g₂ ℘ - g₃` divided by `4`. -/
lemma equation_weierstrassP (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Equation (℘[L] z) (℘'[L] z / 2) := by
  rw [Affine.equation_iff]
  simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, weierstrassCurve_a₄,
    weierstrassCurve_a₆]
  linear_combination L.derivWeierstrassP_sq z hz / 4

lemma nonsingular_weierstrassP (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2) :=
  Affine.equation_iff_nonsingular.mp (L.equation_weierstrassP hz)

open Classical in
/-- The point `(℘(z), ℘'(z) / 2)` of the Weierstrass curve of `L` for `z ∉ Λ`, and the point at
infinity `0` for `z ∈ Λ`. -/
def weierstrassPoint (z : ℂ) : L.weierstrassCurve.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (L.nonsingular_weierstrassP hz)

lemma weierstrassPoint_of_mem (hz : z ∈ L.lattice) : L.weierstrassPoint z = 0 := by
  simp [weierstrassPoint, hz]

lemma weierstrassPoint_of_notMem (hz : z ∉ L.lattice) :
    L.weierstrassPoint z = .some _ _ (L.nonsingular_weierstrassP hz) := by
  simp [weierstrassPoint, hz]

@[simp]
lemma weierstrassPoint_coe (l : L.lattice) : L.weierstrassPoint l = 0 :=
  L.weierstrassPoint_of_mem l.property

@[simp]
lemma weierstrassPoint_zero : L.weierstrassPoint 0 = 0 :=
  L.weierstrassPoint_of_mem (zero_mem _)

/-- The point map vanishes exactly on the lattice. -/
@[simp]
lemma weierstrassPoint_eq_zero_iff : L.weierstrassPoint z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ by_contra fun hz ↦ ?_, L.weierstrassPoint_of_mem⟩
  rw [L.weierstrassPoint_of_notMem hz] at h
  exact Affine.Point.some_ne_zero _ h

/-- The `x`-coordinate of the point of `z` is `℘(z)`, also at lattice points, where both are `0`. -/
@[simp]
lemma xCoord_weierstrassPoint (z : ℂ) : (L.weierstrassPoint z).xCoord = ℘[L] z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, Affine.Point.xCoord_zero, L.weierstrassP_coe ⟨z, hz⟩]
  · rw [L.weierstrassPoint_of_notMem hz, Affine.Point.xCoord_some]

/-- The `y`-coordinate of the point of `z` is `℘'(z) / 2`, also at lattice points, where both are
`0`. -/
@[simp]
lemma yCoord_weierstrassPoint (z : ℂ) : (L.weierstrassPoint z).yCoord = ℘'[L] z / 2 := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, Affine.Point.yCoord_zero, L.derivWeierstrassP_coe ⟨z, hz⟩,
      zero_div]
  · rw [L.weierstrassPoint_of_notMem hz, Affine.Point.yCoord_some]

lemma weierstrassPoint_add_coe (z : ℂ) (l : L.lattice) :
    L.weierstrassPoint (z + l) = L.weierstrassPoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, L.weierstrassPoint_of_mem (add_mem hz l.property)]
  · have hzl : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h l.property)
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hzl]
    simp [weierstrassP_add_coe, derivWeierstrassP_add_coe]

lemma periodic_weierstrassPoint (l : L.lattice) : L.weierstrassPoint.Periodic l :=
  (L.weierstrassPoint_add_coe · l)

/-- The point map is odd: `-z` goes to `(℘(z), -℘'(z) / 2)`. -/
@[simp]
lemma weierstrassPoint_neg (z : ℂ) : L.weierstrassPoint (-z) = -L.weierstrassPoint z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, L.weierstrassPoint_of_mem (neg_mem hz), Affine.Point.neg_zero]
  · rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem (by simpa using hz),
      Affine.Point.neg_some]
    simp [weierstrassP_neg, derivWeierstrassP_neg, Affine.negY, neg_div]

end PeriodPair

/-! ### The point map in the chart at infinity -/

namespace PeriodPair

open Filter Topology

variable (L : PeriodPair) {l₀ : ℂ}

/-- The denominator `(z - l₀)³ ℘'_{l₀}(z) - 2` of `PeriodPair.inv_derivWeierstrassP_eq` is
holomorphic at `l₀`, where it takes the value `-2`. -/
private lemma analyticAt_denominator (l₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ (z - l₀) ^ 3 * ℘'[L - l₀] z - 2) l₀ ∧
      (l₀ - l₀) ^ 3 * ℘'[L - l₀] l₀ - 2 ≠ 0 :=
  ⟨by fun_prop, by simp⟩

/-- Near a lattice point `l₀`, `1 / ℘'` is a holomorphic function divided by a holomorphic function
that is `-2` at `l₀`. The identity holds everywhere, including the junk value `℘'(l₀)⁻¹ = 0`. -/
lemma inv_derivWeierstrassP_eq (hl₀ : l₀ ∈ L.lattice) (z : ℂ) :
    (℘'[L] z)⁻¹ = (z - l₀) ^ 3 / ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2) := by
  rcases eq_or_ne z l₀ with rfl | hz
  · simp [L.derivWeierstrassP_coe ⟨z, hl₀⟩]
  have h3 : (z - l₀) ^ 3 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [L.derivWeierstrassPExcept_def ⟨l₀, hl₀⟩, mul_add, mul_div_cancel₀ _ h3,
    add_sub_cancel_right, div_mul_cancel_left₀ h3]

/-- Near a lattice point `l₀`, `℘ / ℘'` is `z - l₀` times a quotient of holomorphic functions whose
value at `l₀` is `1 / (-2)`. -/
lemma weierstrassP_div_derivWeierstrassP_eq (hl₀ : l₀ ∈ L.lattice) (z : ℂ) :
    ℘[L] z / ℘'[L] z = (z - l₀) * (((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) /
      ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2)) := by
  rcases eq_or_ne z l₀ with rfl | hz
  · simp [L.weierstrassP_coe ⟨z, hl₀⟩]
  rw [div_eq_mul_inv, L.inv_derivWeierstrassP_eq hl₀, L.weierstrassPExcept_def ⟨l₀, hl₀⟩]
  field_simp
  ring

/-- The cofactor of `z - l₀` in `PeriodPair.weierstrassP_div_derivWeierstrassP_eq`. -/
private lemma analyticAt_cofactor (l₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ ((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) /
      ((z - l₀) ^ 3 * ℘'[L - l₀] z - 2)) l₀ :=
  (by fun_prop : AnalyticAt ℂ (fun z ↦ (z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2) + 1) l₀).div
    (L.analyticAt_denominator l₀).1 (L.analyticAt_denominator l₀).2

/-- The coordinate `1 / ℘'` of the chart at infinity is holomorphic on the domain of that chart:
where `℘' ≠ 0`, and at the lattice points, where it vanishes. -/
lemma analyticAt_inv_derivWeierstrassP {z₀ : ℂ} (h : ℘'[L] z₀ ≠ 0 ∨ z₀ ∈ L.lattice) :
    AnalyticAt ℂ (fun z ↦ (℘'[L] z)⁻¹) z₀ := by
  rcases h with h | hz₀
  · exact (L.analyticOnNhd_derivWeierstrassP z₀ fun hz ↦ h (L.derivWeierstrassP_coe ⟨z₀, hz⟩)).inv h
  · simp_rw [L.inv_derivWeierstrassP_eq hz₀]
    exact (by fun_prop : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 3) z₀).div
      (L.analyticAt_denominator z₀).1 (L.analyticAt_denominator z₀).2

/-- The coordinate `℘ / ℘'` of the chart at infinity is holomorphic on the domain of that chart:
where `℘' ≠ 0`, and at the lattice points, where it vanishes. -/
lemma analyticAt_weierstrassP_div_derivWeierstrassP {z₀ : ℂ}
    (h : ℘'[L] z₀ ≠ 0 ∨ z₀ ∈ L.lattice) :
    AnalyticAt ℂ (fun z ↦ ℘[L] z / ℘'[L] z) z₀ := by
  rcases h with h | hz₀
  · have hz₀ : z₀ ∉ L.lattice := fun hz ↦ h (L.derivWeierstrassP_coe ⟨z₀, hz⟩)
    exact (L.analyticOnNhd_weierstrassP z₀ hz₀).div (L.analyticOnNhd_derivWeierstrassP z₀ hz₀) h
  · simp_rw [L.weierstrassP_div_derivWeierstrassP_eq hz₀]
    exact (by fun_prop : AnalyticAt ℂ (fun z ↦ z - z₀) z₀).mul (L.analyticAt_cofactor z₀)

/-- At a lattice point, `℘ / ℘'` has derivative `-1 / 2`: the coordinate `-x / y = -2 ℘ / ℘'` is a
local parameter of the curve at the point at infinity. -/
lemma hasDerivAt_weierstrassP_div_derivWeierstrassP (hl₀ : l₀ ∈ L.lattice) :
    HasDerivAt (fun z ↦ ℘[L] z / ℘'[L] z) (-1 / 2) l₀ := by
  simp_rw [L.weierstrassP_div_derivWeierstrassP_eq hl₀]
  convert ((hasDerivAt_id' l₀).sub_const l₀).mul
    (L.analyticAt_cofactor l₀).differentiableAt.hasDerivAt using 1
  norm_num

/-- Off the lattice, the projective coordinates `[℘ : ℘' / 2 : 1]` of the point map in the affine
chart are nonsingular and represent the point map. -/
private lemma nonsingular_toAffine_affineChart {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toProjective.Nonsingular ![℘[L] z, ℘'[L] z / 2, 1] ∧
      Projective.Point.toAffine L.weierstrassCurve.toProjective ![℘[L] z, ℘'[L] z / 2, 1] =
        L.weierstrassPoint z := by
  have hn : L.weierstrassCurve.toProjective.Nonsingular ![℘[L] z, ℘'[L] z / 2, 1] :=
    (Projective.nonsingular_some _ _).mpr (L.nonsingular_weierstrassP hz)
  rw [Projective.Point.toAffine_some hn, L.weierstrassPoint_of_notMem hz]
  exact ⟨hn, rfl⟩

/-- The projective coordinates `[2 ℘ / ℘' : 1 : 2 / ℘']` of the point map in the chart at
infinity are nonsingular and represent the point map on the domain of that chart. -/
private lemma nonsingular_toAffine_chartAtInfinity {z : ℂ} (h : ℘'[L] z ≠ 0 ∨ z ∈ L.lattice) :
    L.weierstrassCurve.toProjective.Nonsingular
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] ∧
      Projective.Point.toAffine L.weierstrassCurve.toProjective
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] = L.weierstrassPoint z := by
  rcases h with h | hz
  · have hz : z ∉ L.lattice := fun hz ↦ h (L.derivWeierstrassP_coe ⟨z, hz⟩)
    have hu : IsUnit (2 * (℘'[L] z)⁻¹) := by simp [h]
    have he : ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] =
        (2 * (℘'[L] z)⁻¹) • ![℘[L] z, ℘'[L] z / 2, 1] := by
      ext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] <;> field_simp
    rw [he, Projective.nonsingular_smul _ hu, Projective.Point.toAffine_smul _ hu]
    exact L.nonsingular_toAffine_affineChart hz
  · have he : ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] = ![0, 1, 0] := by
      simp [L.weierstrassP_coe ⟨z, hz⟩, L.derivWeierstrassP_coe ⟨z, hz⟩]
    rw [he, Projective.Point.toAffine_zero, L.weierstrassPoint_of_mem hz]
    exact ⟨Projective.nonsingular_zero, rfl⟩

/-- Near a lattice point `l₀`, the projective coordinates `[2 ℘ / ℘' : 1 : 2 / ℘']` of the point
map in the chart at infinity are nonsingular and represent the point map. -/
lemma eventually_nonsingular_toAffine_chartAtInfinity (hl₀ : l₀ ∈ L.lattice) :
    ∀ᶠ z in 𝓝 l₀, L.weierstrassCurve.toProjective.Nonsingular
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] ∧
      Projective.Point.toAffine L.weierstrassCurve.toProjective
        ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹] = L.weierstrassPoint z := by
  filter_upwards [eventually_nhdsWithin_iff.mp (L.eventually_derivWeierstrassP_ne_zero l₀)]
    with z hz
  refine L.nonsingular_toAffine_chartAtInfinity ?_
  rcases eq_or_ne z l₀ with rfl | hne
  · exact .inr hl₀
  · exact .inl (hz hne)

/-- A triple of functions holomorphic at `z₀` is holomorphic at `z₀` as a map to `Fin 3 → ℂ`. -/
private lemma analyticAt_vecCons₃ {f g h : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    AnalyticAt ℂ (fun z ↦ ![f z, g z, h z]) z₀ := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> assumption

/-- **The point map is holomorphic.** Near every `z₀ ∈ ℂ`, the point `(℘(z), ℘'(z) / 2)` (the
point at infinity for `z ∈ Λ`) has a holomorphic lift to nonsingular projective coordinates: the
lift `[℘ : ℘' / 2 : 1]` off the lattice and `[2 ℘ / ℘' : 1 : 2 / ℘']` near the lattice. -/
theorem exists_analyticAt_toAffine_eq_weierstrassPoint (z₀ : ℂ) :
    ∃ P : ℂ → Fin 3 → ℂ, AnalyticAt ℂ P z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      L.weierstrassCurve.toProjective.Nonsingular (P z) ∧
        Projective.Point.toAffine L.weierstrassCurve.toProjective (P z) = L.weierstrassPoint z := by
  by_cases hz₀ : z₀ ∈ L.lattice
  · refine ⟨fun z ↦ ![2 * (℘[L] z / ℘'[L] z), 1, 2 * (℘'[L] z)⁻¹], ?_, ?_⟩
    · exact analyticAt_vecCons₃
        (analyticAt_const.mul (L.analyticAt_weierstrassP_div_derivWeierstrassP (.inr hz₀)))
        analyticAt_const (analyticAt_const.mul (L.analyticAt_inv_derivWeierstrassP (.inr hz₀)))
    · exact L.eventually_nonsingular_toAffine_chartAtInfinity hz₀
  · refine ⟨fun z ↦ ![℘[L] z, ℘'[L] z / 2, 1], ?_, ?_⟩
    · exact analyticAt_vecCons₃ (L.analyticOnNhd_weierstrassP z₀ hz₀)
        ((L.analyticOnNhd_derivWeierstrassP z₀ hz₀).div_const) analyticAt_const
    · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with z hz
      exact L.nonsingular_toAffine_affineChart hz

/-- The coordinate `℘ / ℘'` of the chart at infinity is a function of the point
`(℘(z), ℘'(z) / 2)`. -/
lemma weierstrassP_div_derivWeierstrassP_eq_of_weierstrassPoint_eq {z w : ℂ}
    (h : L.weierstrassPoint z = L.weierstrassPoint w) :
    ℘[L] z / ℘'[L] z = ℘[L] w / ℘'[L] w := by
  by_cases hz : z ∈ L.lattice
  · have hw : w ∈ L.lattice := by
      rwa [← L.weierstrassPoint_eq_zero_iff, ← h, L.weierstrassPoint_eq_zero_iff]
    simp [L.weierstrassP_coe ⟨z, hz⟩, L.weierstrassP_coe ⟨w, hw⟩]
  · have hw : w ∉ L.lattice := by
      rwa [← L.weierstrassPoint_eq_zero_iff, ← h, L.weierstrassPoint_eq_zero_iff]
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hw,
      Affine.Point.some.injEq] at h
    rw [h.1, (div_left_inj₀ two_ne_zero).mp h.2]

/-- The point map is injective near every lattice point, since the local parameter `℘ / ℘'` at
the point at infinity has nonzero derivative there. -/
theorem exists_mem_nhds_injOn_weierstrassPoint (hl₀ : l₀ ∈ L.lattice) :
    ∃ U ∈ 𝓝 l₀, Set.InjOn L.weierstrassPoint U := by
  have h := (L.analyticAt_weierstrassP_div_derivWeierstrassP (.inr hl₀)).hasStrictDerivAt
  rw [(L.hasDerivAt_weierstrassP_div_derivWeierstrassP hl₀).deriv] at h
  obtain ⟨U, hU, hinv⟩ := (h.eventually_left_inverse (by norm_num)).exists_mem
  refine ⟨U, hU, fun z hz w hw hzw ↦ ?_⟩
  rw [← hinv z hz, ← hinv w hw,
    L.weierstrassP_div_derivWeierstrassP_eq_of_weierstrassPoint_eq hzw]

end PeriodPair

/-! ### Surjectivity of the point map -/

namespace PeriodPair

variable (L : PeriodPair)

/-- Near a lattice point `l₀`, `1 / (℘ - x)` is `(z - l₀)²` divided by a function that is
holomorphic at `l₀` with value `1` there. -/
private lemma inv_weierstrassP_sub_eq (x : ℂ) {l₀ z : ℂ} (hl₀ : l₀ ∈ L.lattice) (hz : z ≠ l₀) :
    (℘[L] z - x)⁻¹ = (z - l₀) ^ 2 / ((z - l₀) ^ 2 * (℘[L - l₀] z - 1 / l₀ ^ 2 - x) + 1) := by
  have h2 : (z - l₀) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [L.weierstrassPExcept_def ⟨l₀, hl₀⟩,
    show (z - l₀) ^ 2 * (℘[L] z + (1 / l₀ ^ 2 - 1 / (z - l₀) ^ 2) - 1 / l₀ ^ 2 - x) + 1 =
      (z - l₀) ^ 2 * (℘[L] z - x) by field_simp; ring,
    div_mul_cancel_left₀ h2]

/-- **`℘` takes every complex value.** For every `x : ℂ` there is `z ∉ Λ` with `℘(z) = x`. -/
theorem exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  classical
  by_contra! h
  let f : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hdiff : Differentiable ℂ f := by
    intro z₀
    by_cases hz₀ : z₀ ∈ L.lattice
    · -- Near `z₀`, `f` is `(z - z₀)²` divided by a function with value `1` at `z₀`.
      have hg : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 2 * (℘[L - z₀] z - 1 / z₀ ^ 2 - x) + 1) z₀ := by
        have := L.analyticAt_weierstrassPExcept z₀
        fun_prop
      refine (((by fun_prop : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ 2) z₀).div hg
        (by simp)).differentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z₀] with z hz
      rcases eq_or_ne z z₀ with rfl | hzz
      · simp [f, hz₀]
      · have hzl : z ∉ L.lattice := fun h ↦ hz ⟨h, hzz⟩
        simp only [f, hzl, ↓reduceIte]
        exact L.inv_weierstrassP_sub_eq x hz₀ hzz
    · refine (((L.analyticOnNhd_weierstrassP z₀ hz₀).sub analyticAt_const).inv
        (sub_ne_zero.mpr (h z₀ hz₀))).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with z hz
      simp [f, show z ∉ L.lattice from hz]
  have hper : ∀ z w, w ∈ L.lattice → f (z + w) = f z := fun z w hw ↦ by
    lift w to L.lattice using hw
    simp [f, L.lattice.add_mem_iff_left w.property, weierstrassP_add_coe]
  have h0 := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hdiff.continuous hper).isBounded
    (L.ω₁ / 2) 0
  simp only [f, L.ω₁_div_two_notMem_lattice, zero_mem, ↓reduceIte] at h0
  exact inv_ne_zero (sub_ne_zero.mpr (h _ L.ω₁_div_two_notMem_lattice)) h0

/-- **The point map is surjective**: every point of the Weierstrass curve of `L` is the point at
infinity or `(℘(z), ℘'(z) / 2)` for some `z ∉ Λ`. -/
theorem weierstrassPoint_surjective : Function.Surjective L.weierstrassPoint := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, L.weierstrassPoint_zero⟩
  obtain ⟨z, hz, rfl⟩ := L.exists_weierstrassP_eq x
  have hy : y ^ 2 = (℘'[L] z / 2) ^ 2 := by
    have h₁ := (Affine.equation_iff ..).mp h.1
    have h₂ := (Affine.equation_iff ..).mp (L.equation_weierstrassP hz)
    simp only [weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃] at h₁ h₂
    linear_combination h₁ - h₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
  · exact ⟨z, L.weierstrassPoint_of_notMem hz⟩
  · refine ⟨-z, ?_⟩
    rw [weierstrassPoint_neg, L.weierstrassPoint_of_notMem hz, Affine.Point.neg_some]
    simp [Affine.negY]

end PeriodPair

/-! ### Homothetic lattices -/

namespace PeriodPair

variable {L L' : PeriodPair} {c : ℂˣ}

/-- If `Λ' = c Λ`, the curve of `Λ'` is obtained from that of `Λ` by the change of variables
`(x, y) ↦ (c⁻² x, c⁻³ y)`, that is, with `u = c` and `r = s = t = 0`. -/
lemma weierstrassCurve_eq_smul_of_lattice_eq (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve = (⟨c, 0, 0, 0⟩ : VariableChange ℂ) • L.weierstrassCurve := by
  rw [weierstrassCurve_eq_of_lattice_eq h, weierstrassCurve_smul]

/-- Homothetic lattices have the same `j`-invariant. -/
lemma weierstrassCurve_j_eq_of_lattice_eq_smul (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve.j = L.weierstrassCurve.j := by
  simp only [weierstrassCurve_eq_smul_of_lattice_eq h, variableChange_j]

/-- For `Λ' = c Λ`, the isomorphism `E_{Λ'}(ℂ) ≃+ E_Λ(ℂ)` given by the change of variables
`(x, y) ↦ (c² x, c³ y)`. It sends the point of `c z` to the point of `z`
(`PeriodPair.pointAddEquivOfLatticeEq_weierstrassPoint`). -/
def pointAddEquivOfLatticeEq (h : L'.lattice = (c • L).lattice) :
    L'.weierstrassCurve.toAffine.Point ≃+ L.weierstrassCurve.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    (weierstrassCurve_eq_smul_of_lattice_eq h)).trans
    (Affine.Point.addEquivVariableChange L.weierstrassCurve _)

/-- On affine points, `PeriodPair.pointAddEquivOfLatticeEq` is `(x, y) ↦ (c² x, c³ y)`. -/
lemma pointAddEquivOfLatticeEq_some (h : L'.lattice = (c • L).lattice) {x y x' y' : ℂ}
    (hxy : L'.weierstrassCurve.toAffine.Nonsingular x y)
    (hxy' : L.weierstrassCurve.toAffine.Nonsingular x' y') (hx : x' = c ^ 2 * x)
    (hy : y' = c ^ 3 * y) :
    pointAddEquivOfLatticeEq h (.some x y hxy) = .some x' y' hxy' := by
  simp [pointAddEquivOfLatticeEq, Affine.Point.cast_some (weierstrassCurve_eq_smul_of_lattice_eq h),
    hx, hy]

/-- **Rescaling naturality of the point map.** If `Λ' = c Λ`, the change of variables from `E_{Λ'}`
to `E_Λ` sends the point `(℘(c z; Λ'), ℘'(c z; Λ') / 2)` to `(℘(z; Λ), ℘'(z; Λ) / 2)`. -/
@[simp]
theorem pointAddEquivOfLatticeEq_weierstrassPoint (h : L'.lattice = (c • L).lattice) (z : ℂ) :
    pointAddEquivOfLatticeEq h (L'.weierstrassPoint (c * z)) = L.weierstrassPoint z := by
  have hmem : (c : ℂ) * z ∈ L'.lattice ↔ z ∈ L.lattice := by
    rw [h, mul_mem_lattice_smul_iff]
  by_cases hz : z ∈ L.lattice
  · rw [L'.weierstrassPoint_of_mem (hmem.mpr hz), L.weierstrassPoint_of_mem hz, map_zero]
  rw [L'.weierstrassPoint_of_notMem (mt hmem.mp hz), L.weierstrassPoint_of_notMem hz]
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  refine pointAddEquivOfLatticeEq_some h _ _ ?_ ?_
  · rw [weierstrassP_eq_of_lattice_eq h, weierstrassP_smul]
    field_simp
  · rw [derivWeierstrassP_eq_of_lattice_eq h, derivWeierstrassP_smul]
    field_simp

@[simp]
theorem pointAddEquivOfLatticeEq_symm_weierstrassPoint (h : L'.lattice = (c • L).lattice)
    (z : ℂ) : (pointAddEquivOfLatticeEq h).symm (L.weierstrassPoint z) =
      L'.weierstrassPoint (c * z) := by
  rw [AddEquiv.symm_apply_eq, pointAddEquivOfLatticeEq_weierstrassPoint]

/-- **Rescaling lattices is an isomorphism of pointed curves.** If `Λ' = c Λ`, the change of
variables with `u = c` and `r = s = t = 0` carries `E_Λ` with the point of `z` to `E_{Λ'}` with
the point of `c z`. -/
theorem smul_mk_weierstrassPoint (h : L'.lattice = (c • L).lattice) (z : ℂ) :
    (⟨c, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨L.weierstrassCurve, L.weierstrassPoint z⟩ : TauCeti.PointedWeierstrassCurve ℂ) =
      ⟨L'.weierstrassCurve, L'.weierstrassPoint (c * z)⟩ := by
  refine TauCeti.PointedWeierstrassCurve.ext_cast
    (weierstrassCurve_eq_smul_of_lattice_eq h).symm ?_
  rw [← pointAddEquivOfLatticeEq_symm_weierstrassPoint h z]
  simp [pointAddEquivOfLatticeEq, TauCeti.PointedWeierstrassCurve.smul_point]

/-- **Rescaling lattices is an isomorphism of framed curves.** If `Λ' = c Λ`, the change of
variables with `u = c` and `r = s = t = 0` carries `E_Λ` with the points of `z` and `w` to `E_{Λ'}`
with the points of `c z` and `c w`. -/
theorem smul_mk_weierstrassPoint_weierstrassPoint (h : L'.lattice = (c • L).lattice) (z w : ℂ) :
    (⟨c, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨L.weierstrassCurve, L.weierstrassPoint z, L.weierstrassPoint w⟩ :
          TauCeti.FramedWeierstrassCurve ℂ) =
      ⟨L'.weierstrassCurve, L'.weierstrassPoint (c * z), L'.weierstrassPoint (c * w)⟩ :=
  TauCeti.FramedWeierstrassCurve.ext_toPointed
    (by simp only [TauCeti.FramedWeierstrassCurve.toPointedFst_smul,
      TauCeti.FramedWeierstrassCurve.toPointedFst_mk, smul_mk_weierstrassPoint h])
    (by simp only [TauCeti.FramedWeierstrassCurve.toPointedSnd_smul,
      TauCeti.FramedWeierstrassCurve.toPointedSnd_mk, smul_mk_weierstrassPoint h])

end PeriodPair
