/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Point.Basic
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Level.Thirteen
-- Proof-only: uniqueness of finite fields, explicit models of `𝔽₄` and `𝔽₉`, the pseudo-division
-- step for resultants and the discriminant as a resultant.
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.PseudoDivision

/-!
# Reduction and point counts of the genus-two model of `X₁(13)`

The modular curve `X₁(13)` has genus two, and the smooth projective completion `C` of

`y² + (x³ + x² + 1) y = x² + x`

is a model of it over `ℚ`; its noncuspidal points are identified with `Y₁(13)` through the
moduli map in `TauCeti.XOneThirteen.yOneThirteenPointsEquiv`. This file records `C` as the
genus-two Weierstrass model `TauCeti.XOneThirteen.model` over `ℤ` and proves the arithmetic facts
about its reductions that the study of the Jacobian `J₁(13)` uses.

*Good reduction away from `13`.* The Weierstrass form `4f + h²` of the model is the monic sextic
`x⁶ + 2x⁵ + x⁴ + 2x³ + 6x² + 4x + 1`, of discriminant `-2¹² · 13²`, so the model has discriminant
`Δ = -13²` (`TauCeti.XOneThirteen.Δ_model`). Hence its base change to a commutative ring `R` is
smooth exactly when `13` is a unit of `R` (`TauCeti.XOneThirteen.isSmooth_map_iff`); in
particular the reduction modulo a prime `p` is a smooth curve of genus two exactly when
`p ≠ 13`, including at `p = 2`, where the Weierstrass form says nothing.

*Point counts.* Over every field the curve has the two points `U = (1 : 0 : 0)` and
`V = (1 : -1 : 0)` on the line at infinity of `ℙ(1, 3, 1)`, the branches `y ∼ 1/x` and
`y ∼ -x³` (`TauCeti.XOneThirteen.pointCount_map`). Over finite fields of `2`, `4`, `3` and `9`
elements the curve has `6`, `6`, `6` and `8` points. In a direct count, writing `x = a + bt` with
`𝔽₄ = 𝔽₂[t]/(t² + t + 1)` and `𝔽₉ = 𝔽₃[t]/(t² + 1)`, the numbers of affine solutions `y` over the
values of `x` in lexicographic order of `(a, b)` are `(2, 0, 2, 0)` over `𝔽₄` and
`(2, 0, 0, 2, 0, 0, 2, 0, 0)` over `𝔽₉`; over `𝔽₂` and `𝔽₃` they are `(2, 2)` and `(2, 0, 2)`.
These counts are the input of the identity `#B(𝔽_q) = (#C(𝔽_q)² + #C(𝔽_{q²}))/2 - q` for the
Jacobian `B` of a smooth curve of genus two, which is not proved here; for `C` it gives
`(36 + 6)/2 - 2 = 19` at `q = 2` and `(36 + 8)/2 - 3 = 19` at `q = 3`.

## Main definitions

* `TauCeti.XOneThirteen.model`: the Weierstrass model `y² + (x³ + x² + 1) y = x² + x` over `ℤ`.
* `TauCeti.XOneThirteen.affinePointEquiv R`: its affine points over `R` are the solutions of
  `TauCeti.XOneThirteen.Equation`.

## Main results

* `TauCeti.XOneThirteen.weierstrassForm_model`, `TauCeti.XOneThirteen.discr_weierstrassForm_model`:
  the Weierstrass form and its discriminant `-2¹² · 13²`.
* `TauCeti.XOneThirteen.Δ_model`: the discriminant of the model is `-13²`.
* `TauCeti.XOneThirteen.isSmooth_map_iff`, `TauCeti.XOneThirteen.isSmooth_map_zmod_iff`: the model
  is smooth over `R` exactly when `13` is a unit of `R`, and modulo a prime `p` exactly when
  `p ≠ 13`.
* `TauCeti.XOneThirteen.pointCount_map`: over a field, the points of `C` are its affine points
  and the two points at infinity.
* `TauCeti.XOneThirteen.pointCount_map_of_card_eq_two`,
  `TauCeti.XOneThirteen.pointCount_map_of_card_eq_four`,
  `TauCeti.XOneThirteen.pointCount_map_of_card_eq_three`,
  `TauCeti.XOneThirteen.pointCount_map_of_card_eq_nine`: `#C(𝔽₂) = #C(𝔽₄) = #C(𝔽₃) = 6` and
  `#C(𝔽₉) = 8`.

## Implementation notes

The discriminant of the Weierstrass form is the resultant of the sextic and its derivative, which
is computed by five fraction-free pseudo-division steps
(`Polynomial.pow_mul_resultant_eq_of_C_mul_eq`) rather than as an `11 × 11` Sylvester
determinant. The point counts over a finite field `K` are transported along a ring isomorphism
`K ≃+* F` (`FiniteField.ringEquivOfCardEq`) to an explicit field `F`: `ZMod 2` or `ZMod 3`, or the
quadratic algebra `𝔽₂[t]/(t² - 1 - t)` or `𝔽₃[t]/(t² + 1)`, where they are decided.

## References

* B. Mazur and J. Tate, *Points of order 13 on elliptic curves*, Invent. Math. 22 (1973), 41–49,
  §3 (the good reduction of `J₁(13)` away from `13` and the point counts).
* P. Bruin, M. Derickx and M. Stoll, *Elliptic curves with a point of order 13 defined over cyclic
  cubic fields*, 2021, §3, p. 3, https://www.mathe2.uni-bayreuth.de/stoll/papers/cyc13-v6.pdf
  (this model of `X₁(13)`).
* A. V. Sutherland and M. van Hoeij, *Optimized equations for X₁(N)*,
  https://math.mit.edu/~drew/X1_optcurves.html, row N = 13.
-/

public section

open Polynomial TauCeti.HyperellipticCurve

namespace TauCeti.XOneThirteen

/-- The model `y² + (x³ + x² + 1) y = x² + x` of `X₁(13)` as a Weierstrass model of genus two over
`ℤ`, with `f = x² + x` and `h = x³ + x² + 1`. Its discriminant is `-13²` (`Δ_model`). -/
noncomputable def model : Model ℤ 2 where
  f := X ^ 2 + X
  h := X ^ 3 + X ^ 2 + 1
  natDegree_f_le := by compute_degree!
  natDegree_h_le := by compute_degree!

@[simp]
theorem model_f : model.f = X ^ 2 + X :=
  (rfl)

@[simp]
theorem model_h : model.h = X ^ 3 + X ^ 2 + 1 :=
  (rfl)

/-- Over a commutative ring `R`, the affine points of the model are the solutions `(x, y)` of
`y² + (x³ + x² + 1) y = x² + x`. -/
def affinePointEquiv (R : Type*) [CommRing R] :
    (model.map (Int.castRingHom R)).AffinePoint ≃ {p : R × R // Equation p.1 p.2} where
  toFun P := ⟨(P.x, P.y), by simpa [Model.map_f, Model.map_h, equation_iff] using P.equation⟩
  invFun p := ⟨p.val.1, p.val.2, by
    simpa [Model.map_f, Model.map_h, equation_iff] using p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem affinePointEquiv_apply {R : Type*} [CommRing R]
    (P : (model.map (Int.castRingHom R)).AffinePoint) :
    (affinePointEquiv R P : R × R) = (P.x, P.y) :=
  (rfl)

@[simp]
theorem affinePointEquiv_symm_apply_x {R : Type*} [CommRing R]
    (p : {p : R × R // Equation p.1 p.2}) : ((affinePointEquiv R).symm p).x = p.val.1 :=
  (rfl)

@[simp]
theorem affinePointEquiv_symm_apply_y {R : Type*} [CommRing R]
    (p : {p : R × R // Equation p.1 p.2}) : ((affinePointEquiv R).symm p).y = p.val.2 :=
  (rfl)

/-! ### The discriminant -/

/-- The Weierstrass form `4f + h²` of the model is `x⁶ + 2x⁵ + x⁴ + 2x³ + 6x² + 4x + 1`. -/
theorem weierstrassForm_model :
    model.weierstrassForm = X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 := by
  rw [Model.weierstrassForm_def, model_f, model_h]
  ring

/-- The resultant of the Weierstrass form and its derivative is `2¹² · 13²`. Five pseudo-division
steps, with remainders `r₁, …, r₄` of degrees `4, 3, 2, 1` and final remainder `1`, reduce it to a
product of integers. -/
private theorem resultant_derivative_weierstrassForm_model :
    resultant model.weierstrassForm (derivative model.weierstrassForm) 6 5 = 2 ^ 12 * 13 ^ 2 := by
  set G : ℤ[X] := X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 with hG
  set g₁ : ℤ[X] := 3 * X ^ 5 + 5 * X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 6 * X + 2 with hg₁
  set r₁ : ℤ[X] := 2 * X ^ 4 - 7 * X ^ 3 - 33 * X ^ 2 - 24 * X - 7 with hr₁
  set r₂ : ℤ[X] := 47 * X ^ 3 + 131 * X ^ 2 + 90 * X + 25 with hr₂
  set r₃ : ℤ[X] := 246 * X ^ 2 + 136 * X + 43 with hr₃
  set r₄ : ℤ[X] := 25 * X + 7 with hr₄
  have hder : derivative G = C 2 * g₁ := by
    simp only [hG, hg₁, derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat,
      derivative_X, derivative_one, Nat.cast_ofNat, map_ofNat]
    ring
  have h₁ := pow_mul_resultant_eq_of_C_mul_eq (f := G) (g := g₁) (q := 3 * X + 1) (r := r₁)
    (c := 9) (d := -1) (m := 6) (n := 5) (k := 4)
    (by simp only [hG, hg₁, hr₁, map_neg, map_one, map_ofNat]; ring)
    (by linarith [show (3 * X + 1 : ℤ[X]).natDegree ≤ 1 by compute_degree])
    (by rw [hg₁]; compute_degree!) (by rw [hr₁]; compute_degree!) (by norm_num)
  have h₂ := pow_mul_resultant_eq_of_C_mul_eq (f := g₁) (g := r₁) (q := 6 * X + 31) (r := r₂)
    (c := 4) (d := 9) (m := 5) (n := 4) (k := 3)
    (by simp only [hg₁, hr₁, hr₂, map_ofNat]; ring)
    (by linarith [show (6 * X + 31 : ℤ[X]).natDegree ≤ 1 by compute_degree])
    (by rw [hr₁]; compute_degree!) (by rw [hr₂]; compute_degree!) (by norm_num)
  have h₃ := pow_mul_resultant_eq_of_C_mul_eq (f := r₁) (g := r₂) (q := 94 * X - 591) (r := r₃)
    (c := 2209) (d := -16) (m := 4) (n := 3) (k := 2)
    (by simp only [hr₁, hr₂, hr₃, map_neg, map_ofNat]; ring)
    (by linarith [show (94 * X - 591 : ℤ[X]).natDegree ≤ 1 by compute_degree])
    (by rw [hr₂]; compute_degree!) (by rw [hr₃]; compute_degree!) (by norm_num)
  have h₄ := pow_mul_resultant_eq_of_C_mul_eq (f := r₂) (g := r₃) (q := 5781 * X + 12917)
    (r := r₄) (c := 30258) (d := 28717) (m := 3) (n := 2) (k := 1)
    (by simp only [hr₂, hr₃, hr₄, map_ofNat]; ring)
    (by linarith [show (5781 * X + 12917 : ℤ[X]).natDegree ≤ 1 by compute_degree])
    (by rw [hr₃]; compute_degree!) (by rw [hr₄]; compute_degree!) (by norm_num)
  have h₅ := pow_mul_resultant_eq_of_C_mul_eq (f := r₃) (g := r₄) (q := 6150 * X + 1678) (r := 1)
    (c := 625) (d := 15129) (m := 2) (n := 1) (k := 0)
    (by simp only [hr₃, hr₄, map_ofNat]; ring)
    (by linarith [show (6150 * X + 1678 : ℤ[X]).natDegree ≤ 1 by compute_degree])
    (by rw [hr₄]; compute_degree!) (by simp) (by norm_num)
  have hlast : resultant r₄ 1 1 0 = 1 := by
    rw [← C_1, resultant_C_zero_right, one_pow]
  rw [show g₁.coeff 5 = 3 by simp [hg₁, coeff_X, coeff_X_pow]] at h₁
  rw [show r₁.coeff 4 = 2 by simp [hr₁, coeff_X, coeff_X_pow]] at h₂
  rw [show r₂.coeff 3 = 47 by simp [hr₂, coeff_X, coeff_X_pow]] at h₃
  rw [show r₃.coeff 2 = 246 by simp [hr₃, coeff_X, coeff_X_pow]] at h₄
  rw [show r₄.coeff 1 = 25 by simp [hr₄, coeff_X], hlast] at h₅
  norm_num at h₁ h₂ h₃ h₄ h₅
  rw [weierstrassForm_model, ← hG, hder, resultant_C_mul_right]
  linarith

/-- The discriminant of the Weierstrass form `x⁶ + 2x⁵ + x⁴ + 2x³ + 6x² + 4x + 1` of the model is
`-2¹² · 13²`. -/
theorem discr_weierstrassForm_model : model.weierstrassForm.discr = -(2 ^ 12 * 13 ^ 2) := by
  have hmonic : model.weierstrassForm.Monic := by
    rw [weierstrassForm_model]
    monicity!
  have hdeg : model.weierstrassForm.natDegree = 6 := by
    rw [weierstrassForm_model]
    compute_degree!
  rw [hmonic.discr_eq_neg_one_pow_mul_resultant_deriv, hdeg,
    resultant_derivative_weierstrassForm_model]
  norm_num

/-- **The discriminant of the model of `X₁(13)`** is `-13²`. -/
@[simp]
theorem Δ_model : model.Δ = -13 ^ 2 := by
  have h := model.two_pow_mul_Δ
  have hdeg : model.weierstrassForm.natDegree = 6 := by
    rw [weierstrassForm_model]
    compute_degree!
  rw [formDiscr_of_natDegree_eq hdeg, discr_weierstrassForm_model] at h
  norm_num at h
  linarith

/-- **Good reduction away from `13`.** The base change of the model to a commutative ring `R` is
smooth exactly when `13` is a unit of `R`. -/
theorem isSmooth_map_iff {R : Type*} [CommRing R] :
    (model.map (Int.castRingHom R)).IsSmooth ↔ IsUnit (13 : R) := by
  rw [Model.isSmooth_iff, Model.map_Δ, Δ_model, map_neg, map_pow, IsUnit.neg_iff,
    isUnit_pow_iff two_ne_zero, map_ofNat]

/-- The reduction of the model modulo a prime `p` is smooth exactly when `p ≠ 13`. -/
theorem isSmooth_map_zmod_iff (p : ℕ) [Fact p.Prime] :
    (model.map (Int.castRingHom (ZMod p))).IsSmooth ↔ p ≠ 13 := by
  rw [isSmooth_map_iff, show (13 : ZMod p) = ((13 : ℕ) : ZMod p) by norm_cast,
    ZMod.isUnit_prime_iff_not_dvd (by decide),
    Nat.prime_dvd_prime_iff_eq (by decide) Fact.out, ne_comm]

/-! ### Point counts -/

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, the curve has the affine solutions of `y² + (x³ + x² + 1) y = x² + x` and
the two points `(1 : 0 : 0)` and `(1 : -1 : 0)` at infinity. -/
theorem pointCount_map :
    (model.map (Int.castRingHom K)).pointCount = Nat.card {p : K × K // Equation p.1 p.2} + 2 := by
  have hh : (model.map (Int.castRingHom K)).h.coeff (2 + 1) = 1 := by
    simp [Model.map_h, coeff_X_pow, coeff_one]
  have hf : (model.map (Int.castRingHom K)).f.coeff (2 * 2 + 2) = 0 := by
    simp [Model.map_f, coeff_X_pow, coeff_X]
  -- The points at infinity are the roots `0` and `-1` of `y² + y = y (y + 1)`.
  have hinf : {y : K // y ^ 2 + 1 * y = 0} ≃ ({0, -1} : Set K) :=
    Equiv.subtypeEquivRight fun y ↦ by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, eq_neg_iff_add_eq_zero, ← mul_eq_zero]
      constructor <;> intro h <;> linear_combination h
  rw [Model.pointCount_def, Nat.card_congr (affinePointEquiv K), hh, hf, Nat.card_congr hinf,
    Nat.card_coe_set_eq, Set.ncard_pair (by simp)]

variable {K} {L : Type*} [Field L]

/-- The number of points of the model is the same over isomorphic fields. -/
private theorem pointCount_map_congr (e : K ≃+* L) :
    (model.map (Int.castRingHom L)).pointCount = (model.map (Int.castRingHom K)).pointCount := by
  rw [← Model.pointCount_map_ringEquiv _ e, Model.map_map]
  congr 2
  exact RingHom.ext_int _ _

end Field

/-- `t² = 1 + t` has no root in `𝔽₂`, so the quadratic algebra `𝔽₂[t]/(t² - 1 - t)` is a field,
with four elements. -/
local instance fact_quadraticAlgebra_zmod_two : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide⟩

/-- `-1` is not a square in `𝔽₃`, so the quadratic algebra `𝔽₃[t]/(t² + 1)` is a field, with nine
elements. -/
local instance fact_quadraticAlgebra_zmod_three : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨by decide⟩

/-- Over a finite field `K` with an explicit model `F` of the same cardinality, the point count is
the number of affine solutions over `F` plus `2`. -/
private theorem pointCount_map_of_card_eq {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (hKF : Fintype.card K = Fintype.card F) :
    (model.map (Int.castRingHom K)).pointCount = Nat.card {p : F × F // Equation p.1 p.2} + 2 := by
  rw [pointCount_map_congr (FiniteField.ringEquivOfCardEq hKF).symm, pointCount_map]

/-- **`#C(𝔽₂) = 6`**: over a field with two elements the model has four affine points and the two
points at infinity. -/
theorem pointCount_map_of_card_eq_two {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 2) : (model.map (Int.castRingHom K)).pointCount = 6 := by
  rw [pointCount_map_of_card_eq (F := ZMod 2) (by rw [hK, ZMod.card])]
  simp only [equation_iff]
  rw [Nat.card_eq_fintype_card]
  decide

/-- **`#C(𝔽₃) = 6`**: over a field with three elements the model has four affine points and the
two points at infinity. -/
theorem pointCount_map_of_card_eq_three {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 3) : (model.map (Int.castRingHom K)).pointCount = 6 := by
  rw [pointCount_map_of_card_eq (F := ZMod 3) (by rw [hK, ZMod.card])]
  simp only [equation_iff]
  rw [Nat.card_eq_fintype_card]
  decide

/-- Over a finite field `K` with `q²` elements, where `𝔽_q[t]/(t² - a - bt)` is a field, the point
count is the number of affine solutions `(x, y)` with `x = x₀ + x₁t` and `y = y₀ + y₁t`, counted
over the coordinates `((x₀, x₁), (y₀, y₁))` in `𝔽_q`, plus `2`. -/
private theorem pointCount_map_of_card_eq_sq {K R : Type*} [Field K] [Fintype K] [Field R]
    [Fintype R] {a b : R} [Fact (∀ r : R, r ^ 2 ≠ a + b * r)]
    (hK : Fintype.card K = Fintype.card R ^ 2) :
    (model.map (Int.castRingHom K)).pointCount =
      Nat.card {q : (R × R) × (R × R) // Equation (⟨q.1.1, q.1.2⟩ : QuadraticAlgebra R a b)
        ⟨q.2.1, q.2.2⟩} + 2 := by
  let e := QuadraticAlgebra.equivProd a b
  let _ : Fintype (QuadraticAlgebra R a b) := Fintype.ofEquiv _ e.symm
  rw [pointCount_map_of_card_eq (F := QuadraticAlgebra R a b)
    (by rw [hK, Fintype.card_congr e, Fintype.card_prod, sq]),
    ← Nat.card_congr ((e.symm.prodCongr e.symm).subtypeEquiv fun _ ↦ Iff.rfl)]
  simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    QuadraticAlgebra.equivProd_symm_apply]

/-- **`#C(𝔽₄) = 6`**: over a field with four elements the model has four affine points and the
two points at infinity. -/
theorem pointCount_map_of_card_eq_four {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 4) : (model.map (Int.castRingHom K)).pointCount = 6 := by
  rw [pointCount_map_of_card_eq_sq (a := (1 : ZMod 2)) (b := 1) (by rw [hK, ZMod.card]; norm_num)]
  simp only [equation_iff]
  rw [Nat.card_eq_fintype_card]
  decide

/-- **`#C(𝔽₉) = 8`**: over a field with nine elements the model has six affine points and the two
points at infinity. -/
theorem pointCount_map_of_card_eq_nine {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 9) : (model.map (Int.castRingHom K)).pointCount = 8 := by
  rw [pointCount_map_of_card_eq_sq (a := (-1 : ZMod 3)) (b := 0) (by rw [hK, ZMod.card]; norm_num)]
  simp only [equation_iff]
  rw [Nat.card_eq_fintype_card]
  decide

end TauCeti.XOneThirteen
