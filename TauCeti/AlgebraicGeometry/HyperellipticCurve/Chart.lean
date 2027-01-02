/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.CoordChange
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Point.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.RingTheory.Etale.Discriminant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.QuadraticAlgebra.Basic

/-!
# Affine charts of a hyperelliptic double cover

The chart over the affine line has coordinate ring `R[x,y]/(y² + h(x)y - f(x))`.
We use Mathlib's `QuadraticAlgebra` to exhibit the free basis `1, y` over `R[x]`.
The traces of `y` and `y²` are `-h` and `2f + h²` by `QuadraticAlgebra.trace_omega`
and `TauCeti.QuadraticAlgebra.trace_omega_sq` (in `TauCeti.Algebra.QuadraticAlgebra.TracePower`).
The Weierstrass form cuts out the discriminant
locus. After any base change on the affine line, its invertibility characterizes
étaleness of the cover, including in characteristic two where the form is `h²`.

The other chart uses the reversed polynomials at the prescribed degrees, including
any leading zeros. On the common principal open the coordinates are related by
`x' = 1/x` and `y' = y/x^(g+1)`. This is the chart change of the weighted projective
equation with weights `1, g+1, 1` (see Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, §7.4.3).
-/

public section

noncomputable section

open Polynomial
open scoped QuadraticAlgebra TensorProduct

namespace TauCeti.HyperellipticCurve.Model

variable {R : Type*} [CommRing R] {g : ℕ} (W : Model R g)

/-! ### Coordinate algebra of the affine chart -/

/-- The algebra of the chart `z = 1`, free on `1, y` over `R[X]`. -/
abbrev ChartRing := QuadraticAlgebra R[X] W.f (-W.h)

/-- The pullback of the coordinate on the affine line. -/
abbrev chartX : W.ChartRing := algebraMap R[X] W.ChartRing X

/-- The second coordinate on the affine chart. -/
abbrev chartY : W.ChartRing := ω

/-- The defining relation of the affine chart. -/
@[simp]
theorem chartY_sq_add_aeval_h_mul :
    W.chartY ^ 2 + aeval W.chartX W.h * W.chartY = aeval W.chartX W.f := by
  rw [chartX, ← algebraMap_eq_aeval, ← algebraMap_eq_aeval, chartY, sq,
    QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp [neg_mul, add_assoc]

/-- The trace discriminant of the cover in the basis `1, y`. -/
theorem discr_chartRing :
    Algebra.discr R[X] (QuadraticAlgebra.basis W.f (-W.h)) = W.weierstrassForm := by
  rw [Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def, neg_sq, add_comm,
    weierstrassForm_def]

/-- After any base change on the affine line the cover is étale exactly where
the Weierstrass form becomes a unit. In particular a field-valued fibre is étale
precisely off the roots of the form. -/
theorem etale_baseChange_chartRing_iff (A : Type*) [CommRing A] [Algebra R[X] A] :
    Algebra.Etale A (A ⊗[R[X]] W.ChartRing) ↔ IsUnit (algebraMap R[X] A W.weierstrassForm) := by
  rw [← discr_chartRing, TauCeti.Algebra.isUnit_algebraMap_discr_iff_etale_baseChange]

section Points

/-- A map from the coordinate algebra is determined by the images of the two coordinates. -/
@[ext]
theorem chartRing_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ ψ : W.ChartRing →ₐ[R] A}
    (hx : φ W.chartX = ψ W.chartX) (hy : φ W.chartY = ψ W.chartY) : φ = ψ := by
  have hp : φ.comp (IsScalarTower.toAlgHom R R[X] W.ChartRing) =
      ψ.comp (IsScalarTower.toAlgHom R R[X] W.ChartRing) := by
    apply Polynomial.algHom_ext
    simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, chartX] using hx
  apply AlgHom.ext
  intro z
  rw [← QuadraticAlgebra.re_smul_add_im_smul z]
  simp only [Algebra.smul_def, map_add, map_mul, map_one]
  have he (p : R[X]) :
      φ (algebraMap R[X] W.ChartRing p) = ψ (algebraMap R[X] W.ChartRing p) := by
    simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] using DFunLike.congr_fun hp p
  rw [he, he, ← chartY, hy]

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Evaluation of regular functions at a solution of the chart equation. -/
def chartLift (x y : A) (h : y ^ 2 + aeval x W.h * y = aeval x W.f) :
    W.ChartRing →ₐ[R] A :=
  letI := (aeval (R := R) x).toRingHom.toAlgebra
  (QuadraticAlgebra.lift (a := W.f) (b := -W.h) (A := A) ⟨y, by
    simpa only [Algebra.smul_def, mul_one, map_neg, neg_mul, sub_eq_add_neg, sq,
      RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      eq_sub_of_add_eq h⟩).restrictScalars R

@[simp]
theorem chartLift_chartX (x y : A) (h) : W.chartLift x y h W.chartX = x := by
  let := (aeval (R := R) x).toRingHom.toAlgebra
  rw [chartLift, AlgHom.restrictScalars_apply, chartX, AlgHom.commutes]
  exact aeval_X x

@[simp]
theorem chartLift_chartY (x y : A) (h) : W.chartLift x y h W.chartY = y := by
  let := (aeval (R := R) x).toRingHom.toAlgebra
  rw [chartLift, AlgHom.restrictScalars_apply, chartY, TauCeti.QuadraticAlgebra.lift_omega]

/-- The chart ring represents affine points over every `R`-algebra. -/
def affinePointEquiv (A : Type*) [CommRing A] [Algebra R A] :
    (W.ChartRing →ₐ[R] A) ≃ (W.baseChange A).AffinePoint where
  toFun φ := ⟨φ W.chartX, φ W.chartY, by
    simpa only [baseChange, map_h, map_f, eval_map_algebraMap, aeval_algHom_apply, map_add,
      map_mul, map_pow] using congrArg φ W.chartY_sq_add_aeval_h_mul⟩
  invFun P := W.chartLift P.x P.y (by
    simpa only [baseChange, map_h, map_f, eval_map_algebraMap] using P.equation)
  left_inv φ := W.chartRing_ext (by simp) (by simp)
  right_inv P := AffinePoint.ext (by simp) (by simp)

@[simp]
theorem affinePointEquiv_x (φ : W.ChartRing →ₐ[R] A) :
    (W.affinePointEquiv A φ).x = φ W.chartX := (rfl)

@[simp]
theorem affinePointEquiv_y (φ : W.ChartRing →ₐ[R] A) :
    (W.affinePointEquiv A φ).y = φ W.chartY := (rfl)

@[simp]
theorem affinePointEquiv_symm_chartX (P : (W.baseChange A).AffinePoint) :
    (W.affinePointEquiv A).symm P W.chartX = P.x := by
  simp [affinePointEquiv]

@[simp]
theorem affinePointEquiv_symm_chartY (P : (W.baseChange A).AffinePoint) :
    (W.affinePointEquiv A).symm P W.chartY = P.y := by
  simp [affinePointEquiv]

end Points

/-! ### The chart at infinity -/

/-- The model in coordinates `z/x, y/x^(g+1)` on the chart where the first
homogeneous coordinate is invertible. -/
def infinityChart : Model R g :=
  (⟨GL2WeylElement R, 1, 0, by simp⟩ : CoordChange R g) • W

/-- Swapping the two weight-one coordinates, with no scaling or translation of
the weight-`g+1` coordinate, gives the infinity chart. -/
theorem infinityChart_eq_smul :
    W.infinityChart = (⟨GL2WeylElement R, 1, 0, by simp⟩ : CoordChange R g) • W := (rfl)

/-- Reflect `f` at its prescribed degree bound `2g+2`, retaining leading zeros. -/
@[simp]
theorem infinityChart_f : W.infinityChart.f = W.f.reflect (2 * g + 2) := by
  simp [infinityChart_eq_smul, homogSubst_eq_reflect W.natDegree_f_le]

/-- Reflect `h` at its prescribed degree bound `g+1`, retaining leading zeros. -/
@[simp]
theorem infinityChart_h : W.infinityChart.h = W.h.reflect (g + 1) := by
  simp [infinityChart_eq_smul, homogSubst_eq_reflect W.natDegree_h_le]

/-- Exchanging the two charts twice recovers the original equation. -/
@[simp]
theorem infinityChart_infinityChart : W.infinityChart.infinityChart = W := by
  ext <;> simp

/-- The infinity chart commutes with arbitrary changes of the coefficient ring,
even when the actual degrees drop. -/
@[simp]
theorem map_infinityChart {S : Type*} [CommRing S] (φ : R →+* S) :
    W.infinityChart.map φ = (W.map φ).infinityChart := by
  ext <;> simp [reflect_map]

/-- At first coordinate zero the infinity chart equation over `R` uses the coefficients
of `h` and `f` at indices `g+1` and `2g+2`, even when these exceed the actual degrees. -/
theorem infinityChart_equation_zero_iff (y : R) :
    y ^ 2 + W.infinityChart.h.eval 0 * y = W.infinityChart.f.eval 0 ↔
      y ^ 2 + W.h.coeff (g + 1) * y = W.f.coeff (2 * g + 2) := by
  simp [← coeff_zero_eq_eval_zero, coeff_reflect]

/-- The `R`-valued points of the infinity chart with first coordinate zero correspond
to roots in `R` of the quadratic with coefficients `h_{g+1}` and `-f_{2g+2}`. -/
def infinityPointEquiv :
    {P : W.infinityChart.AffinePoint // P.x = 0} ≃
      {y : R // y ^ 2 + W.h.coeff (g + 1) * y = W.f.coeff (2 * g + 2)} where
  toFun P := ⟨P.val.y, (W.infinityChart_equation_zero_iff _).mp (by
    simpa only [P.property] using P.val.equation)⟩
  invFun y := ⟨⟨0, y.val, (W.infinityChart_equation_zero_iff _).mpr y.property⟩, rfl⟩
  left_inv P := Subtype.ext (AffinePoint.ext P.property.symm rfl)
  right_inv _ := rfl

@[simp]
theorem infinityPointEquiv_apply (P : {P : W.infinityChart.AffinePoint // P.x = 0}) :
    (W.infinityPointEquiv P).val = P.val.y := (rfl)

@[simp]
theorem infinityPointEquiv_symm_x (y) : (W.infinityPointEquiv.symm y).val.x = 0 := (rfl)

@[simp]
theorem infinityPointEquiv_symm_y (y) : (W.infinityPointEquiv.symm y).val.y = y.val := (rfl)

/-! ### Gluing on the principal opens -/

/-- The coordinate ring of the common open, obtained by inverting the base coordinate. -/
abbrev ChartOverlap := Localization.Away W.chartX

/-- The first coordinate on the overlap. -/
abbrev overlapX : W.ChartOverlap := algebraMap W.ChartRing W.ChartOverlap W.chartX

/-- The second coordinate on the overlap. -/
abbrev overlapY : W.ChartOverlap := algebraMap W.ChartRing W.ChartOverlap W.chartY

/-- The inverse of the first coordinate on the overlap. -/
abbrev overlapInvX : W.ChartOverlap := IsLocalization.Away.invSelf W.chartX

/-- An `R`-algebra map out of the overlap is determined by the images of `x` and `y`. -/
@[ext]
theorem chartOverlap_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ ψ : W.ChartOverlap →ₐ[R] A} (hx : φ W.overlapX = ψ W.overlapX)
    (hy : φ W.overlapY = ψ W.overlapY) : φ = ψ := by
  apply IsLocalization.algHom_ext (Submonoid.powers W.chartX)
  apply W.chartRing_ext
  · simpa only [AlgHom.comp_apply, Algebra.algHom, IsScalarTower.toAlgHom_apply, overlapX]
      using hx
  · simpa only [AlgHom.comp_apply, Algebra.algHom, IsScalarTower.toAlgHom_apply, overlapY]
      using hy

/-- A solution on the affine chart with invertible first coordinate gives a solution
in the chart at infinity by the weighted coordinate change. -/
theorem infinityChart_equation_of_mul_eq_one {A : Type*} [CommRing A] [Algebra R A] {x y u : A}
    (h : y ^ 2 + aeval x W.h * y = aeval x W.f) (hu : u * x = 1) :
    (u ^ (g + 1) * y) ^ 2 + aeval u W.infinityChart.h * (u ^ (g + 1) * y) =
      aeval u W.infinityChart.f := by
  rw [infinityChart_eq_smul]
  have key := CoordChange.pow_mul_equation_eq
    (⟨GL2WeylElement R, 1, 0, by simp⟩ : CoordChange R g) W
    (x' := u) (m := x) (Y := y) (y' := u ^ (g + 1) * y) (by simp [hu]) (by simp)
  simpa only [sub_eq_zero.mpr h, mul_zero, Units.val_one, map_one, one_pow, one_mul,
    sub_eq_zero] using key.symm

/-- The defining relation of the affine chart restricted to the overlap where `x` is a unit. -/
@[simp]
theorem overlapY_sq_add_aeval_h_mul :
    W.overlapY ^ 2 + aeval W.overlapX W.h * W.overlapY = aeval W.overlapX W.f := by
  simpa only [overlapX, overlapY, map_add, map_pow, map_mul, ← aeval_algebraMap_apply] using
    congrArg (algebraMap W.ChartRing W.ChartOverlap) W.chartY_sq_add_aeval_h_mul

private def overlapHom (V : Model R g) (hV : V = W.infinityChart) :
    V.ChartOverlap →ₐ[R] W.ChartOverlap :=
  IsLocalization.Away.liftAlgHom V.chartX
    (f := V.chartLift W.overlapInvX (W.overlapInvX ^ (g + 1) * W.overlapY)
      (by
        rw [hV]
        exact W.infinityChart_equation_of_mul_eq_one W.overlapY_sq_add_aeval_h_mul
          (by rw [mul_comm, IsLocalization.Away.mul_invSelf])))
    (by
      rw [chartLift_chartX]
      exact IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf W.chartX))

private theorem overlapHom_X (V : Model R g) (hV : V = W.infinityChart) :
    W.overlapHom V hV V.overlapX = W.overlapInvX := by
  simp [overlapHom, overlapX]

private theorem overlapHom_Y (V : Model R g) (hV : V = W.infinityChart) :
    W.overlapHom V hV V.overlapY = W.overlapInvX ^ (g + 1) * W.overlapY := by
  simp [overlapHom, overlapY]

private theorem overlapHom_invX (V : Model R g) (hV : V = W.infinityChart) :
    W.overlapHom V hV V.overlapInvX = W.overlapX := by
  apply left_inv_eq_right_inv _ (show W.overlapInvX * W.overlapX = 1 by
    rw [mul_comm, IsLocalization.Away.mul_invSelf])
  rw [← W.overlapHom_X V hV, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

private theorem overlapHom_comp (V : Model R g) (hV : V = W.infinityChart)
    (hW : W = V.infinityChart) :
    (W.overlapHom V hV).comp (V.overlapHom W hW) = AlgHom.id R W.ChartOverlap := by
  apply W.chartOverlap_ext
  · simp only [AlgHom.comp_apply, overlapHom_X, overlapHom_invX, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, overlapHom_Y, map_mul, map_pow, overlapHom_invX,
      ← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul, AlgHom.id_apply]

/-- The transition isomorphism from the localized ring of the infinity chart
to the localized ring of the finite chart sends `x'`, its inverse and `y'` to
`1/x`, `x` and `y/x^(g+1)`. Use `chartOverlapEquiv_overlapX`,
`chartOverlapEquiv_overlapInvX` and `chartOverlapEquiv_overlapY` in this direction,
and the corresponding `chartOverlapEquiv_symm_` lemmas in the other direction. -/
def chartOverlapEquiv : W.infinityChart.ChartOverlap ≃ₐ[R] W.ChartOverlap :=
  AlgEquiv.ofAlgHom (W.overlapHom _ rfl)
    (W.infinityChart.overlapHom W W.infinityChart_infinityChart.symm)
    (W.overlapHom_comp _ rfl _) (W.infinityChart.overlapHom_comp W _ rfl)

@[simp]
theorem chartOverlapEquiv_overlapX :
    W.chartOverlapEquiv W.infinityChart.overlapX = W.overlapInvX :=
  W.overlapHom_X _ rfl

@[simp]
theorem chartOverlapEquiv_overlapInvX :
    W.chartOverlapEquiv W.infinityChart.overlapInvX = W.overlapX :=
  W.overlapHom_invX _ rfl

@[simp]
theorem chartOverlapEquiv_overlapY :
    W.chartOverlapEquiv W.infinityChart.overlapY = W.overlapInvX ^ (g + 1) * W.overlapY :=
  W.overlapHom_Y _ rfl

@[simp]
theorem chartOverlapEquiv_symm_overlapX :
    W.chartOverlapEquiv.symm W.overlapX = W.infinityChart.overlapInvX :=
  W.infinityChart.overlapHom_X W W.infinityChart_infinityChart.symm

@[simp]
theorem chartOverlapEquiv_symm_overlapInvX :
    W.chartOverlapEquiv.symm W.overlapInvX = W.infinityChart.overlapX :=
  W.infinityChart.overlapHom_invX W W.infinityChart_infinityChart.symm

@[simp]
theorem chartOverlapEquiv_symm_overlapY :
    W.chartOverlapEquiv.symm W.overlapY =
      W.infinityChart.overlapInvX ^ (g + 1) * W.infinityChart.overlapY :=
  W.infinityChart.overlapHom_Y W W.infinityChart_infinityChart.symm

/-- Restriction from the chart at infinity, expressed in the first chart's coordinates. -/
def infinityChartRestriction : W.infinityChart.ChartRing →ₐ[R] W.ChartOverlap :=
  W.chartOverlapEquiv.toAlgHom.comp
    (Algebra.algHom R W.infinityChart.ChartRing W.infinityChart.ChartOverlap)

theorem infinityChartRestriction_apply (a : W.infinityChart.ChartRing) :
    W.infinityChartRestriction a = W.chartOverlapEquiv
      (algebraMap W.infinityChart.ChartRing W.infinityChart.ChartOverlap a) := (rfl)

@[simp]
theorem infinityChartRestriction_chartX :
    W.infinityChartRestriction W.infinityChart.chartX = W.overlapInvX := by
  rw [infinityChartRestriction_apply]
  exact W.chartOverlapEquiv_overlapX

@[simp]
theorem infinityChartRestriction_chartY :
    W.infinityChartRestriction W.infinityChart.chartY = W.overlapInvX ^ (g + 1) * W.overlapY := by
  rw [infinityChartRestriction_apply]
  exact W.chartOverlapEquiv_overlapY

/-- Via `infinityChartRestriction`, the overlap ring is the localization of the
infinity chart ring away from its first coordinate `x' = 1/x`. -/
theorem isLocalization_away_infinityChartRestriction :
    letI := W.infinityChartRestriction.toRingHom.toAlgebra
    IsLocalization.Away W.infinityChart.chartX W.ChartOverlap := by
  -- The transported algebra map is the composite defining infinityChartRestriction.
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers W.infinityChart.chartX) W.chartOverlapEquiv.toRingEquiv).mp inferInstance

end TauCeti.HyperellipticCurve.Model
