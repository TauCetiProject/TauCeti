/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The universal elliptic Weierstrass curve over algebras over a ring

Let `R` be a commutative ring. The universal elliptic Weierstrass curve over `R`-algebras is the
base change `WeierstrassCurve.Universal.ellipticCurveOver R` of `Universal.ellipticCurve` to
`R[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]`, which is written `R ⊗[ℤ] Universal.EllipticRing` here. Homomorphisms
of `R`-algebras out of this ring correspond exactly to elliptic Weierstrass curves: the curve `W`
over an `R`-algebra `S` corresponds to the evaluation `W.evalElliptic R`, which substitutes the
coefficients of `W`.

## Main definitions

* `WeierstrassCurve.Universal.ellipticCurveOver R`: the universal elliptic Weierstrass curve over
  `R`-algebras.
* `WeierstrassCurve.evalElliptic`: the value of a function at an elliptic Weierstrass curve.

## Main results

* `WeierstrassCurve.map_evalElliptic_ellipticCurveOver` and
  `WeierstrassCurve.evalElliptic_map_ellipticCurveOver`: the universal property of the curve.
* `WeierstrassCurve.Universal.noZeroDivisors_tensorProduct_ellipticRing`: the ring
  `R[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` has no zero divisors if `R` has none.
* `WeierstrassCurve.exists_isElliptic_j_eq_algebraMap_X`: there is an elliptic Weierstrass curve
  over `R[X][1 / (X(X - 1728))]` with `j`-invariant `X`.
-/

public section

noncomputable section

open Polynomial TensorProduct

universe u v

namespace WeierstrassCurve

/-- The `ℤ`-algebra structure on `ℤ[a₁, ⋯, a₆][Δ⁻¹]` used in `R ⊗[ℤ] EllipticRing` is the canonical
one of a ring. With the structure which `Localization` carries, instance search finds no ring
structure on `R ⊗[ℤ] EllipticRing`, so open the namespace `WeierstrassCurve.Universal` to work with
this ring. The instance is scoped because `EllipticRing` is an abbreviation for a `Localization`. -/
scoped instance (priority := high) Universal.instAlgebraIntEllipticRing : Algebra ℤ EllipticRing :=
  Ring.toIntAlgebra _

open Universal

variable (R : Type u) [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  (W : WeierstrassCurve S) [W.IsElliptic]

/-- The **universal elliptic Weierstrass curve over `R`-algebras**: the base change of
`Universal.ellipticCurve` to `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹]`. Every elliptic Weierstrass curve over an
`R`-algebra is its base change along exactly one homomorphism of `R`-algebras, the evaluation
homomorphism `evalElliptic` (`map_evalElliptic_ellipticCurveOver`,
`evalElliptic_map_ellipticCurveOver`). -/
def Universal.ellipticCurveOver : WeierstrassCurve (R ⊗[ℤ] EllipticRing) :=
  ellipticCurve.map (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom

/-- The universal curve over `R` is the base change of the universal curve over `ℤ`. -/
theorem Universal.ellipticCurveOver_def : ellipticCurveOver R =
    ellipticCurve.map
      (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom :=
  (rfl)

instance Universal.isElliptic_ellipticCurveOver : (ellipticCurveOver R).IsElliptic := by
  rw [ellipticCurveOver_def]
  infer_instance

/-- The `j`-invariant of the universal curve over `R` is that of the universal curve over `ℤ`. -/
-- Not `@[simp]`: `(ellipticCurveOver R).j` is the simp normal form, on which `evalElliptic_j` and
-- `evalElliptic_aeval_j` are stated.
theorem Universal.ellipticCurveOver_j : (ellipticCurveOver R).j = 1 ⊗ₜ ellipticCurve.j := by
  simp [ellipticCurveOver_def]

/-- The homomorphism classifying the universal curve over `R` is the inclusion of
`ℤ[a₁, ⋯, a₆][Δ⁻¹]` in `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹]`. -/
@[simp]
theorem Universal.specializeElliptic_ellipticCurveOver : (ellipticCurveOver R).specializeElliptic =
    (Algebra.TensorProduct.includeRight : _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom := by
  simp only [ellipticCurveOver_def, specializeElliptic_map_ellipticCurve]

/-- **Evaluation at an elliptic Weierstrass curve** `W` over an `R`-algebra `S`: the homomorphism of
`R`-algebras `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹] → S` substituting the coefficients of `W`. -/
def evalElliptic : R ⊗[ℤ] EllipticRing →ₐ[R] S :=
  Algebra.TensorProduct.lift (Algebra.ofId R S) W.specializeElliptic.toIntAlgHom
    fun _ _ ↦ .all _ _

@[simp]
theorem evalElliptic_tmul (r : R) (f : EllipticRing) :
    W.evalElliptic R (r ⊗ₜ f) = r • W.specializeElliptic f := by
  simp [evalElliptic, Algebra.smul_def, Algebra.ofId_apply]

/-- Every elliptic Weierstrass curve over an `R`-algebra is a base change of the universal one. -/
@[simp]
theorem map_evalElliptic_ellipticCurveOver :
    (ellipticCurveOver R).map (W.evalElliptic R : _ →+* S) = W := by
  rw [ellipticCurveOver_def, map_map]
  conv_rhs => rw [← W.map_specializeElliptic]
  congr 1
  ext
  simp

/-- The value at `W` of the `j`-invariant of the universal curve is the `j`-invariant of `W`. -/
@[simp]
theorem evalElliptic_j : W.evalElliptic R (ellipticCurveOver R).j = W.j := by
  simp only [← AlgHom.coe_toRingHom, ← map_j, map_evalElliptic_ellipticCurveOver]

/-- The value at `W` of a polynomial in the `j`-invariant. -/
@[simp]
theorem evalElliptic_aeval_j (p : R[X]) :
    W.evalElliptic R (aeval (ellipticCurveOver R).j p) = aeval W.j p := by
  rw [← aeval_algHom_apply, evalElliptic_j]

/-- Evaluation is compatible with homomorphisms of `R`-algebras. -/
@[simp]
theorem evalElliptic_map {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T)
    (x : R ⊗[ℤ] EllipticRing) :
    (W.map (φ : S →+* T)).evalElliptic R x = φ (W.evalElliptic R x) := by
  induction x with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul r f => simp [specializeElliptic_map]

/-- A homomorphism `φ` of `R`-algebras out of `R ⊗ ℤ[a₁, ⋯, a₆][Δ⁻¹]` is evaluation at the curve
`(ellipticCurveOver R).map φ` which it produces from the universal curve. -/
@[simp]
theorem evalElliptic_map_ellipticCurveOver (φ : R ⊗[ℤ] EllipticRing →ₐ[R] S) :
    ((ellipticCurveOver R).map (φ : _ →+* S)).evalElliptic R = φ := by
  ext f
  simp [ellipticCurveOver_def, map_map]

/-- Evaluation at the universal curve is the identity. -/
@[simp]
theorem evalElliptic_ellipticCurveOver :
    (ellipticCurveOver R).evalElliptic R = .id R (R ⊗[ℤ] EllipticRing) := by
  ext f
  simp

/-- If `R` has no zero divisors, then neither does `R[a₁, ⋯, a₆][Δ⁻¹]`. -/
instance Universal.noZeroDivisors_tensorProduct_ellipticRing [NoZeroDivisors R] :
    NoZeroDivisors (R ⊗[ℤ] EllipticRing) := by
  have : NoZeroDivisors (R ⊗[ℤ] MvPolynomial Coeff ℤ) :=
    (MvPolynomial.algebraTensorAlgEquiv ℤ R).toMulEquiv.noZeroDivisors
  exact (IsLocalization.Away.tensorProductEquivTMulRight ℤ R curve.Δ
    EllipticRing).toMulEquiv.noZeroDivisors

/-- There is an elliptic Weierstrass curve with `j`-invariant `X` over the localization `S` of
`R[X]` in which `X(X - 1728)` is inverted. -/
theorem exists_isElliptic_j_eq_algebraMap_X (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R[X] S] [IsLocalization.Away (X * (X - C 1728) : R[X]) S] :
    ∃ (E : WeierstrassCurve S) (_ : E.IsElliptic), E.j = algebraMap R[X] S X := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := S) (X * (X - C 1728) : R[X])
  rw [map_mul, map_sub, map_ofNat C, map_ofNat, IsUnit.mul_iff] at h
  have := Fact.mk h.1
  have := Fact.mk h.2
  exact ⟨ofJNe0Or1728 _, inferInstance, ofJNe0Or1728_j _⟩

end WeierstrassCurve
