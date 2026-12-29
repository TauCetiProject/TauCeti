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

/-!
# The `j`-invariant and base change of the universal elliptic Weierstrass curve over a ring

Let `R` be a commutative ring. The universal elliptic Weierstrass curve over `R`-algebras is
`WeierstrassCurve.Universal.ellipticCurveOver R`, over the ring `Universal.EllipticRingOver R`,
which is `R[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]`. An elliptic Weierstrass curve `W` over an `R`-algebra
corresponds to its classifying homomorphism `W.specializeEllipticOver R`. This file computes the
classifying homomorphism on polynomials in the `j`-invariant, and identifies
`Universal.EllipticRingOver R` with the base change to `R` of the ring `Universal.EllipticRing`,
which is `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]`.

## Main definitions

* `WeierstrassCurve.Universal.tensorEllipticRingEquiv R`: the isomorphism of
  `R ⊗[ℤ] EllipticRing` with `EllipticRingOver R`.

## Main results

* `WeierstrassCurve.specializeEllipticOver_aeval_j`: the classifying homomorphism of `W` sends a
  polynomial in the universal `j`-invariant to its value at the `j`-invariant of `W`.
* `WeierstrassCurve.specializeEllipticOver_tensorEllipticRingEquiv_tmul`: the classifying
  homomorphism over `R`, in terms of the one over `ℤ`.
* `TauCeti.WeierstrassCurve.exists_isElliptic_j_eq_algebraMap_X`: there is an elliptic Weierstrass
  curve over `R[X][1 / (X(X - 1728))]` with `j`-invariant `X`.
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

/-- The classifying homomorphism of `W` sends the `j`-invariant of the universal curve to that of
`W`. -/
@[simp]
theorem specializeEllipticOver_j : W.specializeEllipticOver R (ellipticCurveOver R).j = W.j := by
  simp only [← AlgHom.coe_toRingHom, ← map_j, map_specializeEllipticOver]

/-- The classifying homomorphism of `W` sends a polynomial in the `j`-invariant of the universal
curve to its value at the `j`-invariant of `W`. -/
@[simp]
theorem specializeEllipticOver_aeval_j (p : R[X]) :
    W.specializeEllipticOver R (aeval (ellipticCurveOver R).j p) = aeval W.j p := by
  rw [← aeval_algHom_apply, specializeEllipticOver_j]

/-- The base change to `R` of the universal ring `ℤ[a₁, ⋯, a₆][Δ⁻¹]` for elliptic Weierstrass curves
is the universal `R`-algebra `R[a₁, ⋯, a₆][Δ⁻¹]`. -/
def Universal.tensorEllipticRingEquiv : R ⊗[ℤ] EllipticRing ≃ₐ[R] EllipticRingOver R :=
  .ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId R _)
      { (ellipticCurveOver R).specializeElliptic with
        commutes' := RingHom.congr_fun (RingHom.ext_int (RingHom.comp _ _) _) }
      fun _ _ ↦ .all _ _)
    ((ellipticCurve.map (Algebra.TensorProduct.includeRight :
      _ →ₐ[ℤ] R ⊗[ℤ] EllipticRing).toRingHom).specializeEllipticOver R)
    (by ext i; cases i <;> simp)
    (by
      refine Algebra.TensorProduct.ext (by ext) (AlgHom.toRingHom_injective ?_)
      ext i
      cases i <;> simp)

@[simp]
theorem Universal.tensorEllipticRingEquiv_tmul (r : R) (f : EllipticRing) :
    tensorEllipticRingEquiv R (r ⊗ₜ f) = r • (ellipticCurveOver R).specializeElliptic f := by
  simp [tensorEllipticRingEquiv, Algebra.smul_def, Algebra.ofId_apply]

/-- The `j`-invariant of the universal curve over `R` is that of the universal curve over `ℤ`. -/
theorem Universal.tensorEllipticRingEquiv_one_tmul_j :
    tensorEllipticRingEquiv R (1 ⊗ₜ ellipticCurve.j) = (ellipticCurveOver R).j := by
  rw [tensorEllipticRingEquiv_tmul, one_smul, ← map_j]
  simp only [map_specializeElliptic]

/-- The classifying homomorphism of `W` over `R` is the `R`-linear extension of the classifying
homomorphism over `ℤ`. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side with `tensorEllipticRingEquiv_tmul`.
theorem specializeEllipticOver_tensorEllipticRingEquiv_tmul (r : R) (f : EllipticRing) :
    W.specializeEllipticOver R (tensorEllipticRingEquiv R (r ⊗ₜ f)) =
      r • W.specializeElliptic f := by
  have h := specializeElliptic_map (ellipticCurveOver R) (W.specializeEllipticOver R : _ →+* S)
  simp only [map_specializeEllipticOver] at h
  rw [tensorEllipticRingEquiv_tmul, map_smul, h, RingHom.comp_apply, AlgHom.coe_toRingHom]

end WeierstrassCurve

namespace TauCeti.WeierstrassCurve

open _root_.WeierstrassCurve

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

end TauCeti.WeierstrassCurve
