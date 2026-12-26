/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom

/-!
# The centre of `SLₙ` on polynomial functions, and of `SL₂` on binary forms

A point of `SLₙ` acts on the polynomial functions on the standard representation by the inverse
matrix. So the scalar matrix of a root of unity `ζ` acts on the homogeneous polynomials of degree
`d` by `ζ⁻¹ ^ d`. For `SL₂` and `ζ = -1` this is the action of the central involution on the binary
forms of degree `d`: it is multiplication by `(-1) ^ d`. Its trace is `(-1) ^ d * (d + 1)`, which is
the quantum integer `[d + 1]` for `[2] = -2`.

All statements hold over every commutative ring.

## Main declarations

* `TauCeti.SpecialLinear.endOfPoint_rootsOfUnityScalarPoints_tmul_of_isHomogeneous`: the action of
  the scalar matrix of a root of unity on homogeneous polynomials.
* `TauCeti.SpecialLinear.centralInvolution_hom_app_binaryForms`: the central involution on binary
  forms.
* `TauCeti.SpecialLinear.trace_centralInvolution_binaryForms`: its trace.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

/-- **The scalar matrix of a root of unity `ζ` acts on homogeneous polynomials of degree `d` by
`ζ⁻¹ ^ d`**, for the action of `SLₙ` on the polynomial functions on the standard representation. -/
theorem endOfPoint_rootsOfUnityScalarPoints_tmul_of_isHomogeneous {R : Type u} [CommRing R] (n : ℕ)
    {A : Type*} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) {d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) :
    letI := polynomialComodule R n
    Comodule.endOfPoint (MvPolynomial (Fin n) R) (rootsOfUnityScalarPoints n f).ofConv (1 ⊗ₜ p) =
      ((((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f)⁻¹ : Aˣ) : A) ^ d) ⊗ₜ p := by
  refine (MvPolynomial.algebraTensorAlgEquiv R A).injective ?_
  rw [algebraTensorAlgEquiv_endOfPoint_polynomialComodule, pointsMulEquiv_rootsOfUnityScalarPoints,
    ← map_inv, coe_rootsOfUnityScalarSL, MvPolynomial.algebraTensorAlgEquiv_tmul]
  -- The substitution multiplies every variable by the inverse root of unity.
  have h : (fun i ↦ ∑ j, MvPolynomial.C (Matrix.scalar (Fin n)
      (((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f)⁻¹ : Aˣ) : A) i j) *
        MvPolynomial.X j) =
      (((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f)⁻¹ : Aˣ) : A) •
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) A) := by
    funext i
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, MvPolynomial.smul_eq_C_mul, apply_ite]
  rw [← MvPolynomial.aeval_map_algebraMap A]
  refine (congrArg (MvPolynomial.aeval · _) h).trans ?_
  rw [(hp.map (algebraMap R A)).aeval_smul, MvPolynomial.aeval_X_left_apply]

variable (R : Type u) [CommRing R]

attribute [local instance] polynomialComodule in
/-- **The central involution of `SL₂` acts on the binary forms of degree `d` by `(-1)ᵈ`.** -/
theorem centralInvolution_hom_app_binaryForms (d : ℕ) :
    (centralInvolution R).hom.app (FGComoduleCat.of (binaryForms R d)) =
      ((-1 : R) ^ d) • 𝟙 (FGComoduleCat.of (binaryForms R d) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  rw [centralInvolution_hom_app_apply, FGComoduleCat.smul_apply]
  refine Eq.trans ?_ (congrArg ((-1 : R) ^ d • ·)
    (ConcreteCategory.id_apply (X := FGComoduleCat.of (binaryForms R d)) p).symm)
  refine Subtype.ext ((Subcomodule.coe_basePointsRepresentation _ _ p).trans ?_)
  rw [Comodule.basePointsRepresentation_apply, negOnePoint_def,
    endOfPoint_rootsOfUnityScalarPoints_tmul_of_isHomogeneous 2 _
      (mem_binaryForms.mp p.property), MulEquiv.apply_symm_apply, TensorProduct.lid_tmul]
  simp

/-- **The trace of the central involution on the binary forms of degree `d`** is the quantum integer
`[d + 1]` for `[2] = -2`, that is `(-1) ^ d * (d + 1)`. -/
theorem trace_centralInvolution_binaryForms (d : ℕ) :
    LinearMap.trace R (binaryForms R d)
      ((centralInvolution R).hom.app (FGComoduleCat.of (binaryForms R d))).hom.toLinearMap =
        qInt R (-2) (d + 1) := by
  nontriviality R
  have h : ((centralInvolution R).hom.app
      (FGComoduleCat.of (binaryForms R d))).hom.toLinearMap = ((-1 : R) ^ d) • LinearMap.id := by
    rw [centralInvolution_hom_app_binaryForms, FGComoduleCat.hom_smul,
      ComoduleCat.toLinearMap_smul, FGComoduleCat.toLinearMap_id]
  rw [h, map_smul, LinearMap.trace_id, finrank_binaryForms, qInt_neg_two_left, smul_eq_mul,
    pow_add (-1 : R) d 2, neg_one_sq, mul_one]

end TauCeti.SpecialLinear
