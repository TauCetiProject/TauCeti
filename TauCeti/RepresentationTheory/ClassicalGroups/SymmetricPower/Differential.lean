/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.LinearAlgebra.SymmetricPower.Derivation
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RingTheory.MvPolynomial.PolynomialOperator
import TauCeti.Algebra.AlgebraicGroup.Representation.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SymmetricAlgebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PolynomialOperator

/-!
# The differential of a symmetric power

Let `ρ` be a rational representation of `GLₙ(ℂ)` on `W`. The differential of `Symᵈ ρ` is the
symmetric power `SymmetricPower.differential` of the differential of `ρ`: a matrix `X` acts on
`Symᵈ W` by the Leibniz rule,

`d(Symᵈ ρ)(X) (v₁ ⋯ v_d) = ∑ⱼ v₁ ⋯ (dρ(X) vⱼ) ⋯ v_d`.

The proof identifies the comodule of `Symᵈ ρ` with the symmetric power of the comodule of `ρ`.

For the standard representation, `Symᵈ(ℂⁿ)` is modelled by the forms of degree `d` in `n` variables
(`TauCeti.symPowerRepEquivPolynomialRep`), and there the matrix unit `Eᵢⱼ` acts by `X i ∂ⱼ`
(`TauCeti.polynomialOperator`).

## Main results

* `TauCeti.IsRationalRep.comodule_symmetricPower`: the comodule of `Symᵈ ρ` is the symmetric power
  of the comodule of `ρ`.
* `TauCeti.IsRationalRep.differential_symmetricPower`: the differential of `Symᵈ ρ` is the
  symmetric power of the differential of `ρ`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential`: a matrix `X` acts on the forms of degree
  `d` through the differential of `Symᵈ(ℂⁿ)` by `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential_single`: the matrix unit `Eᵢⱼ` acts by
  `X i ∂ⱼ`.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsRationalRep

open GeneralLinear

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- The inclusion of `Symᵈ W` in the symmetric algebra of a comodule `W` over `O(GLₙ)`, as a
comodule morphism. -/
private noncomputable def toSymmetricAlgebraHom (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Comodule ℂ (coordinateHopfAlgebra ℂ n) W] (d : ℕ) :
    letI := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
    letI := Comodule.Transport (R := ℂ) (C := coordinateHopfAlgebra ℂ n)
      (SymmetricPower.equivHomogeneous (R := ℂ) (M := W) d).symm
    letI := ComoduleAlgebra.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
    Comodule.Hom ℂ (coordinateHopfAlgebra ℂ n) (Sym[ℂ]^d W) (SymmetricAlgebra ℂ W) :=
  letI := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
  letI := Comodule.Transport (R := ℂ) (C := coordinateHopfAlgebra ℂ n)
    (SymmetricPower.equivHomogeneous (R := ℂ) (M := W) d).symm
  letI := ComoduleAlgebra.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
  { toLinearMap := SymmetricPower.toSymmetricAlgebra ℂ W d
    map_coact := LinearMap.ext fun x ↦ by
      have h : SymmetricPower.toSymmetricAlgebra ℂ W d ∘ₗ
          (SymmetricPower.equivHomogeneous d).symm.toLinearMap =
            (SymmetricAlgebra.homogeneousSubmodule ℂ W d).subtype :=
        LinearMap.ext fun y ↦ by simp [← SymmetricPower.coe_equivHomogeneous_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.transport_coact_apply,
        TensorProduct.map_map, h, LinearMap.comp_id, ← LinearMap.rTensor_def,
        Comodule.symmetricPower_coact, Comodule.subtype_rTensor_symmetricPowerCoact,
        ComoduleAlgebra.symmetricAlgebra_coact, LinearEquiv.symm_symm,
        SymmetricPower.coe_equivHomogeneous_apply, AlgHom.toLinearMap_apply] }

private theorem toSymmetricAlgebraHom_apply [Comodule ℂ (coordinateHopfAlgebra ℂ n) W] (d : ℕ)
    (x : Sym[ℂ]^d W) :
    letI := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
    letI := Comodule.Transport (R := ℂ) (C := coordinateHopfAlgebra ℂ n)
      (SymmetricPower.equivHomogeneous (R := ℂ) (M := W) d).symm
    letI := ComoduleAlgebra.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
    toSymmetricAlgebraHom (n := n) W d x = SymmetricPower.toSymmetricAlgebra ℂ W d x :=
  rfl

/-- **The comodule of a symmetric power of a rational representation** is the symmetric power
(`TauCeti.Comodule.symmetricPower`) of its comodule, carried from the homogeneous elements of
degree `d` of the symmetric algebra to `Symᵈ W` by `SymmetricPower.equivHomogeneous`. -/
theorem comodule_symmetricPower (hρ : IsRationalRep ρ) (d : ℕ) :
    (hρ.symmetricPower d).comodule =
      (letI := hρ.comodule; letI := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
        Comodule.Transport (SymmetricPower.equivHomogeneous d).symm) := by
  let _ := hρ.comodule
  let _ := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
  let _ := ComoduleAlgebra.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
  refine ((hρ.symmetricPower d).eq_comodule (Comodule.Transport _) fun g ↦
    LinearMap.ext fun x ↦ SymmetricPower.toSymmetricAlgebra_injective d ?_).symm
  let _ := Comodule.Transport (R := ℂ) (C := coordinateHopfAlgebra ℂ n)
    (SymmetricPower.equivHomogeneous (R := ℂ) (M := W) d).symm
  rw [← toSymmetricAlgebraHom_apply (n := n), Comodule.Hom.map_basePointsRepresentation,
    toSymmetricAlgebraHom_apply, ComoduleAlgebra.basePointsRepresentation_symmetricAlgebra,
    basePointsRepresentation_comodule, Representation.symmetricPower_apply,
    SymmetricPower.toSymmetricAlgebra_map, AlgHom.toLinearMap_apply]

/-- **The differential of a symmetric power of a rational representation** is the symmetric power
of its differential: `d(Symᵈ ρ)(X)` sends `v₁ ⋯ v_d` to `∑ⱼ v₁ ⋯ (dρ(X) vⱼ) ⋯ v_d`
(`SymmetricPower.differential_tprod`). -/
theorem differential_symmetricPower (hρ : IsRationalRep ρ) (d : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (hρ.symmetricPower d).differential X =
      SymmetricPower.differential ℂ W d (hρ.differential X) := by
  let _ := hρ.comodule
  let _ := Comodule.symmetricPower ℂ (coordinateHopfAlgebra ℂ n) W d
  let _ := ComoduleAlgebra.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
  let _ := Comodule.Transport (R := ℂ) (C := coordinateHopfAlgebra ℂ n)
    (SymmetricPower.equivHomogeneous (R := ℂ) (M := W) d).symm
  refine LinearMap.ext fun x ↦ SymmetricPower.toSymmetricAlgebra_injective d ?_
  rw [SymmetricPower.toSymmetricAlgebra_differential, differential_apply,
    hρ.comodule_symmetricPower d, ← toSymmetricAlgebraHom_apply (n := n),
    Comodule.Hom.map_differential,
    toSymmetricAlgebraHom_apply, ComoduleAlgebra.differential_symmetricAlgebra,
    ← hρ.differential_apply, Derivation.coeFn_coe]

end IsRationalRep

variable {n d : ℕ}

/-- **The differential of `Symᵈ(ℂⁿ)` on forms**: in the polynomial model, a matrix `X` acts through
the differential of the `d`-th symmetric power of the standard representation by the derivation
`∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`. -/
theorem coe_symPowerRepEquivPolynomialRep_differential (h : IsRationalRep (symPowerRep ℂ n d))
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential X x) : MvPolynomial (Fin n) ℂ) =
      ∑ i, ∑ j, X i j •
        polynomialOperator ℂ i j
          (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  rw [coe_symPowerRepEquivPolynomialRep_apply, coe_symPowerRepEquivPolynomialRep_apply,
    (isPolynomialRep_stdRep n).isRationalRep.differential_symmetricPower d X,
    SymmetricPower.toSymmetricAlgebra_differential,
    SymmetricAlgebra.equivMvPolynomial_derivationOfEnd, IsRationalRep.differential_stdRep,
    LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]

/-- **The matrix unit `Eᵢⱼ` acts on forms by `X i ∂ⱼ`** through the differential of the `d`-th
symmetric power of the standard representation. -/
@[simp]
theorem coe_symPowerRepEquivPolynomialRep_differential_single
    (h : IsRationalRep (symPowerRep ℂ n d)) (i j : Fin n) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential (Matrix.single i j 1) x) :
        MvPolynomial (Fin n) ℂ) =
      polynomialOperator ℂ i j
        (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  rw [coe_symPowerRepEquivPolynomialRep_differential, Finset.sum_eq_single i,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_col_ne _ _ hk.symm]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_row_ne hk.symm]
  · simp

end TauCeti
