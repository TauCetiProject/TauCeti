/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.TensorPower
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

* `TauCeti.IsRationalRep.comodule_symmetricPower`: the comodule of `Symᵈ ρ` is the symmetric
  tensor power of the comodule of `ρ`.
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

/-- **The comodule of a symmetric power of a rational representation** is the symmetric tensor power
(`TauCeti.Comodule.symmetricTensorPower`) of its comodule. -/
theorem comodule_symmetricPower (hρ : IsRationalRep ρ) (d : ℕ) :
    (hρ.symmetricPower d).comodule =
      (letI := hρ.comodule
       Comodule.symmetricTensorPower ℂ (coordinateHopfAlgebra ℂ n) W d) := by
  let _ := hρ.comodule
  let _ := Comodule.symmetricTensorPower ℂ (coordinateHopfAlgebra ℂ n) W d
  let _ := Comodule.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
  refine ((hρ.symmetricPower d).eq_comodule (Comodule.symmetricTensorPower _ _ W d) fun g ↦
    LinearMap.ext fun x ↦ SymmetricPower.toSymmetricAlgebra_injective d ?_).symm
  rw [← Comodule.Hom.symmetricTensorPowerToSymmetricAlgebra_apply (H := coordinateHopfAlgebra ℂ n),
    Comodule.Hom.map_basePointsRepresentation,
    Comodule.Hom.symmetricTensorPowerToSymmetricAlgebra_apply,
    ← ComoduleAlgebra.symmetricAlgebra_toComodule,
    ComoduleAlgebra.basePointsRepresentation_symmetricAlgebra,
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
  let _ := Comodule.symmetricTensorPower ℂ (coordinateHopfAlgebra ℂ n) W d
  let _ := Comodule.symmetricAlgebra ℂ (coordinateHopfAlgebra ℂ n) W
  refine LinearMap.ext fun x ↦ SymmetricPower.toSymmetricAlgebra_injective d ?_
  rw [SymmetricPower.toSymmetricAlgebra_differential, differential_apply,
    hρ.comodule_symmetricPower d,
    ← Comodule.Hom.symmetricTensorPowerToSymmetricAlgebra_apply (H := coordinateHopfAlgebra ℂ n),
    Comodule.Hom.map_differential, Comodule.Hom.symmetricTensorPowerToSymmetricAlgebra_apply,
    ← ComoduleAlgebra.symmetricAlgebra_toComodule, ComoduleAlgebra.differential_symmetricAlgebra,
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
