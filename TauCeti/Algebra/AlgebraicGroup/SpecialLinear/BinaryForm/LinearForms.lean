/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic

/-!
# The standard representation of `SL₂` and the linear forms

The determinant form `ω(v, w) = v₀ w₁ - v₁ w₀` is invariant under `SL₂`, so `v ↦ ω(v, ·)` is a
morphism from the standard representation to the linear forms on it. It sends `v` to
`v₀ X₁ - v₁ X₀`, where `X₀` and `X₁` are the coordinate functions. This file proves that it is an
isomorphism from the standard representation of `SL₂` to the binary forms of degree one, over every
commutative ring.

The polynomials `R[x, y]` carry the contragredient action, so without the determinant form the
linear forms are only the dual of the standard representation.

## Main definitions

* `TauCeti.SpecialLinear.standardToLinearForms`: the morphism `v ↦ v₀ X₁ - v₁ X₀`.
* `TauCeti.SpecialLinear.standardIsoLinearForms`: the isomorphism in the category of finitely
  generated representations.

## Main results

* `TauCeti.SpecialLinear.standardToLinearForms_bijective`: the morphism is bijective.
-/

public section

open CategoryTheory
open scoped TensorProduct
open MvPolynomial (X)

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule polynomialComodule

variable (R : Type u) [CommRing R]

/-- The matrix coordinates on `SL₂`. -/
private noncomputable abbrev coeffMat (i j : Fin 2) : coordinateHopfAlgebra R 2 :=
  Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) i j

/-- The morphism `v ↦ v₀ X₁ - v₁ X₀` to all polynomials. -/
private noncomputable def standardToPolynomial :
    Comodule.Hom R (coordinateHopfAlgebra R 2) (Fin 2 → R) (MvPolynomial (Fin 2) R) where
  toLinearMap := (LinearMap.proj 0).smulRight (X 1) - (LinearMap.proj 1).smulRight (X 0)
  map_coact := by
    refine (Pi.basisFun R (Fin 2)).ext fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      Comodule.coact_basis_eq_sum_coefficientMatrix, Fin.sum_univ_two, map_add]
    have hc (i j : Fin 2) : Comodule.matrixCoefficient (C := coordinateHopfAlgebra R 2)
        ((Pi.basisFun R (Fin 2)).coord i) (Pi.single j (1 : R)) = coeffMat R i j := by
      rw [coeffMat, Comodule.coefficientMatrix_apply, Pi.basisFun_apply]
    fin_cases j
    · have h : (X 1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] coeffMat R 0 0 +
          (-X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] coeffMat R 1 0 =
            X 0 ⊗ₜ[R] HopfAlgebra.antipode R (coeffMat R 1 0) +
              X 1 ⊗ₜ[R] HopfAlgebra.antipode R (coeffMat R 1 1) := by
        rw [antipode_coefficientMatrix_one_zero, antipode_coefficientMatrix_one_one,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg, add_comm]
      simpa [Comodule.polynomial_coact_apply, Comodule.polynomialCoact_X, Fin.sum_univ_two, hc]
        using h
    · have h : (X 1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] coeffMat R 0 1 +
          (-X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] coeffMat R 1 1 =
            -((X 1 : MvPolynomial (Fin 2) R) ⊗ₜ[R] HopfAlgebra.antipode R (coeffMat R 0 1)) +
              -((X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] HopfAlgebra.antipode R (coeffMat R 0 0)) := by
        rw [antipode_coefficientMatrix_zero_zero, antipode_coefficientMatrix_zero_one,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
      simpa [Comodule.polynomial_coact_apply, Comodule.polynomialCoact_X, Fin.sum_univ_two, hc]
        using h

private theorem standardToPolynomial_apply (v : Fin 2 → R) :
    standardToPolynomial R v = v 0 • X 1 - v 1 • X 0 := (rfl)

/-- **The standard representation of `SL₂` maps to the linear forms** by `v ↦ v₀ X₁ - v₁ X₀`, the
determinant form with first argument `v`. -/
noncomputable def standardToLinearForms :
    Comodule.Hom R (coordinateHopfAlgebra R 2) (Fin 2 → R) (binaryForms R 1) :=
  (standardToPolynomial R).codRestrictOfInjective (Subcomodule.subtype _)
    (Subcomodule.subtype_injective _) fun v ↦ LinearMap.mem_range.mpr
      ⟨⟨v 0 • X 1 - v 1 • X 0, mem_binaryForms.mpr <|
        (MvPolynomial.homogeneousSubmodule (Fin 2) R 1).sub_mem
          (Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X R 1))
          (Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X R 0))⟩,
        Subcomodule.subtype_apply _ _⟩

variable {R}

@[simp]
theorem coe_standardToLinearForms (v : Fin 2 → R) :
    (standardToLinearForms R v : MvPolynomial (Fin 2) R) = v 0 • X 1 - v 1 • X 0 := by
  rw [← Subcomodule.subtype_apply, standardToLinearForms,
    Comodule.Hom.codRestrictOfInjective_comp_apply, standardToPolynomial_apply]

variable (R) in
/-- **The standard representation of `SL₂` is isomorphic to the linear forms**, over every
commutative ring. -/
theorem standardToLinearForms_bijective : Function.Bijective (standardToLinearForms R) := by
  have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    simp [Finsupp.single_left_inj]
  constructor
  · intro v w h
    have h' : v 0 • (X 1 : MvPolynomial (Fin 2) R) - v 1 • X 0 = w 0 • X 1 - w 1 • X 0 := by
      rw [← coe_standardToLinearForms, ← coe_standardToLinearForms, h]
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 1)) h'
    have h1 := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 1)) h'
    ext i
    fin_cases i
    · simpa [MvPolynomial.coeff_X, h01, h01.symm] using h0
    · simpa [MvPolynomial.coeff_X, h01, h01.symm] using h1
  · intro f
    refine ⟨![(f : MvPolynomial (Fin 2) R).coeff (Finsupp.single 1 1),
      -(f : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1)], Subtype.ext ?_⟩
    rw [coe_standardToLinearForms]
    ext m
    by_cases hm : (f : MvPolynomial (Fin 2) R).coeff m = 0
    · rw [hm]
      by_cases h0 : m = Finsupp.single 0 1
      · subst h0
        simp [MvPolynomial.coeff_X, h01, hm]
      by_cases h1 : m = Finsupp.single 1 1
      · subst h1
        simp [MvPolynomial.coeff_X, h01.symm, hm]
      simp [MvPolynomial.coeff_X, h0, h1]
    · have hdeg : m 0 + m 1 = 1 := by
        have := mem_binaryForms.mp f.property hm
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
      obtain rfl | rfl : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
        rcases Nat.eq_zero_or_pos (m 0) with h | h
        · right
          ext i
          fin_cases i <;> simp <;> omega
        · left
          ext i
          fin_cases i <;> simp <;> omega
      · simp [MvPolynomial.coeff_X, h01]
      · simp [MvPolynomial.coeff_X, h01.symm]

instance instFiniteBinaryFormsOne : Module.Finite R (binaryForms R 1) :=
  .of_surjective (standardToLinearForms R).toLinearMap (standardToLinearForms_bijective R).2

variable (R) in
/-- The isomorphism `v ↦ v₀ X₁ - v₁ X₀` from the standard representation of `SL₂` to the linear
forms, in the category of finitely generated representations. -/
noncomputable def standardIsoLinearForms :
    (FGComoduleCat.of (Fin 2 → R) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) ≅
      FGComoduleCat.of (binaryForms R 1) :=
  FGComoduleCat.isoOfLinearEquiv
    (LinearEquiv.ofBijective (standardToLinearForms R).toLinearMap
      (standardToLinearForms_bijective R)) (standardToLinearForms R).map_coact

@[simp]
theorem coe_standardIsoLinearForms_hom_apply (v : Fin 2 → R) :
    (((standardIsoLinearForms R).hom v : binaryForms R 1) : MvPolynomial (Fin 2) R) =
      v 0 • X 1 - v 1 • X 0 :=
  coe_standardToLinearForms v

end TauCeti.SpecialLinear
