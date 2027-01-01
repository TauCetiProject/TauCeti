/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing.Basic

import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# The localized Serre presentation

The quantum factorials at each simple-root parameter are units in the Serre coefficient
ring. The divided-power Serre relations therefore define a quotient over this ring.
Scalar extension along evaluation at a generic parameter identifies this quotient with
the field-valued Serre presentation, generator for generator.
The generator-membership and spanning lemmas are
`SerrePresentation.generator_mem_gradedPiece` and `SerrePresentation.iSup_gradedPiece`
with the localized power coefficients.

The relations use the divided-power convention of G. Lusztig, *Introduction to Quantum
Groups*, §3.1.
-/

public section

noncomputable section

open scoped TensorProduct Ring

namespace TauCeti.SerreCoefficientRing

open QuantizedEnvelopingAlgebra

local notation "Rₛ" => SerreCoefficientRing

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)

/-- The reciprocal Laurent quantum factorials at the simple-root parameter. -/
abbrev serreCoefficients (i : I) (n : ℕ) : Rₛ :=
  (laurentEval (parameter ^ D.symmetrizer i) (laurentQuantumFactorial n))⁻¹ʳ

/-- The divided-power Serre polynomial with coefficients in the localized parameter ring. -/
abbrev serreSum {A : Type*} [Semiring A] [Algebra Rₛ A] (x : I → A) (i j : I) : A :=
  serreSumWithCoefficients D (serreCoefficients D i) x i j

/-- The quotient of the localized free algebra by the divided-power Serre relations. -/
abbrev HalfSerre := SerrePresentation.HalfSerre D (serreCoefficients D)

/-- The simple generators of the localized Serre presentation. -/
abbrev halfSerreGenerator (i : I) : HalfSerre D :=
  SerrePresentation.generator D (serreCoefficients D) i

/-- The submodule spanned by the simple-generator words of multidegree `ν`. -/
abbrev halfSerreGradedPiece (ν : I →₀ ℕ) : Submodule Rₛ (HalfSerre D) :=
  SerrePresentation.gradedPiece D (serreCoefficients D) ν

variable {K : Type*} [Field K] [Algebra Rₛ K]

local notation "v" => algebraMap Rₛ K (parameter : Rₛ)

/-- Specialization sends the localized power coefficients to the reciprocal field-valued
quantum factorials at the image of the parameter. -/
theorem algebraMap_serreCoefficients (i : I) (n : ℕ) :
    algebraMap Rₛ K (serreCoefficients D i n) =
      QuantizedEnvelopingAlgebra.serreCoefficients D v i n := by
  have hd := D.symmetrizer_pos i
  rw [serreCoefficients, (isUnit_laurentEval_laurentQuantumFactorial hd n).map_ringInverse,
    Ring.inverse_eq_inv, QuantizedEnvelopingAlgebra.serreCoefficients,
    map_laurentEval_laurentQuantumFactorial _ hd]

/-- Over a field algebra, the localized Serre polynomial is the field-valued Serre polynomial
at the image of the parameter. -/
theorem serreSum_algebraMap {A : Type*} [Semiring A] [Algebra K A] [Algebra Rₛ A]
    [IsScalarTower Rₛ K A] (x : I → A) (i j : I) :
    serreSum D x i j = QuantizedEnvelopingAlgebra.serreSum D v x i j := by
  rw [serreSum, serreSumWithCoefficients_algebraMap K, serreSum_eq_serreSumWithCoefficients]
  simp only [algebraMap_serreCoefficients D]

/-- Specializing the localized Serre quotient gives the Serre presentation at every generic
field parameter. This comparison uses the evaluation map from the localized coefficient ring. -/
def halfSerreBaseChangeEquiv : K ⊗[Rₛ] HalfSerre D ≃ₐ[K] TauCeti.HalfSerre D v :=
  SerrePresentation.baseChangeEquiv D _ _ (algebraMap_serreCoefficients D)

/-- The comparison sends a pure tensor of a simple generator to the corresponding scaled
generator. -/
@[simp]
theorem halfSerreBaseChangeEquiv_tmul_generator (a : K) (i : I) :
    halfSerreBaseChangeEquiv D (a ⊗ₜ[Rₛ] halfSerreGenerator D i) =
      a • TauCeti.halfSerreGenerator D v i :=
  SerrePresentation.baseChangeEquiv_tmul_generator D _ _ (algebraMap_serreCoefficients D) a i

/-- The inverse comparison sends a field-valued generator to the scalar extension of the
localized generator. -/
@[simp]
theorem halfSerreBaseChangeEquiv_symm_generator (i : I) :
    (halfSerreBaseChangeEquiv (K := K) D).symm (TauCeti.halfSerreGenerator D v i) =
      (1 : K) ⊗ₜ[Rₛ] halfSerreGenerator D i :=
  SerrePresentation.baseChangeEquiv_symm_generator D _ _ (algebraMap_serreCoefficients D) i

/-- The comparison carries the scalar extension of each localized multidegree submodule to the
corresponding field-valued multidegree submodule. -/
theorem map_baseChange_halfSerreGradedPiece (ν : I →₀ ℕ) :
    ((halfSerreGradedPiece D ν).baseChange K).map
      (AlgEquiv.toLinearMap (R := K) (A₁ := K ⊗[Rₛ] HalfSerre D) (A₂ := TauCeti.HalfSerre D v)
        (halfSerreBaseChangeEquiv D)) =
      TauCeti.halfSerreGradedPiece D v ν :=
  SerrePresentation.map_baseChange_gradedPiece D _ _ (algebraMap_serreCoefficients D) ν

/-- Scalar extension commutes with the localized Serre presentation on every multidegree,
including along maps that have a nonzero kernel. -/
def halfSerreGradedPieceBaseChangeEquiv (ν : I →₀ ℕ) :
    K ⊗[Rₛ] halfSerreGradedPiece D ν ≃ₗ[K] TauCeti.halfSerreGradedPiece D v ν :=
  SerrePresentation.gradedPieceBaseChangeEquiv D _ _ (algebraMap_serreCoefficients D) ν

/-- On a homogeneous pure tensor, the comparison on the piece agrees with the algebra
comparison. -/
@[simp]
theorem halfSerreGradedPieceBaseChangeEquiv_tmul {ν : I →₀ ℕ}
    (a : K) (x : halfSerreGradedPiece D ν) :
    (halfSerreGradedPieceBaseChangeEquiv D ν (a ⊗ₜ[Rₛ] x) : TauCeti.HalfSerre D v) =
      halfSerreBaseChangeEquiv D (a ⊗ₜ[Rₛ] (x : HalfSerre D)) :=
  SerrePresentation.gradedPieceBaseChangeEquiv_tmul D _ _ (algebraMap_serreCoefficients D) a x

end TauCeti.SerreCoefficientRing
