/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.RepresentationTheory.Species.DivisionAlgebra
public import TauCeti.RepresentationTheory.Species.RankTwo.Field
import Mathlib.Tactic.FinCases
import TauCeti.Logic.Equiv.Set

/-!
# The real–complex species

For the arrow from the reals to the complex numbers the Cartan matrix is of type
`B₂` in Mathlib's convention. Its source is the real vertex, so the first row
contains the right rank two. The two vertex vectors have different Tits values.
The rank-two certificate gives all four indecomposable classes, including the
source simple omitted from the subspace problem.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1, p. 1228.
-/

public section

namespace TauCeti.FieldSpecies

/-- In source–target order the matrix has off-diagonal entries `-2` and `-1`. -/
theorem cartanMatrix_realComplex :
    (ofDivisionAlgebra ℝ ℂ).cartanMatrix.submatrix finTwoEquiv finTwoEquiv = CartanMatrix.B 2 := by
  simp [cartanMatrix_ofDivisionAlgebra, CartanMatrix.B_two]

/-- The vertex weights of the real–complex species in the same order. -/
theorem vertexWeights_realComplex :
    (fun i ↦ Module.finrank ℝ ((ofDivisionAlgebra ℝ ℂ).D (finTwoEquiv i))) = ![1, 2] := by
  funext i
  rw [finrank_D_ofDivisionAlgebra]
  fin_cases i <;> simp [finTwoEquiv]

/-- The real Tits form of the real–complex species. -/
theorem titsForm_realComplex (x : Bool → ℝ) :
    (ofDivisionAlgebra ℝ ℂ).titsForm x =
      x false ^ 2 + 2 * x true ^ 2 - 2 * x false * x true := by
  rw [titsForm_ofDivisionAlgebra]
  simp

/-- The real–complex arrow has the four-term certificate of type `B₂`.
The opposite converts the left-module problem to the certificate convention. -/
theorem isRankTwoCertificate_realComplex :
    ((ofDivisionAlgebra ℝ ℂ).arrowAt false true).op.IsRankTwoCertificate [1, 2, 1, 2] := by
  rw [isRankTwoCertificate_op_iff, valuation_ofDivisionAlgebra, Complex.finrank_real_complex]
  refine ⟨DimensionSequence.typeB₂.1, fun n hn ↦ ?_⟩
  exact (by decide : ∀ i : Fin 4,
    [1, 2, 1, 2][i.val] = if Even i.val then (1 : ℕ) else 2) ⟨n, hn⟩

/-- The four isomorphism classes of indecomposable representations of the arrow
from the real numbers to the complex numbers. -/
theorem card_indecomposable_realComplex :
    Nat.card (((ofDivisionAlgebra ℝ ℂ).arrowAt false true).IndecomposableClasses
      isRankTwoCertificate_realComplex.finiteLeft_of_op) = 4 :=
  isRankTwoCertificate_realComplex.card_indecomposable

open CategoryTheory in
/-- Taking the real source and complex target dimensions identifies the four
indecomposable classes bijectively with the four branches of type `B₂`. -/
theorem bijOn_dimensionVector_realComplex :
    Set.BijOn (fun X : ((ofDivisionAlgebra ℝ ℂ).arrowAt false true).IndecomposableClasses
        isRankTwoCertificate_realComplex.finiteLeft_of_op ↦
      ((fromSkeleton _).obj X).obj.dimensionVector)
      Set.univ {(0, 1), (1, 1), (2, 1), (1, 0)} := by
  -- Specialize additivity before the endpoints reduce to ℝ and ℂ.
  have : ((ofDivisionAlgebra ℝ ℂ).tensor false true).Additive :=
    let add (M : Species.Arrow.{0}) (h : M.FiniteLeft) : (M.tensorFunctor h).Additive :=
      inferInstance
    add _ isRankTwoCertificate_realComplex.finiteLeft_of_op
  have h := isRankTwoCertificate_realComplex.isReflectionSequence
  let e := h.branchEquiv DimensionSequence.typeB₂.1
  have hv : (↑(DimensionSequence.branchSystem [1, 2, 1, 2]) : Set (ℤ × ℤ)) =
      {(0, 1), (1, 1), (2, 1), (1, 0)} := by
    ext v
    simp [DimensionSequence.mem_branchSystem, DimensionSequence.typeB₂.2]
  rw [← hv]
  refine Equiv.bijOn_of_coe_eq ((Equiv.Set.univ _).trans e) fun X ↦ ?_
  exact (congrArg (fun Y ↦ (e Y).val) (toSkeleton_fromSkeleton_obj X.val).symm).trans
    (h.branchEquiv_apply DimensionSequence.typeB₂.1 _)

end TauCeti.FieldSpecies
