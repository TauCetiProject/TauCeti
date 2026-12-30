/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.GradedExponential

/-! # Consumers of graded scalar operators and torus conformal vectors -/

public section

open TauCeti

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

example (A : VertexOperatorAlgebraAxioms K V) (f : ℤ → K) {k : ℤ} {v : V}
    (hv : v ∈ A.grading k) : A.gradedScalar f v = f k • v :=
  A.gradedScalar_apply_of_mem f hv

example (A : VertexOperatorAlgebraAxioms K V) (f g : ℤ → K) :
    A.gradedScalar (f * g) = (A.gradedScalar f).comp (A.gradedScalar g) :=
  A.gradedScalar_mul f g

example (A : VertexOperatorAlgebraAxioms K V) :
    A.gradedScalar (fun _ ↦ 1) = LinearMap.id := A.gradedScalar_one

example (A : VertexOperatorAlgebraAxioms K V) (f : ℤ → K) (hf : ∀ k, f k ≠ 0) (v : V) :
    A.gradedScalarEquiv f hf v = A.gradedScalar f v := A.gradedScalarEquiv_apply f hf v

section Complex

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

example (A : VertexOperatorAlgebraAxioms ℂ W) (z w : ℂ) :
    A.gradedExpL0 (z + w) = (A.gradedExpL0 z).comp (A.gradedExpL0 w) :=
  A.gradedExpL0_add z w

example (A : VertexOperatorAlgebraAxioms ℂ W) {k : ℤ} {v : W}
    (hv : v ∈ A.grading k) :
    A.gradedExpL0 0 v = v ∧ A.L 0 v = (k : ℂ) • v := by
  constructor
  · rw [A.gradedExpL0_zero, LinearMap.id_apply]
  · exact A.L_zero_apply hv

end Complex

example (A : VertexOperatorAlgebraAxioms K V) :
    A.torusConformalVector =
      A.torusConformalVectorWeightTwo + A.torusConformalVectorWeightZero :=
  A.torusConformalVector_eq_components

example (A : VertexOperatorAlgebraAxioms K V) :
    A.torusConformalVector ∈ A.grading 2 ↔ A.centralCharge = 0 :=
  A.torusConformalVector_mem_grading_two_iff
