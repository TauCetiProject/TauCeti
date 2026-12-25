/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Defs
public import TauCeti.LinearAlgebra.Matrix.IdealEntries

import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Lifting factorizations of a scalar matrix modulo `ϖ ^ 2`

Let `R` be a commutative ring and `ϖ ∈ R`. If square matrices `c`, `g` over `R ⧸ (ϖ ^ 2)` satisfy
`c g = ϖ • 1`, and `ϖ` lies in the Jacobson radical of `R`, then `g` lifts to a matrix `G` over
`R` with `C G = ϖ • 1` exactly, for some `C` over `R`. Indeed, for lifts `C₀`, `G` one has
`C₀ G = ϖ • (1 + ϖ • X)`, and `1 + ϖ • X` is invertible (`Matrix.isUnit_det_one_add_smul`), so
`C = (1 + ϖ • X)⁻¹ C₀` will do. Over a local ring no hypothesis on `ϖ` is needed: if `ϖ` is a unit
the quotient is zero.

## Main results

* `Matrix.exists_mul_eq_smul_one_and_map_eq_of_mem_jacobson`: the lift, for `ϖ` in the Jacobson
  radical.
* `Matrix.exists_mul_eq_smul_one_and_map_eq`: the lift over a local ring.

## References

`New.Rows.DividedLattice.exists_reducedInverse_eq` in
`src/New/OneLift/ComparisonOperator/GluedLattices.lean` of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
Apache 2.0, descending from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC)
assumes an exact factorization `C G = ϖ • 1` over the integral adeles. This file supplies the lift
from a factorization modulo `ϖ ^ 2`, which the source does not contain.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {ϖ : R}

/-- **Lifting `C G = ϖ • 1` from modulo `ϖ ^ 2`**, for `ϖ` in the Jacobson radical: if
`c g = ϖ • 1` over `R ⧸ (ϖ ^ 2)`, then `C G = ϖ • 1` over `R` for some `C` and some lift `G` of
`g`. -/
theorem exists_mul_eq_smul_one_and_map_eq_of_mem_jacobson (hϖ : ϖ ∈ Ring.jacobson R)
    {c g : Matrix n n (R ⧸ Ideal.span {ϖ ^ 2})}
    (h : c * g = Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) ϖ • 1) :
    ∃ C G : Matrix n n R, C * G = ϖ • 1 ∧ G.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2})) = g := by
  -- Lift `c` and `g` to `C₀` and `G`.
  obtain ⟨C₀, rfl⟩ := Matrix.map_surjective Ideal.Quotient.mk_surjective c
  obtain ⟨G, rfl⟩ := Matrix.map_surjective Ideal.Quotient.mk_surjective g
  -- `C₀ G ≡ ϖ • 1` modulo `ϖ ^ 2`, so `C₀ G = ϖ • (1 + ϖ • X)` for some `X`.
  have h' : (C₀ * G).map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2})) =
      (ϖ • (1 : Matrix n n R)).map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2})) := by
    rw [Matrix.map_mul, h, Matrix.map_smul_one]
  obtain ⟨X, hX⟩ := map_mk_eq_map_mk_iff.mp h'
  have h_mul : C₀ * G = ϖ • (1 + ϖ • X) := by rw [hX, smul_add, smul_smul, pow_two]
  -- `1 + ϖ • X` is invertible, and `C = (1 + ϖ • X)⁻¹ C₀` works.
  have hU := isUnit_det_one_add_smul hϖ X
  refine ⟨(1 + ϖ • X)⁻¹ * C₀, G, ?_, rfl⟩
  rw [Matrix.mul_assoc, h_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hU]

/-- **Lifting `C G = ϖ • 1` from modulo `ϖ ^ 2` over a local ring**: if `c g = ϖ • 1` over
`R ⧸ (ϖ ^ 2)`, then `C G = ϖ • 1` over `R` for some `C` and some lift `G` of `g`. -/
theorem exists_mul_eq_smul_one_and_map_eq [IsLocalRing R]
    {c g : Matrix n n (R ⧸ Ideal.span {ϖ ^ 2})}
    (h : c * g = Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) ϖ • 1) :
    ∃ C G : Matrix n n R, C * G = ϖ • 1 ∧ G.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ 2})) = g := by
  by_cases hϖ : IsUnit ϖ
  · -- If `ϖ` is a unit, the quotient is zero.
    have : Subsingleton (R ⧸ Ideal.span {ϖ ^ 2}) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 (hϖ.pow 2))
    exact ⟨1, ϖ • 1, Matrix.one_mul _, Matrix.ext fun _ _ ↦ Subsingleton.elim _ _⟩
  · refine exists_mul_eq_smul_one_and_map_eq_of_mem_jacobson ?_ h
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hϖ

end Matrix
