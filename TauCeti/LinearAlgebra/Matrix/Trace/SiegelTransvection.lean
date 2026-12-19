/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.Matrix.FormAdjoint
public import TauCeti.LinearAlgebra.Matrix.SiegelTransvection
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# Traces of Siegel transvections

`Matrix.trace_mul_siegelTransvection` computes the trace change from the two rank-one terms.
`Matrix.map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection` applies this formula
to a form adjoint. A star-invariant character cancels the skew-adjoint contributions,
leaving a single pairing.

## Provenance

Adapted from the matrix calculation in `grh/src/Lib/Weil/Periods/BesselIntegral.lean`
(lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), via
`TauCeti/LinearAlgebra/Matrix/SiegelTransvection.lean` (dga471/TauCeti, commit `a1e8f65a`,
Apache 2.0).
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
variable {Q : Matrix n n R} {σ : R →+* R} {ε : R} {u : n → R}

/-- Trace of `A * S(u, w, c)` for any matrix `A`. -/
theorem trace_mul_siegelTransvection (A : Matrix n n R) (w : n → R) (c : R) :
    (A * Q.siegelTransvection σ ε u w c).trace =
      A.trace + (σ ∘ u) ⬝ᵥ (Q * A) *ᵥ (w + c • u) - ε * ((σ ∘ w) ⬝ᵥ (Q * A) *ᵥ u) := by
  have h_tr_vec (a b : n → R) :
      (A * vecMulVec a ((σ ∘ b) ᵥ* Q)).trace = (σ ∘ b) ⬝ᵥ (Q * A) *ᵥ a := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    simp [dotProduct_mulVec, Matrix.vecMul_vecMul]
  simp only [siegelTransvection_def, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, trace_sub, trace_add, trace_smul, smul_eq_mul, h_tr_vec]

/-- For Hermitian `J` (invertible) and `J'`, skew-adjoint `j`, and the Eichler map
`u = S(v, -x, -⅟2 * ⟨x, J x⟩)`, a `star`-invariant additive character `ψ` evaluates
`⅟2 * j * tr (y† * (y * u))` to `ψ (j * ⟨x, yᴴ J' y v⟩)`. -/
theorem map_invOf_two_mul_trace_formAdjoint_mul_siegelTransvection {R M n m : Type*}
    [CommRing R] [StarRing R] [Invertible (2 : R)] [Monoid M]
    [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n R} {J' : Matrix m m R} (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) {j : R} (hjs : star j = -j) {ψ : AddChar R M}
    (hψ_star : ∀ z, ψ (star z) = ψ z) (y : Matrix m n R) (v x : n → R) :
    ψ (⅟2 * j * (formAdjoint J J' y *
        (y * J.siegelTransvection (starRingEnd R) 1 v (-x)
          (-(⅟2 * (star x ⬝ᵥ J *ᵥ x))))).trace) =
      ψ (j * (star x ⬝ᵥ (yᴴ * J' * y) *ᵥ v)) := by
  refine AddChar.map_eq_of_add_star_eq R ψ hψ_star ?_
  set H : Matrix n n R := yᴴ * J' * y with hH_def
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul y hJ'
  have hstar2 : star (⅟2 : R) = ⅟2 := by simpa using star_invOf (2 : R)
  have hJA : J * (formAdjoint J J' y * y) = H := by
    rw [← Matrix.mul_assoc, mul_formAdjoint hJu, hH_def]
  have h_star_tr : star (formAdjoint J J' y * y).trace = (formAdjoint J J' y * y).trace := by
    rw [formAdjoint_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, ← hH_def,
      hH.star_trace_mul J⁻¹, hJ.inv.eq]
  rw [← Matrix.mul_assoc, trace_mul_siegelTransvection, hJA]
  simp only [TauCeti.starRingEnd_comp_eq_star, star_neg, neg_dotProduct, mulVec_add, mulVec_neg,
    mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, one_mul,
    star_mul', star_add, star_sub, star_neg, hstar2, hjs, h_star_tr,
    hH.star_dotProduct_mulVec_comm, hJ.star_dotProduct_mulVec_comm]
  linear_combination (star x ⬝ᵥ H *ᵥ v - star v ⬝ᵥ H *ᵥ x) * j *
    invOf_two_add_invOf_two (R := R)

end Matrix
