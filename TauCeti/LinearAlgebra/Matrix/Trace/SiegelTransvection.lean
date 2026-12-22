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

For hermitian spaces `V`, `V'` with Gram matrices `J`, `J'`, a skew-adjoint scalar `j` and an
additive character `ψ`, the matrices `V → V'` carry the pairing `(x, y) ↦ ψ (⅟2 * j * tr (y† * x))`,
where `y†` is the form adjoint. This file computes its value at `(y * S, y)` for a Siegel
transvection `S` of `V`. In the expansion of a theta series these values are used to test which
terms `y` survive the twists by such `S`.

## Main results

* `Matrix.trace_mul_siegelTransvection`: the trace of `A * S(u, w, c)` for any square matrix `A`.
* `Matrix.addChar_invOf_two_mul_mul_trace_formAdjoint_mul_mul_siegelTransvection`: for self-adjoint
  `c` and `star`-invariant `ψ`, the value at `(y * S(u, w, c), y)` is `ψ (-(j * ⟨w, yᴴ J' y u⟩))`.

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

/-- Let `J` (invertible) and `J'` be Hermitian, let `j` be skew-adjoint and `c` self-adjoint, and
let `S(u, w, c) = J.siegelTransvection (starRingEnd R) 1 u w c`. A `star`-invariant additive
character `ψ` takes the same value at `⅟2 * j * tr (y† * (y * S(u, w, c)))` as at
`-(j * ⟨w, yᴴ J' y u⟩)`, where `y†` is the form adjoint of `y` and `⟨a, b⟩ = star a ⬝ᵥ b`. The value
does not depend on `c`. For the Eichler transvections that preserve `J`, take `w = -x` and
`c = -(⅟2 * ⟨x, J x⟩)`. -/
theorem addChar_invOf_two_mul_mul_trace_formAdjoint_mul_mul_siegelTransvection {R M n m : Type*}
    [CommRing R] [StarRing R] [Invertible (2 : R)] [Monoid M]
    [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n R} {J' : Matrix m m R} (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hJ' : J'.IsHermitian) {j : R} (hjs : star j = -j) {ψ : AddChar R M}
    (hψ_star : ∀ z, ψ (star z) = ψ z) (y : Matrix m n R) (u w : n → R) {c : R}
    (hc : star c = c) :
    ψ (⅟2 * j * (formAdjoint J J' y *
        (y * J.siegelTransvection (starRingEnd R) 1 u w c)).trace) =
      ψ (-(j * (star w ⬝ᵥ (yᴴ * J' * y) *ᵥ u))) := by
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
  simp only [TauCeti.starRingEnd_comp_eq_star, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, one_mul, star_mul', star_add, star_sub, star_neg, hstar2, hjs, hc,
    h_star_tr, hH.star_dotProduct_mulVec_comm]
  linear_combination (star u ⬝ᵥ H *ᵥ w - star w ⬝ᵥ H *ᵥ u) * j *
    invOf_two_add_invOf_two (R := R)

end Matrix
