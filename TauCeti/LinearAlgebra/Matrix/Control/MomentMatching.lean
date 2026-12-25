/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.TransferFunction
public import TauCeti.LinearAlgebra.Matrix.Krylov

/-!
# Lifting Krylov moments under projection

Suppose the full and projected pencils are invertible at the expansion point.
Each Krylov step solves a system with the same pencil and a new right-hand side.
If the trial space contains the first `k` Krylov vectors, repeated right interpolation
identifies them with the lifts of the first `k` reduced vectors.

This is the algebraic step in moment matching. It works over a commutative ring.

## Main results

* `Matrix.krylovMoment_eq_of_le_range`: lifting the reduced Krylov vectors.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), §3.1, p. 496.
-/

public section

namespace Matrix

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- A projection whose trial space contains the first `k` Krylov vectors reproduces
them as lifts of the reduced Krylov vectors. This statement is purely algebraic. -/
theorem krylovMoment_eq_of_le_range {R : Type*} [CommRing R]
    (V W : Matrix n r R) (E A : Matrix n n R) {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (u : n → R) {k : ℕ}
    (hV : krylov ((s • E - A)⁻¹ * E) ((s • E - A)⁻¹ *ᵥ u) k ≤ LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j < k) :
    let G := (s • E - A)⁻¹
    let Gr := (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹
    (G * E) ^ j *ᵥ (G *ᵥ u) =
      V *ᵥ ((Gr * (Wᵀ * E * V)) ^ j *ᵥ (Gr *ᵥ (Wᵀ *ᵥ u))) := by
  intro G Gr
  have lift (w : n → R) (hw : G *ᵥ w ∈ LinearMap.range V.mulVecLin) :
      G *ᵥ w = V *ᵥ (Gr *ᵥ (Wᵀ *ᵥ w)) := by
    have hh := transferFunction_mulVec_eq_of_mem_range V W E A (1 : Matrix n n R)
      (1 : Matrix n n R) hK hKr w
      (by simpa only [one_mulVec] using hw)
    simpa only [transferFunction_def, reducedTransfer_def, Matrix.one_mul, Matrix.mul_one,
      ← mulVec_mulVec] using hh
  induction j with
  | zero =>
    rw [pow_zero, one_mulVec, pow_zero, one_mulVec]
    exact lift u (hV (self_mem_krylov hj))
  | succ j ih =>
    have hs : (G * E) ^ (j + 1) *ᵥ (G *ᵥ u) ∈ LinearMap.range V.mulVecLin :=
      hV (pow_mulVec_mem_krylov hj)
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec] at hs
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, lift _ hs, ih (Nat.lt_of_succ_lt hj),
      pow_succ']
    simp only [← mulVec_mulVec]

end Matrix
