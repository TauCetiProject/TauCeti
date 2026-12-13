/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Control.MomentMatching
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Matching transfer-function moments by Krylov projection

Suppose the pencil is invertible at `s`. Write `G = (s • E - A)⁻¹` and `v = G *ᵥ (B *ᵥ b)`.
The frequency derivatives of the response to `b` are the images under `C` of the Krylov
vectors `(G * E) ^ j *ᵥ v`, scaled by `(-1)^j j!`.
Each differentiation of the inverse inserts another factor of `G * E`.

If the reduced pencil is also invertible at `s` and the trial space contains the first `k`
Krylov vectors, `Matrix.krylovMoment_eq_of_le_range` identifies each with the lift by `V`
of its reduced counterpart. Thus the first `k` moments match without any interpolation
condition on the test space.

## Main results

* `Matrix.hasDerivAt_pencilMoment`: the derivative of a resolvent moment.
* `Matrix.iteratedDeriv_transferFunction_mulVec`: the derivative formula.
* `Matrix.iteratedDeriv_transfer_eq_of_krylov_le`: moment matching by projection.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), §3.1, p. 496.
-/

public section

open Filter Topology

namespace Matrix

variable {n r m q : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype m] [Fintype q]

open scoped Matrix.Norms.Operator in
/-- Differentiating the resolvent moment inserts one more factor of the resolvent times
`E`. All `j + 1` terms of the product rule are equal, even when the factors do not commute. -/
theorem hasDerivAt_pencilMoment (E A : Matrix n n 𝕜) {s : 𝕜}
    (hK : IsUnit (s • E - A).det) (j : ℕ) :
    HasDerivAt (fun z : 𝕜 => ((z • E - A)⁻¹ * E) ^ j * (z • E - A)⁻¹)
      (-((j + 1) • (((s • E - A)⁻¹ * E) ^ (j + 1) * (s • E - A)⁻¹))) s := by
  have hd : HasDerivAt (fun z : 𝕜 => z • E - A) E s := by
    simpa only [one_smul] using! ((hasDerivAt_id s).smul_const E).sub_const A
  have hi := hd.matrix_inv hK
  induction j with
  | zero => simpa only [pow_zero, Matrix.one_mul, zero_add, pow_one, one_smul] using hi
  | succ j ih =>
    have hh := (hi.mul_const E).fun_mul ih
    simp only [pow_succ' _ j, Matrix.mul_assoc, neg_mul, mul_neg, Matrix.mul_smul] at hh
    have count (X : Matrix n n 𝕜) : -X + -((j + 1) • X) = -((j + 2) • X) := by
      rw [← neg_add, add_comm, ← succ_nsmul]
    simpa only [pow_succ', Matrix.mul_assoc, count] using! hh

open scoped Matrix.Norms.Operator in
/-- The order-`j` frequency derivative of a transfer function applied to an input
direction is the corresponding Krylov moment scaled by `(-1)^j j!`. -/
theorem iteratedDeriv_transferFunction_mulVec (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix q n 𝕜) {s : 𝕜} (hK : IsUnit (s • E - A).det) (b : m → 𝕜) (j : ℕ) :
    iteratedDeriv j (fun z => transferFunction E A B C z *ᵥ b) s =
      ((-1 : 𝕜) ^ j * j.factorial) •
        (C *ᵥ (((s • E - A)⁻¹ * E) ^ j *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ b)))) := by
  classical
  let G := fun z : 𝕜 => (z • E - A)⁻¹
  let L : Matrix n n 𝕜 →L[𝕜] (n → 𝕜) :=
    ⟨(mulVecBilin 𝕜 𝕜).flip (B *ᵥ b), continuous_id.matrix_mulVec continuous_const⟩
  let T := C.mulVecCLM.comp L
  have ht (X : Matrix n n 𝕜) : T X = C *ᵥ (X *ᵥ (B *ᵥ b)) := by
    have hL : L X = X *ᵥ (B *ᵥ b) := by
      -- Forgetting continuity leaves the flipped bilinear map in the definition of L.
      change (mulVecBilin 𝕜 𝕜).flip (B *ᵥ b) X = _
      rw [LinearMap.flip_apply, mulVecBilin_apply]
    simp only [T, ContinuousLinearMap.comp_apply, mulVecCLM_apply, hL]
  induction j generalizing s with
  | zero => simp [transferFunction_def, ← mulVec_mulVec]
  | succ j ih =>
    have hc : Continuous (fun z : 𝕜 => z • E - A) :=
      (continuous_id.smul continuous_const).sub continuous_const
    have he : iteratedDeriv j (fun z => transferFunction E A B C z *ᵥ b) =ᶠ[𝓝 s]
        fun z => ((-1 : 𝕜) ^ j * j.factorial) • T ((G z * E) ^ j * G z) := by
      filter_upwards [(hc.tendsto s).eventually_matrix_det_ne_zero hK.ne_zero] with z hz
      rw [ih hz.isUnit, ht, ← mulVec_mulVec]
    have hd : HasDerivAt (fun z => T ((G z * E) ^ j * G z))
        (T (-((j + 1) • ((G s * E) ^ (j + 1) * G s)))) s :=
      T.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pencilMoment E A hK j)
    rw [iteratedDeriv_succ, he.deriv_eq]
    refine (hd.const_smul ((-1 : 𝕜) ^ j * j.factorial)).deriv.trans ?_
    rw [map_neg, map_nsmul]
    simp only [ht, ← mulVec_mulVec, G, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    module

/-- **Moment matching.** If the trial space contains the first `k` Krylov vectors of the
full pencil at `s`, the transfer functions in direction `b` have equal derivatives at `s`
through order `k - 1`. The test space need only make the projected pencil invertible. -/
theorem iteratedDeriv_transfer_eq_of_krylov_le (V W : Matrix n r 𝕜)
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix q n 𝕜) {s : 𝕜}
    (hK : IsUnit (s • E - A).det) (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det)
    (b : m → 𝕜) {k : ℕ}
    (hV : krylov ((s • E - A)⁻¹ * E) ((s • E - A)⁻¹ *ᵥ (B *ᵥ b)) k ≤
      LinearMap.range V.mulVecLin) {j : ℕ} (hj : j < k) :
    iteratedDeriv j (fun z => transferFunction E A B C z *ᵥ b) s =
      iteratedDeriv j (fun z => reducedTransfer V W E A B C z *ᵥ b) s := by
  simp only [reducedTransfer_def]
  rw [iteratedDeriv_transferFunction_mulVec E A B C hK,
    iteratedDeriv_transferFunction_mulVec _ _ _ _ hKr,
    krylovMoment_eq_of_le_range V W E A hK hKr _ hV hj]
  simp only [← mulVec_mulVec]

end Matrix
