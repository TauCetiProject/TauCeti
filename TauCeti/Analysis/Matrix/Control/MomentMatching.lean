/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Control.TransferFunction
public import TauCeti.LinearAlgebra.Matrix.Krylov
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Matching transfer-function moments by Krylov projection

Write `G = (s • E - A)⁻¹` and `v = G *ᵥ (B *ᵥ b)`. The frequency derivatives of the response
to `b` are the images under `C` of the Krylov vectors `(G * E) ^ j *ᵥ v`, scaled by
`(-1)^j j!`. Each differentiation of the inverse inserts another factor of `G * E`.

If the trial space contains the first `k` Krylov vectors, each vector is the lift by `V`
of its reduced counterpart. Indeed, each solve has the same pencil, so right tangential
interpolation applies successively with a different right-hand side. Thus the first
`k` moments match without any interpolation condition on the test space.

## Main results

* `Matrix.krylovMoment_eq_of_le_range`: lifting the reduced Krylov vectors.
* `Matrix.iteratedDeriv_transferFunction_mulVec`: the derivative formula.
* `Matrix.iteratedDeriv_transfer_eq_of_krylov_le`: moment matching by projection.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), §3.1, p. 496.
-/

public section

open Filter Topology

namespace Matrix

variable {n r m q : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]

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

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype q]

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
    rw [add_nsmul _ (j + 1) 1, one_smul, neg_add, add_comm (-((j + 1) • _))]
    simpa only [pow_succ', Matrix.mul_assoc] using! hh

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
  have ht (X : Matrix n n 𝕜) : T X = C *ᵥ (X *ᵥ (B *ᵥ b)) :=
    mulVecCLM_apply C (X *ᵥ (B *ᵥ b))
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
    rw [map_neg, map_nsmul, ht, ← mulVec_mulVec, ← Nat.cast_smul_eq_nsmul 𝕜,
      smul_neg, smul_smul, ← neg_smul]
    dsimp only [G]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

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
