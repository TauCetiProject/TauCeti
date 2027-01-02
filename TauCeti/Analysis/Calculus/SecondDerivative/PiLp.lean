/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The second derivative of a product of two coordinates

On a finite `L^p` product of copies of a normed algebra, in particular on Euclidean
space, the function `x ↦ x i * x j` is a product of two continuous linear maps. Its second
derivative is therefore the same at every point and sends `(v, w)` to `v i * w j + w i * v j`
(`PiLp.iteratedFDeriv_two_apply_mul_apply`). These are the Hessians of the quadratic monomials.
-/

public section

namespace PiLp

variable {𝕜 ι 𝔸 : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸] {p : ENNReal} [Fact (1 ≤ p)]

/-- The second derivative of `x ↦ x i * x j` along `v` and `w` is `v i * w j + w i * v j`. -/
theorem iteratedFDeriv_two_apply_mul_apply (i j : ι) (x v w : PiLp p fun _ : ι ↦ 𝔸) :
    iteratedFDeriv 𝕜 2 (fun x : PiLp p fun _ : ι ↦ 𝔸 ↦ x i * x j) x ![v, w] =
      v i * w j + w i * v j := by
  let q (a : ι) : (PiLp p fun _ : ι ↦ 𝔸) →L[𝕜] 𝔸 := PiLp.proj p (fun _ ↦ 𝔸) a
  have hq : (fun x : PiLp p fun _ : ι ↦ 𝔸 ↦ x i * x j) = fun x ↦ q i x * q j x := by
    simp only [q, PiLp.proj_apply]
  rw [hq, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ← smul_eq_mul,
    TauCeti.fderiv_fderiv_fun_smul_apply (q i).contDiff.contDiffAt (q j).contDiff.contDiffAt,
    ContinuousLinearMap.fderiv_fderiv, ContinuousLinearMap.fderiv, Pi.zero_apply, _root_.zero_apply,
    smul_zero, zero_smul, zero_add, add_zero]
  simp only [q, PiLp.proj_apply]

end PiLp
