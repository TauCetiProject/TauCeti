/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.FDeriv.Div
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiating a rational frame

At a fixed spectral parameter, differentiate the finite coefficient sums of the scalar
denominator and matrix numerator wherever the denominator is nonzero.
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [DecidableEq 𝕜]

/-- At a fixed spectral parameter `z`, the evaluated frame is differentiable at `s` if all
coefficients of `p` and `P` are differentiable at `s` and `p(z, s) ≠ 0`. -/
theorem differentiableAt_rationalFrame {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0) :
    DifferentiableAt 𝕜 (rationalFrame p_c P_c z) s := by
  rw [Polynomial.eval_ofFn] at hp_ne
  rw [rationalFrame_eq_inv_smul_sum]
  exact (hasFDerivAt_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne).differentiableAt

end TauCeti
