/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.FDeriv.Div
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating a rational frame

At a fixed spectral parameter `z`, the evaluated frame `rationalFrame p_c P_c z` is
differentiable in the coefficient parameter at `s` if every coefficient is differentiable
at `s` and `p(z, s) ≠ 0`. The derivative formula `hasFDerivAt_rationalFrame` specializes
the weighted-sum rule in `FDeriv/Div` to the powers of `z`.
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [DecidableEq 𝕜]

open ContinuousLinearMap in
/-- Fréchet derivative of the evaluated frame at fixed spectral parameter `z`, in terms
of the derivatives of the scalar and matrix coefficients. -/
theorem hasFDerivAt_rationalFrame {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0) :
    let p := ∑ k : Fin d, p_c k s * z ^ (k : ℕ)
    let P := ∑ k : Fin m, z ^ (k : ℕ) • P_c k s
    HasFDerivAt (rationalFrame p_c P_c z)
      (p⁻¹ • (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) +
        ((toSpanSingleton 𝕜 (-(p ^ 2)⁻¹)).comp
          (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s)).smulRight P) s := by
  rw [Polynomial.eval_ofFn] at hp_ne
  rw [rationalFrame_eq_inv_smul_sum]
  exact hasFDerivAt_inv_smul_sum (fun k : Fin d ↦ z ^ (k : ℕ))
    (fun k : Fin m ↦ z ^ (k : ℕ))
    p_c P_c hp_diff hP_diff hp_ne

/-- At a fixed spectral parameter `z`, the evaluated frame is differentiable at `s` if all
coefficients of `p` and `P` are differentiable at `s` and `p(z, s) ≠ 0`. -/
theorem differentiableAt_rationalFrame {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0) :
    DifferentiableAt 𝕜 (rationalFrame p_c P_c z) s :=
  (hasFDerivAt_rationalFrame p_c P_c hp_diff hP_diff hp_ne).differentiableAt

end TauCeti
