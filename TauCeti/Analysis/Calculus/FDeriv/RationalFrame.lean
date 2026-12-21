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
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differentiating a rational frame

At a fixed spectral parameter `z`, the evaluated frame `rationalFrame p_c P_c z` is
differentiable in the coefficient parameter at `s` if every coefficient is differentiable
at `s` and `p(z, s) ≠ 0`. The derivative formula `hasFDerivAt_inv_smul_sum` below applies
`HasFDerivAt.inv_smul` from `FDeriv/Div` to the finite power sums.
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [DecidableEq 𝕜]

omit [DecidableEq 𝕜] in
open ContinuousLinearMap in
/-- Derivative of a finite power sum in a normed algebra divided by a nonzero scalar
power sum, differentiating the coefficients at a fixed parameter `z`. -/
theorem hasFDerivAt_inv_smul_sum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → 𝔸) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : Fin d, p_c k s * z ^ (k : ℕ)) ≠ 0) :
    let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
    let P (t : E) : 𝔸 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
    HasFDerivAt (fun t ↦ (p t)⁻¹ • P t)
      ((p s)⁻¹ • (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) +
        ((toSpanSingleton 𝕜 (-(p s ^ 2)⁻¹)).comp
          (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s)).smulRight (P s)) s := by
  intro p P
  have hp_f : HasFDerivAt p (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.mul_const (z ^ (k : ℕ))
  have hP_f : HasFDerivAt P (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hP_diff k).hasFDerivAt.const_smul (z ^ (k : ℕ))
  exact hp_f.inv_smul hP_f hp_ne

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
