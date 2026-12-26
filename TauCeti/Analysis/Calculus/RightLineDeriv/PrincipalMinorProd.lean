/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.RightLineDeriv.Casimir
public import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Casimir value of inverse products of principal minors

For an injective `w : ι → ℤ`, `m_{-w}(M)⁻¹` is a highest weight vector for the right derivatives on
matrices: right multiplication by an invertible matrix `x` that is triangular for the order of `-w`
multiplies it by
`x ^ w = ∏ a, x a a ^ w a` (`Matrix.BlockTriangular.inv_principalMinorProd_mul_right`), and a
function equivariant in this way along `1 + t E_ab` has `T_{E_ab} f = w_a f` or `0`
(`TauCeti.rightLineDeriv_single_eq_of_eventually`). Hence, at invertible `Y` with
`m_{-w}(Y) ≠ 0`, the Casimir operator of the right derivatives takes the value
`(∑ w_a² + ∑_{w_a < w_b} (w_a - w_b)) m_{-w}(Y)⁻¹`
(`TauCeti.rightLineDerivCasimir_inv_principalMinorProd`).

## References

New; used for the Casimir eigenvalue of Flensted-Jensen's function `c_λ`, which
`casimir_dsCoeffSmooth` in `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC) computes directly on `U(p, q)`. Here the right derivatives and the Casimir
operator act on functions on the whole algebra, where translations and integrals are easier to
handle.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Filter Topology Matrix Finset OrderDual

open scoped Matrix.Norms.Operator

namespace TauCeti

section Field

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Right derivatives of an equivariant function.** If `f` is differentiable at `s` and
`f (s (1 + t E_ab)) = (1 + t E_ab) ^ w • f s` for `t` near `0`, then
`T_{E_ab} f s = w a • f s` if `a = b`, and `0` otherwise. -/
theorem rightLineDeriv_single_eq_of_eventually {f : Matrix ι ι 𝕜 → E} {s : Matrix ι ι 𝕜}
    (hf : DifferentiableAt 𝕜 f s) (w : ι → ℤ) {a b : ι}
    (h : ∀ᶠ t : 𝕜 in 𝓝 0,
      f (s * (1 + t • single a b 1)) = diagChar w (1 + t • single a b (1 : 𝕜)) • f s) :
    rightLineDeriv 𝕜 (single a b 1) f s = (if a = b then (w a : 𝕜) else 0) • f s := by
  set Y : Matrix ι ι 𝕜 := single a b 1
  have h_factor (c : ι) : HasDerivAt (fun t : 𝕜 ↦ (1 + t * Y c c) ^ w c) (w c * Y c c) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_zpow (w c) _ (by simp)).comp 0 ((hasDerivAt_mul_const (Y c c)).const_add 1)
  have h_prod : HasDerivAt (fun t : 𝕜 ↦ ∏ c, (1 + t * Y c c) ^ w c)
      (if a = b then (w a : 𝕜) else 0) 0 := by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ) fun c _ ↦ h_factor c
    convert h using 1
    rw [Finset.sum_eq_single a]
    · by_cases h_ab : a = b
      · subst h_ab
        simp [Y]
      · simp [Y, single_apply, h_ab, Ne.symm h_ab]
    · intro c _ hc
      simp [Y, single_apply, Ne.symm hc]
    · simp
  rw [rightLineDeriv_def]
  refine (hf.hasFDerivAt.hasLineDerivAt (s * Y)).unique ?_
  unfold HasLineDerivAt
  refine (h_prod.smul_const (f s)).congr_of_eventuallyEq ?_
  filter_upwards [h] with t ht
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at ht
  rw [ht, diagChar_def]
  simp

/-- **The Casimir value of `m_{-w}⁻¹`.** For an injective weight `w` and `Y` invertible with
`m_{-w}(Y) ≠ 0`, `∑ a b, T_{E_ab} T_{E_ba} m_{-w}⁻¹ (Y) =
(∑ w_a² + ∑_{w_a < w_b} (w_a - w_b)) m_{-w}(Y)⁻¹`. -/
theorem rightLineDerivCasimir_inv_principalMinorProd [CompleteSpace 𝕜] {w : ι → ℤ}
    (hw : w.Injective) {Y : Matrix ι ι 𝕜} (hY : Y.det ≠ 0) (hYw : Y.principalMinorProd (-w) ≠ 0) :
    rightLineDerivCasimir 𝕜 (fun M : Matrix ι ι 𝕜 ↦ (M.principalMinorProd (-w))⁻¹) Y =
      (∑ a, (w a : 𝕜) ^ 2 + ∑ a, ∑ b ∈ univ.filter (fun b ↦ w a < w b), ((w a : 𝕜) - w b)) *
        (Y.principalMinorProd (-w))⁻¹ := by
  have hA := (analyticAt_principalMinorProd (f := id) (fun a c ↦ analyticAt_apply_apply a c Y) hY
    (-w)).fun_inv hYw
  have h := rightLineDerivCasimir_eq_smul_of_eventually (-w) (fun a ↦ (w a : 𝕜)) hA.contDiffAt
    (hA.eventually_analyticAt.mono fun M hM a b hab ↦ by
      refine rightLineDeriv_single_eq_of_eventually hM.differentiableAt w ?_
      have h_det : ∀ᶠ t : 𝕜 in 𝓝 0, (1 + t • single a b (1 : 𝕜)).det ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      filter_upwards [h_det] with t ht
      exact (blockTriangular_one.add ((blockTriangular_single' (not_lt.1 hab) 1).smul t))
        |>.inv_principalMinorProd_mul_right hw ht.isUnit M)
  simpa [neg_lt_neg_iff] using h

end Field

end TauCeti
