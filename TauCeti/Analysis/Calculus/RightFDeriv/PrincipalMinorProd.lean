/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.RightFDeriv.Casimir
public import TauCeti.Analysis.Matrix.PrincipalMinorProd
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The Casimir value of inverse products of principal minors

For `w : ι → ℤ`, `m_{-w}(M)⁻¹` is a highest weight vector for the right derivatives on matrices:
right multiplication by a matrix `x` that is triangular for the order of `-w` multiplies it by
`x ^ w = ∏ a, x a a ^ w a` (`TauCeti.inv_principalMinorProd_mul`), and a function equivariant in
this way along `1 + t E_ab` has `T_{E_ab} f = w_a f` or `0`
(`TauCeti.rightFDeriv_single_eq_of_eventually`). Hence for injective `w`, at invertible `Y` with
`m_{-w}(Y) ≠ 0`, the Casimir operator of the right derivatives takes the value
`(∑ w_a² + ∑_{w_a < w_b} (w_a - w_b)) m_{-w}(Y)⁻¹`
(`TauCeti.rightFDerivCasimir_inv_principalMinorProd`).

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
theorem rightFDeriv_single_eq_of_eventually {f : Matrix ι ι 𝕜 → E} {s : Matrix ι ι 𝕜}
    (hf : DifferentiableAt 𝕜 f s) (w : ι → ℤ) {a b : ι}
    (h : ∀ᶠ t : 𝕜 in 𝓝 0,
      f (s * (1 + t • single a b 1)) = diagChar w (1 + t • single a b (1 : 𝕜)) • f s) :
    rightFDeriv 𝕜 (single a b 1) f s = (if a = b then (w a : 𝕜) else 0) • f s := by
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
  have h_path : HasDerivAt (fun t : 𝕜 ↦ s * (1 + t • Y)) (s * Y) 0 := by
    have h_eq' : (fun t : 𝕜 ↦ s * (1 + t • Y)) = fun t ↦ s + t • (s * Y) := by
      funext t
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    rw [h_eq']
    exact (((hasDerivAt_id' (0 : 𝕜)).smul_const (s * Y)).const_add s).congr_deriv (one_smul _ _)
  have h_line : HasDerivAt (fun t : 𝕜 ↦ f (s * (1 + t • Y))) (fderiv 𝕜 f s (s * Y)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_path (by simp)
  rw [rightFDeriv_def]
  refine h_line.unique ((h_prod.smul_const (f s)).congr_of_eventuallyEq ?_)
  filter_upwards [h] with t ht
  rw [ht, diagChar_def]
  simp

end Field

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M ↦ m_{-w}(M)⁻¹` is analytic where `M` is invertible and `m_{-w}(M) ≠ 0`. -/
theorem analyticAt_inv_principalMinorProd (w : ι → ℤ) {M : Matrix ι ι ℂ} (hM : M.det ≠ 0)
    (hMw : M.principalMinorProd (-w) ≠ 0) :
    AnalyticAt ℂ (fun N : Matrix ι ι ℂ ↦ (N.principalMinorProd (-w))⁻¹) M :=
  (analyticAt_principalMinorProd (f := id) (fun a c ↦
    (Matrix.entryLinearMap (R := ℂ) (α := ℂ) a c).toContinuousLinearMap.analyticAt _) hM
      (-w)).inv hMw

/-- Right multiplication by a matrix `x` that is triangular for the order of `-w` multiplies
`m_{-w}(M)⁻¹` by `x ^ w = ∏ a, x a a ^ w a`. -/
theorem inv_principalMinorProd_mul {w : ι → ℤ} (hw : w.Injective) {x : Matrix ι ι ℂ}
    (hx : IsUnit x.det) (hxw : x.BlockTriangular (toDual ∘ (-w))) (M : Matrix ι ι ℂ) :
    ((M * x).principalMinorProd (-w))⁻¹ = diagChar w x * (M.principalMinorProd (-w))⁻¹ := by
  have hinj : Function.Injective (toDual ∘ (-w)) := toDual.injective.comp (neg_injective.comp hw)
  have hd (a : ι) : x a a ≠ 0 := fun h0 ↦ hx.ne_zero (by
    rw [hxw.det_eq_prod_diag hinj]; exact Finset.prod_eq_zero (Finset.mem_univ a) h0)
  have hchar : diagChar w x * diagChar (-w) x = 1 := by
    rw [← diagChar_add hd, add_neg_cancel, diagChar_zero]
  rw [hxw.principalMinorProd_mul_right, hxw.principalMinorProd_eq_diagChar hinj hd, mul_inv,
    eq_inv_of_mul_eq_one_right hchar, inv_inv, mul_comm]

/-- **The Casimir value of `m_{-w}⁻¹`.** For an injective weight `w` and `Y` invertible with
`m_{-w}(Y) ≠ 0`, `∑ a b, T_{E_ab} T_{E_ba} m_{-w}⁻¹ (Y) =
(∑ w_a² + ∑_{w_a < w_b} (w_a - w_b)) m_{-w}(Y)⁻¹`. -/
theorem rightFDerivCasimir_inv_principalMinorProd {w : ι → ℤ} (hw : w.Injective) {Y : Matrix ι ι ℂ}
    (hY : Y.det ≠ 0) (hYw : Y.principalMinorProd (-w) ≠ 0) :
    rightFDerivCasimir ℂ (fun M : Matrix ι ι ℂ ↦ (M.principalMinorProd (-w))⁻¹) Y =
      (∑ a, (w a : ℂ) ^ 2 + ∑ a, ∑ b ∈ univ.filter (fun b ↦ w a < w b), ((w a : ℂ) - w b)) *
        (Y.principalMinorProd (-w))⁻¹ := by
  have hS : ∀ᶠ M in 𝓝 Y, M.det ≠ 0 ∧ M.principalMinorProd (-w) ≠ 0 :=
    ((continuous_id.matrix_det.continuousAt).eventually_ne hY).and
      ((analyticAt_principalMinorProd (f := id) (fun a c ↦
        (Matrix.entryLinearMap (R := ℂ) (α := ℂ) a c).toContinuousLinearMap.analyticAt _) hY
          (-w)).continuousAt.eventually_ne hYw)
  have h := rightFDerivCasimir_eq_smul_of_eventually (-w) (fun a ↦ (w a : ℂ))
    (analyticAt_inv_principalMinorProd w hY hYw) (hS.mono fun M ⟨hM, hMw⟩ a b hab ↦ by
      refine rightFDeriv_single_eq_of_eventually
        (analyticAt_inv_principalMinorProd w hM hMw).differentiableAt w ?_
      have h_det : ∀ᶠ t : ℂ in 𝓝 0, (1 + t • single a b (1 : ℂ)).det ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      filter_upwards [h_det] with t ht
      refine inv_principalMinorProd_mul hw ht.isUnit (fun i j hij ↦ ?_) M
      have hlt : w j < w i := by simpa using hij
      have hne : i ≠ j := fun h ↦ by simp [h] at hlt
      have hba : ¬w b < w a := by simpa using hab
      have hY : single a b t i j = 0 := by
        simp only [single_apply]
        split_ifs with h
        · exact absurd (h.1 ▸ h.2 ▸ hlt) hba
        · rfl
      simp [Matrix.one_apply_ne hne, hY])
  simpa [neg_lt_neg_iff] using h

end TauCeti
