/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smooth roots with constant multiplicity

Let `F x` be polynomials over a normed field `𝕜` whose coefficients are `Cⁿ` functions of a
parameter `x` in a Banach space over `𝕂 = ℝ` or `ℂ`, with `𝕜` a normed `𝕂`-algebra; the case of
interest is `𝕂 = ℝ`, `𝕜 = ℂ`, for polynomials with real-differentiable but not holomorphic
coefficients. A continuous function `r` picking a root of `F x` for every `x` near `x₀` is `Cⁿ`
at `x₀` when `r x₀` is a simple root
(`TauCeti.Polynomial.contDiffAt_of_eventually_isRoot`): by the implicit function theorem, near
`(x₀, r x₀)` the zero set of `(x, z) ↦ F x (z)` is the graph of a `Cⁿ` function, and `r` is
that function since it is continuous.

The same holds for repeated roots whose multiplicity does not change near `x₀`
(`TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`): if `r x` is a root of
multiplicity `m > 0` of `F x` for all `x` near `x₀`, then it is a simple root of the derivative of
order `m - 1` of `F x`, whose coefficients are again `Cⁿ`. This is the smooth counterpart of
`TauCeti.Polynomial.analyticAt_of_eventually_rootMultiplicity_eq`. A root whose multiplicity jumps,
such as the double root `0` of `z² - x` at `x = 0`, need not be differentiable.

## Main results

* `TauCeti.Polynomial.contDiffAt_eval_of_contDiffAt_coeff`: `(x, z) ↦ F x (z)` is `Cⁿ`.
* `TauCeti.Polynomial.contDiffAt_of_eventually_isRoot`: a continuous simple root is `Cⁿ`.
* `TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`: a continuous root of
  constant positive multiplicity is `Cⁿ`.
-/

public section

open Filter Polynomial Topology

namespace TauCeti.Polynomial

variable {𝕂 : Type*} [RCLike 𝕂] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕂 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] {F : E → 𝕜[X]} {x₀ : E} {d : ℕ}
  {n : WithTop ℕ∞}

/-- A family of polynomials whose coefficients are `Cⁿ` at `x₀`, and whose degree stays at most
`d` near `x₀`, is `Cⁿ` at `(x₀, z₀)` as a function of the parameter and the argument jointly. -/
theorem contDiffAt_eval_of_contDiffAt_coeff
    (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (z₀ : 𝕜) :
    ContDiffAt 𝕂 n (fun v : E × 𝕜 ↦ (F v.1).eval v.2) (x₀, z₀) := by
  have hsum : ContDiffAt 𝕂 n
      (fun v : E × 𝕜 ↦ ∑ i ∈ Finset.range (d + 1), (F v.1).coeff i * v.2 ^ i) (x₀, z₀) :=
    ContDiffAt.sum fun i hi ↦
      ((hF i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).comp (x₀, z₀) contDiffAt_fst).mul
        (contDiffAt_snd.pow i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually hdeg] with v hv
  exact eval_eq_sum_range' (Nat.lt_succ_of_le hv) v.2

/-- **A continuous simple root of a `Cⁿ` family of polynomials is `Cⁿ`.** Let `F` be a family of
polynomials over `𝕜` with coefficients `Cⁿ` at `x₀` over `𝕂`, `n ≠ 0`, and degree at most `d` near
`x₀`. If `r` is continuous at `x₀`, `r x` is a root of `F x` for all `x` near `x₀`, and `r x₀` is
a simple root of `F x₀`, then `r` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_of_eventually_isRoot [CompleteSpace 𝕜] [CompleteSpace E] (hn : n ≠ 0)
    (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) {r : E → 𝕜} (hr : ContinuousAt r x₀)
    (hroot : ∀ᶠ x in 𝓝 x₀, (F x).IsRoot (r x))
    (hsimple : (derivative (F x₀)).eval (r x₀) ≠ 0) : ContDiffAt 𝕂 n r x₀ := by
  set G : E × 𝕜 → 𝕜 := fun v ↦ (F v.1).eval v.2
  have hGc : ContDiffAt 𝕂 n G (x₀, r x₀) := contDiffAt_eval_of_contDiffAt_coeff hF hdeg (r x₀)
  -- The partial derivative in the argument is multiplication by `(F x₀)'(r x₀) ≠ 0`.
  have hpartial : fderiv 𝕂 G (x₀, r x₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜 =
      ((ContinuousLinearEquiv.smulLeft (R₁ := 𝕂) (M₁ := 𝕜) (Units.mk0 _ hsimple) : 𝕜 ≃L[𝕂] 𝕜) :
        𝕜 →L[𝕂] 𝕜) := by
    have h₁ : HasFDerivAt (fun z ↦ G (x₀, z))
        (fderiv 𝕂 G (x₀, r x₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜) (r x₀) :=
      (hGc.differentiableAt hn).hasFDerivAt.comp (r x₀) (hasFDerivAt_prodMk_right x₀ (r x₀))
    have h₂ : HasFDerivAt (fun z ↦ G (x₀, z))
        ((ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜)
          ((derivative (F x₀)).eval (r x₀))).restrictScalars 𝕂) (r x₀) :=
      ((F x₀).hasDerivAt (r x₀)).hasFDerivAt.restrictScalars 𝕂
    rw [h₁.unique h₂]
    ext w
    simp [mul_comm]
  have hinv : (fderiv 𝕂 G (x₀, r x₀) ∘L ContinuousLinearMap.inr 𝕂 E 𝕜).IsInvertible :=
    hpartial ▸ ContinuousLinearMap.isInvertible_equiv
  -- Near `x₀`, the root `r x` is the value of the implicit function of `G = 0`.
  have hG0 : G (x₀, r x₀) = 0 := hroot.self_of_nhds
  refine (hGc.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds hr).eventually
    (hGc.eventually_apply_eq_iff_implicitFunction hn hinv), hroot] with x hx hxr
  exact (hx.1 (hxr.eq_zero.trans hG0.symm)).symm

/-- **A continuous root of constant multiplicity of a `Cⁿ` family of polynomials is `Cⁿ`.** Let
`F` be a family of polynomials over `𝕜` with coefficients `Cⁿ` at `x₀` over `𝕂`, `n ≠ 0`, and
degree at most `d` near `x₀`. If `r` is continuous at `x₀` and `r x` is a root of `F x` of the same
positive multiplicity `m` for all `x` near `x₀`, then `r` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_of_eventually_rootMultiplicity_eq [CompleteSpace 𝕜] [CompleteSpace E]
    (hn : n ≠ 0) (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) {r : E → 𝕜} (hr : ContinuousAt r x₀) {m : ℕ}
    (hm : 0 < m) (hmult : ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) = m) :
    ContDiffAt 𝕂 n r x₀ := by
  have : CharZero 𝕜 := (RingHom.charZero_iff (algebraMap 𝕂 𝕜).injective).1 inferInstance
  -- The derivative of order `m - 1` has `Cⁿ` coefficients and `r x` as a simple root.
  have hcoeff (i : ℕ) : ContDiffAt 𝕂 n (fun x ↦ (derivative^[m - 1] (F x)).coeff i) x₀ := by
    by_cases hi : i + (m - 1) ≤ d
    · simp only [coeff_iterate_derivative, nsmul_eq_mul]
      exact contDiffAt_const.mul (hF _ hi)
    · refine contDiffAt_const (c := (0 : 𝕜)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hdeg] with x hx
      rw [coeff_iterate_derivative,
        coeff_eq_zero_of_natDegree_lt (hx.trans_lt (Nat.lt_of_not_ge hi)), smul_zero]
  have hdegree : ∀ᶠ x in 𝓝 x₀, (derivative^[m - 1] (F x)).natDegree ≤ d :=
    hdeg.mono fun x hx ↦ (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans hx)
  have hroot : ∀ᶠ x in 𝓝 x₀, (derivative^[m - 1] (F x)).IsRoot (r x) := by
    filter_upwards [hmult] with x hx
    apply isRoot_iterate_derivative_of_lt_rootMultiplicity
    rw [hx]
    omega
  have h₀ := hmult.self_of_nhds
  have hne : F x₀ ≠ 0 := by
    intro h
    simp [h] at h₀
    omega
  have hsimple : (derivative (derivative^[m - 1] (F x₀))).eval (r x₀) ≠ 0 := by
    rw [← Function.iterate_succ_apply' derivative (m - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, ← h₀, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ hne)
  exact contDiffAt_of_eventually_isRoot hn (fun i _ ↦ hcoeff i) hdegree hr hroot hsimple

end TauCeti.Polynomial
