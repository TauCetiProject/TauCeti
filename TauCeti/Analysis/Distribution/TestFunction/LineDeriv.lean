/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Directional derivatives of test functions

Mathlib equips the test functions `𝓓(Ω, F)` with the directional derivative `∂_{v}`. This file
evaluates it pointwise as the classical directional derivative, and shows that two directional
derivatives of a test function commute, `∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ)`, because the second
derivative of a smooth function is symmetric. Moving derivatives between the two sides of an
integration-by-parts identity uses exactly this, for instance to show that weak derivatives
commute. Summing over an orthonormal basis, the Laplacian of a test function commutes with every
directional derivative. Finally, a test function `φ` on `Ω` times a function `g` differentiable on
`Ω` obeys the classical product rule for its directional derivatives; with
`TestFunction.exists_coe_eq_smul_of_contDiffOn`, which makes `g φ` a test function, this is what
lets a weak derivative be tested against `g φ` when `g` is only smooth inside `Ω`. On a real inner
product space, the directional derivative of a scalar test function is the pairing with its
gradient. There, for `1 ≤ n`, the product of a scalar `C^n` test function on an open set `U` with a
function that is `C^n` on `U ∩ Ω`, and whose support meets that of the test function only inside
`Ω`, is a `C^n` test function on `Ω` whose gradient obeys the product rule. Mathlib defines `∂_{v}`
and the Laplacian only for smooth test functions, but `lineDerivCLM` for every pair of smoothness
indices; the statements about `lineDerivCLM`, the classical derivatives and the products are for
`C^n` test functions `𝓓^{n}(Ω, F)`, with `n` as large as they need.

## Main declarations

* `TestFunction.lineDerivOp_apply`: `∂_{v} φ` is the classical directional derivative of `φ`,
  and `TestFunction.hasLineDerivAt_lineDerivOp`: `φ` has line derivative `∂_{v} φ x` at `x`.
* `TestFunction.lineDerivOp_apply_eq_fderiv`, `TestFunction.coe_lineDerivOp_eq_fderiv`:
  `∂_{v} φ x = Dφ(x) v`.
* `TestFunction.tsupport_lineDerivOp_subset`: `∂_{v} φ` is supported in the support of `φ`.
* `TestFunction.lineDerivOp_eq_zero_iff`: in a nonzero direction, the derivative of a test
  function vanishes exactly when the test function does.
* `TestFunction.norm_iteratedFDeriv_lineDerivOp_le`: the derivatives of order at most `r` of
  `∂_{v} φ` are bounded by `‖v‖` times a bound on those of order at most `r + 1` of `φ`.
* `TestFunction.lineDerivOp_one_apply_eq_deriv`: on the real line, `∂_{1} φ` is the derivative
  of `φ`.
* `TestFunction.intervalIntegral_lineDerivOp_one_eq_sub`,
  `TestFunction.intervalIntegral_eq_sub_of_ae_eq_lineDerivOp_one`: the fundamental theorem of
  calculus for a test function on the real line, `∫ s in a..b, ∂_{1} φ s = φ b - φ a`.
* `TestFunction.coe_iterate_lineDerivOp_one`: repeated derivatives on the real line agree with
  the iterates of the ordinary derivative.
* `TestFunction.im_lineDerivOp_ofReal_apply_ofReal`: in the plane, a derivative along a real
  direction of a complex test function real on the real axis is real there.
* `TestFunction.lineDeriv_eq_fderiv`: the classical directional derivative of a `C^n` test
  function, `1 ≤ n`, is its Fréchet derivative in that direction.
* `TestFunction.lineDerivCLM_postcompCLM`: directional derivatives commute with postcomposition
  by a continuous linear map.
* `TestFunction.iteratedLineDerivOp_postcompCLM`: so do iterated directional derivatives.
* `TestFunction.fderiv_postcompCLM_apply`: the Fréchet derivative of the composition of a `C^n` test
  function, `1 ≤ n`, with a continuous linear map.
* `TestFunction.lineDerivCLM_lineDerivCLM_apply`: `∂_{v} (∂_{w} φ) x = D²φ(x) v w`, for a `C^n`
  test function `φ` differentiated through `C^k` and `C^l` test functions with `k + 1 ≤ n` and
  `l + 1 ≤ k`.
* `TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv`: an iterated directional derivative
  is the iterated Fréchet derivative evaluated on the directions.
* `TestFunction.lineDerivOp_comm` and `TestFunction.lineDeriv_lineDerivOp_comm`: directional
  derivatives of test functions commute.
* `TestFunction.iteratedLineDerivOp_lineDerivOp_comm`: a directional derivative of a test function
  commutes with an iterated one.
* `TestFunction.lineDeriv_lineDerivOp_eq_fderiv_fderiv`: the classical directional derivative of
  `∂_{v} φ` in the direction `w` is `D²φ(x) v w`.
* `TestFunction.lineDerivOp_left_add_lineDerivOp_left_add`: expands `∂_{v + w} (∂_{v + w} φ)`.
* `TestFunction.integral_lineDerivOp_left_add_lineDerivOp_left_add_smul`: the same expansion for
  the second distributional derivative of a locally integrable function.
* `TestFunction.norm_lineDerivOp_lineDerivOp_le_of_eq_comp`: a bound for the second derivatives of a
  test function that is the composite of a function with a continuous affine map.
* `TestFunction.lineDerivOp_laplacianCLM`: the Laplacian of test functions commutes with
  directional derivatives.
* `TestFunction.lineDeriv_fun_smul_of_differentiableOn`: the product of a `C^n` test function on
  `Ω`, `1 ≤ n`, with a function differentiable on `Ω`, valued in a normed ring that is a real
  normed space and acts continuously, obeys the product rule.
* `TestFunction.lineDerivOp_smulLeftCLM_apply`: the product rule for the multiplication
  `TestFunction.smulLeftCLM` of a test function by a smooth function, and
  `TestFunction.lineDerivOp_smulLeftCLM`: the same rule as an equality of test functions.
* `TestFunction.sum_lineDerivCLM_lineDerivCLM_apply`: summing the second directional derivatives
  of a `C^n` test function along an orthonormal basis, taken through `C^k` and `C^l` test
  functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluates pointwise to its classical Laplacian.
* `TestFunction.laplacianCLM_apply`: the test-function Laplacian agrees pointwise with the
  classical Laplacian.
* `TestFunction.integrable_laplacian_smul`: `x ↦ Δφ(x) • u x` is integrable for a `C^n` test
  function `φ` on `Ω` with `2 ≤ n` when `u` is locally integrable on `Ω`.
* `TestFunction.norm_integral_laplacian_smul_le_mul_setIntegral_norm`: the pairing
  `∫ Δψ • u` of a `C^n` test function `ψ` with a locally integrable `u` has norm at most
  `sup |Δψ| ∫_{tsupport ψ} ‖u‖`.
* `TestFunction.lineDerivCLM_apply_eq_inner`: `∂_{v} φ x = ⟪v, ∇φ x⟫` for a scalar `C^n` test
  function `φ`, with the derivative taken as a `C^k` test function, `k + 1 ≤ n`.
* `TauCeti.exists_testFunction_mul`: for a `C^n` test function `φ` on `U`, `1 ≤ n`, and `ζ` that
  is `C^n` on `U ∩ Ω` with `tsupport ζ ∩ tsupport φ ⊆ Ω`, the product `ζ φ` is a `C^n` test
  function on `Ω` with gradient `ζ ∇φ + φ ∇ζ`.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- The directional derivative of a test function is its classical directional derivative. -/
@[simp]
theorem lineDerivOp_apply (φ : 𝓓(Ω, F)) (v x : E) : ∂_{v} φ x = lineDeriv ℝ φ x v :=
  lineDerivCLM_apply_of_le le_top

/-- A test function has line derivative `∂_{v} φ x` at every point `x` in every direction `v`. -/
theorem hasLineDerivAt_lineDerivOp (φ : 𝓓(Ω, F)) (v x : E) :
    HasLineDerivAt ℝ φ (∂_{v} φ x) x v := by
  rw [lineDerivOp_apply]
  exact (φ.contDiff.differentiable (by simp) x).lineDifferentiableAt.hasLineDerivAt

/-- The derivative of the restriction `t ↦ ψ (y + t • e)` of a test function to a line is the
directional derivative of `ψ` along the line. This holds at every smoothness `n` and for every
codomain, with both sides `0` when the restriction `s ↦ ψ (y + s • e)` is not differentiable at
`t`. This is not a simp lemma, since `lineTestFunction_apply` rewrites its left-hand side: `simp`
only exposes the derivative `deriv (fun s => ψ (y + s • e)) t` of the line restriction, and
`TauCeti.deriv_comp_add_smul_eq_lineDeriv` must then be supplied explicitly, as in
`simp [TauCeti.deriv_comp_add_smul_eq_lineDeriv]`. -/
theorem deriv_lineTestFunction {n : ℕ∞} (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) (t : ℝ) :
    deriv (ψ.lineTestFunction y e he) t = lineDeriv ℝ ψ (y + t • e) e := by
  rw [lineTestFunction_apply]
  exact TauCeti.deriv_comp_add_smul_eq_lineDeriv (ψ : E → F) y e t

/-- The directional derivative of a test function is its Fréchet derivative applied to the
direction. -/
theorem lineDerivOp_apply_eq_fderiv (φ : 𝓓(Ω, F)) (v x : E) : ∂_{v} φ x = fderiv ℝ φ x v := by
  rw [lineDerivOp_apply, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]

/-- The underlying function of a directional derivative of a test function is its Fréchet
derivative applied to the direction. -/
theorem coe_lineDerivOp_eq_fderiv (φ : 𝓓(Ω, F)) (v : E) :
    ⇑(∂_{v} φ : 𝓓(Ω, F)) = fun x ↦ fderiv ℝ (φ : E → F) x v :=
  funext (lineDerivOp_apply_eq_fderiv φ v)

/-- A directional derivative of a test function is supported in the support of the function. -/
theorem tsupport_lineDerivOp_subset (φ : 𝓓(Ω, F)) (v : E) :
    tsupport (∂_{v} φ : 𝓓(Ω, F)) ⊆ tsupport φ := by
  rw [coe_lineDerivOp_eq_fderiv]
  exact tsupport_fderiv_apply_subset ℝ v

/-- The derivative of a test function in a nonzero direction `v` vanishes exactly when the test
function does: a compactly supported function whose derivative along `v` vanishes identically is
zero. -/
theorem lineDerivOp_eq_zero_iff {φ : 𝓓(Ω, F)} {v : E} (hv : v ≠ 0) : ∂_{v} φ = 0 ↔ φ = 0 := by
  refine ⟨fun h0 ↦ ext fun x ↦ φ.hasCompactSupport.eq_zero_of_fderiv_apply_eq_zero (𝕂 := ℝ)
    (φ.contDiff.differentiable (by simp)) hv
    (fun w ↦ by rw [← lineDerivOp_apply_eq_fderiv, h0, zero_apply]) x, fun h ↦ ?_⟩
  rw [h, lineDerivOp_zero]

/-- The derivatives of order at most `r` of `∂_v φ` are bounded by `‖v‖` times a bound on the
derivatives of order at most `r + 1` of `φ`. -/
theorem norm_iteratedFDeriv_lineDerivOp_le (φ : 𝓓(Ω, F)) (v : E) {r : ℕ} {B : ℝ}
    (hB : ∀ i ≤ r + 1, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ B) :
    ∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i (∂_{v} φ : 𝓓(Ω, F)) y‖ ≤ ‖v‖ * B := by
  rw [coe_lineDerivOp_eq_fderiv]
  exact fun i hi y ↦ (φ.contDiff.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le (by simp) hB v i
    hi y).trans_eq (mul_comm _ _)

/-- On the real line, the directional derivative of a test function in the direction `1` is its
derivative. -/
theorem lineDerivOp_one_apply_eq_deriv {Ω : Opens ℝ} (φ : 𝓓(Ω, F)) (x : ℝ) :
    ∂_{(1 : ℝ)} φ x = deriv φ x := by
  rw [lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- **The fundamental theorem of calculus for a test function on the real line.** -/
theorem intervalIntegral_lineDerivOp_one_eq_sub [CompleteSpace F] {Ω : Opens ℝ} (φ : 𝓓(Ω, F))
    (a b : ℝ) : ∫ s in a..b, ∂_{(1 : ℝ)} φ s = φ b - φ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
    rw [lineDerivOp_one_apply_eq_deriv]
    exact (φ.contDiff.differentiable (by simp) s).hasDerivAt)
    ((∂_{(1 : ℝ)} φ : 𝓓(Ω, F)).continuous.intervalIntegrable a b)

/-- **The fundamental theorem of calculus for a test function on the real line**, for a function
almost everywhere equal to the derivative `∂_{1} φ`. -/
theorem intervalIntegral_eq_sub_of_ae_eq_lineDerivOp_one [CompleteSpace F] {Ω : Opens ℝ}
    {g : ℝ → F} {φ : 𝓓(Ω, F)} (h : g =ᵐ[MeasureTheory.volume] ⇑(∂_{(1 : ℝ)} φ : 𝓓(Ω, F)))
    (a b : ℝ) : ∫ s in a..b, g s = φ b - φ a := by
  rw [intervalIntegral.integral_congr_ae (h.mono fun s hs _ ↦ hs)]
  exact intervalIntegral_lineDerivOp_one_eq_sub φ a b

/-- Iterating the directional derivative in direction `1` on a real-line test function
agrees with iterating its ordinary derivative. -/
@[simp]
theorem coe_iterate_lineDerivOp_one {Ω : Opens ℝ} (φ : 𝓓(Ω, F)) (n : ℕ) :
    ⇑((LineDeriv.lineDerivOp (1 : ℝ))^[n] φ) = deriv^[n] (φ : ℝ → F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (funext (lineDerivOp_one_apply_eq_deriv _)).trans (congrArg deriv ih)

/-- In the plane, the derivative along a real direction of a complex test function real on the
real axis is real on the real axis. -/
theorem im_lineDerivOp_ofReal_apply_ofReal {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ))
    (hφ : ∀ x : ℝ, (φ (x : ℂ)).im = 0) (v x : ℝ) :
    ((∂_{(v : ℂ)} φ : 𝓓(Ω, ℂ)) (x : ℂ)).im = 0 := by
  rw [lineDerivOp_apply_eq_fderiv]
  have hd : HasFDerivAt (φ : ℂ → ℂ) (fderiv ℝ (φ : ℂ → ℂ) x) x :=
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ ↦ ((x + t * v : ℝ) : ℂ)) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x).ofReal_comp
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp))
  have h0 := him.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simpa using hφ (x + t * v)))
  simpa using h0

/-- The underlying function of a directional derivative of a `C^n` test function, taken as a `C^k`
test function with `k + 1 ≤ n`, is its classical directional derivative. -/
@[simp]
theorem coe_lineDerivCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n k : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hk : k + 1 ≤ n) (v : E) :
    ⇑(lineDerivCLM 𝕜 v φ : 𝓓^{k}(Ω, F)) = fun x ↦ lineDeriv ℝ (φ : E → F) x v :=
  funext fun _ ↦ lineDerivCLM_apply_of_le hk

/-- The classical directional derivative of a `C^n` test function with `1 ≤ n` is its Fréchet
derivative evaluated in that direction. -/
theorem lineDeriv_eq_fderiv {n : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (x v : E) :
    lineDeriv ℝ (φ : E → F) x v = fderiv ℝ (φ : E → F) x v :=
  (φ.contDiff.differentiable (mod_cast (zero_lt_one.trans_le hn).ne') x).lineDeriv_eq_fderiv

/-- Directional derivatives of test functions commute with postcomposition by a continuous linear
map, at every pair of orders. -/
theorem lineDerivCLM_postcompCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {n k : ℕ∞} {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [IsScalarTower ℝ 𝕜 F'] (L : F →L[𝕜] F') (v : E)
    (φ : 𝓓^{n}(Ω, F)) :
    (lineDerivCLM 𝕜 v (postcompCLM L φ) : 𝓓^{k}(Ω, F')) = postcompCLM L (lineDerivCLM 𝕜 v φ) := by
  ext x
  simp only [lineDerivCLM_eq_fderivCLM, fderivCLM_apply, postcompCLM_apply, Function.comp_apply]
  split_ifs with hk
  · have hn : (n : WithTop ℕ∞) ≠ 0 := by
      have : (0 : ℕ∞) < n := (add_pos_of_right zero_lt_one k).trans_le hk
      exact_mod_cast this.ne'
    have hφ : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable hn).differentiableAt
    have hL := ((L.restrictScalars ℝ).hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.coe_restrictScalars'] at hL
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  · simp

/-- The derivative of a `C^n` test function, `1 ≤ n`, composed with a continuous linear map. -/
theorem fderiv_postcompCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {n : ℕ∞} {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [IsScalarTower ℝ 𝕜 F'] (hn : 1 ≤ n) (L : F →L[𝕜] F')
    (φ : 𝓓^{n}(Ω, F)) (x v : E) :
    fderiv ℝ (postcompCLM L φ : E → F') x v = L (fderiv ℝ (φ : E → F) x v) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have h := (L.restrictScalars ℝ).fderiv_comp_left (φ.contDiff.differentiable hn0 x)
  rw [ContinuousLinearMap.coe_restrictScalars'] at h
  rw [postcompCLM_apply, h, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']

/-- Iterated directional derivatives of test functions commute with postcomposition by a
continuous linear map. -/
theorem iteratedLineDerivOp_postcompCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [IsScalarTower ℝ 𝕜 F'] (L : F →L[𝕜] F') {k : ℕ}
    (m : Fin k → E) (φ : 𝓓(Ω, F)) :
    ∂^{m} (postcompCLM L φ) = postcompCLM L (∂^{m} φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      lineDerivOp_eq_lineDerivCLM 𝕜, lineDerivOp_eq_lineDerivCLM 𝕜, lineDerivCLM_postcompCLM]

/-- An iterated directional derivative of a test function is its iterated Fréchet derivative
evaluated on the directions. This is the test-function counterpart of Mathlib's
`SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv`, with the same proof. -/
theorem iteratedLineDerivOp_apply_eq_iteratedFDeriv (φ : 𝓓(Ω, F)) {k : ℕ} (m : Fin k → E)
    (x : E) : ∂^{m} φ x = iteratedFDeriv ℝ k φ x m := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedLineDerivOp_succ_left, lineDerivOp_apply_eq_fderiv, iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply
        ((φ.contDiff.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k)) x)]
    simp only [funext (ih (Fin.tail m))]

/-- Two classical directional derivatives of a `C^n` test function with `2 ≤ n` agree with its
iterated Fréchet derivatives evaluated in those directions. -/
theorem lineDeriv_lineDeriv_eq_fderiv_fderiv {n : ℕ∞} (φ : 𝓓^{n}(Ω, F)) (hn : 2 ≤ n)
    (v w x : E) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → F) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → F) y v) x w := by
  simp_rw [φ.lineDeriv_eq_fderiv (one_le_two.trans hn)]
  exact (((φ.contDiff.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 (one_add_one_eq_two.trans_le hn))).clm_apply
    contDiff_const).differentiable one_ne_zero x).lineDeriv_eq_fderiv

/-- Two directional derivatives of a `C^n` test function, taken through `C^k` and `C^l` test
functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluate to its second Fréchet derivative:
`∂_{v} (∂_{w} φ) x = D²φ(x) v w`. -/
theorem lineDerivCLM_lineDerivCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n k l : ℕ∞} (φ : 𝓓^{n}(Ω, F))
    (hk : k + 1 ≤ n) (hl : l + 1 ≤ k) (v w x : E) :
    (lineDerivCLM 𝕜 v (lineDerivCLM 𝕜 w φ : 𝓓^{k}(Ω, F)) : 𝓓^{l}(Ω, F)) x =
      fderiv ℝ (fderiv ℝ (φ : E → F)) x v w := by
  have hn : 2 ≤ n := by
    calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
      _ ≤ k + 1 := add_le_add_left (le_add_self.trans hl) 1
      _ ≤ n := hk
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ : E → F)) x :=
    (φ.contDiff.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 (one_add_one_eq_two.trans_le hn))).differentiable one_ne_zero x
  rw [coe_lineDerivCLM _ hl, coe_lineDerivCLM φ hk]
  dsimp only
  rw [lineDeriv_lineDeriv_eq_fderiv_fderiv φ hn]
  simp [fderiv_clm_apply hd (differentiableAt_const _)]

/-- **Directional derivatives of test functions commute.** -/
theorem lineDerivOp_comm (φ : 𝓓(Ω, F)) (v w : E) : ∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ) := by
  ext x
  simp only [lineDerivOp_eq_lineDerivCLM ℝ]
  rw [lineDerivCLM_lineDerivCLM_apply φ le_top le_top,
    lineDerivCLM_lineDerivCLM_apply φ le_top le_top]
  exact ((φ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w

/-- **A directional derivative of a test function commutes with an iterated one.** -/
theorem iteratedLineDerivOp_lineDerivOp_comm {n : ℕ} (φ : 𝓓(Ω, F)) (v : Fin n → E) (w : E) :
    (∂^{v} (∂_{w} φ) : 𝓓(Ω, F)) = ∂_{w} (∂^{v} φ : 𝓓(Ω, F)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih, lineDerivOp_comm]

/-- The classical directional derivative of `∂_{v} φ` in the direction `w` is that of `∂_{w} φ`
in the direction `v`. -/
theorem lineDeriv_lineDerivOp_comm (φ : 𝓓(Ω, F)) (v w x : E) :
    lineDeriv ℝ (∂_{v} φ : 𝓓(Ω, F)) x w = lineDeriv ℝ (∂_{w} φ : 𝓓(Ω, F)) x v := by
  rw [← lineDerivOp_apply, ← lineDerivOp_apply, lineDerivOp_comm]

/-- The classical directional derivative of `∂_{v} φ` in the direction `w` is the second Fréchet
derivative `D²φ(x) v w`. -/
theorem lineDeriv_lineDerivOp_eq_fderiv_fderiv (φ : 𝓓(Ω, F)) (v w x : E) :
    lineDeriv ℝ (∂_{v} φ : 𝓓(Ω, F)) x w = fderiv ℝ (fderiv ℝ (φ : E → F)) x v w := by
  rw [lineDeriv_lineDerivOp_comm, ← lineDerivOp_apply, lineDerivOp_eq_lineDerivCLM ℝ,
    lineDerivOp_eq_lineDerivCLM ℝ, lineDerivCLM_lineDerivCLM_apply φ le_top le_top]

/-- Expanding the second derivative of a test function in the direction `v + w`. -/
theorem lineDerivOp_left_add_lineDerivOp_left_add (φ : 𝓓(Ω, F)) (v w : E) :
    ∂_{v + w} (∂_{v + w} φ) = ∂_{v} (∂_{v} φ) + (2 : ℝ) • ∂_{v} (∂_{w} φ) + ∂_{w} (∂_{w} φ) := by
  simp only [lineDerivOp_add, lineDerivOp_left_add, φ.lineDerivOp_comm w v, two_smul]
  abel

open MeasureTheory in
/-- Expanding the second distributional derivative of a locally integrable function in the direction
`v + w`. -/
theorem integral_lineDerivOp_left_add_lineDerivOp_left_add_smul [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} (φ : 𝓓(Ω, ℝ)) {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) (v w : E) :
    ∫ x, ∂_{v + w} (∂_{v + w} φ) x • u x ∂μ = ∫ x, ∂_{v} (∂_{v} φ) x • u x ∂μ +
      (2 : ℝ) • ∫ x, ∂_{v} (∂_{w} φ) x • u x ∂μ + ∫ x, ∂_{w} (∂_{w} φ) x • u x ∂μ := by
  have hint (χ : 𝓓(Ω, ℝ)) : Integrable (fun x => χ x • u x) μ := χ.integrable_smul hu
  simp only [lineDerivOp_left_add_lineDerivOp_left_add, _root_.add_apply, _root_.smul_apply,
    add_smul, smul_assoc]
  have h2 := (hint (∂_{v} (∂_{w} φ))).fun_smul (2 : ℝ)
  rw [integral_add ((hint _).fun_add h2) (hint _), integral_add (hint _) h2, integral_smul]

/-- If a test function is the composite of `χ` with a continuous affine map `g`, `χ` is `C^2` at
`g x`, and the second derivative of `χ` at `g x` is bounded by `D`, then
`‖∂_v ∂_w φ x‖ ≤ D * ‖g.contLinear v‖ * ‖g.contLinear w‖`. -/
theorem norm_lineDerivOp_lineDerivOp_le_of_eq_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (φ : 𝓓(Ω, F)) {χ : G → F} {g : E →ᴬ[ℝ] G} (hφ : ⇑φ = χ ∘ g) {x : E}
    (hχ : ContDiffAt ℝ 2 χ (g x)) {D : ℝ} (hD : ‖iteratedFDeriv ℝ 2 χ (g x)‖ ≤ D) (v w : E) :
    ‖∂_{v} (∂_{w} φ) x‖ ≤ D * ‖g.contLinear v‖ * ‖g.contLinear w‖ := by
  have h2 : fderiv ℝ (fderiv ℝ φ) x v w = iteratedFDeriv ℝ 2 φ x ![v, w] := by
    simp [iteratedFDeriv_two_apply]
  have h : ∂_{v} (∂_{w} φ) x = iteratedFDeriv ℝ 2 χ (g x) fun i => g.contLinear (![v, w] i) := by
    rw [lineDerivOp_comm, lineDerivOp_apply, lineDeriv_lineDerivOp_eq_fderiv_fderiv,
      h2, hφ, g.iteratedFDeriv_comp_right hχ le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [h]
  refine ((iteratedFDeriv ℝ 2 χ (g x)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_two, ← mul_assoc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  gcongr

/-! ### Multiplication by a function differentiable on `Ω` -/

/-- **The product rule for a `C^n` test function, `1 ≤ n`, times a function differentiable on
`Ω`**: `∂_v (g φ) = g ∂_v φ + (∂_v g) φ` at every point of `E`. Off `tsupport φ` both sides vanish,
so nothing is needed of `g` outside `Ω`. The function `g` may take values in any normed ring that
is a real normed space and acts continuously on `F`, as in
`TestFunction.exists_coe_eq_smul_of_contDiffOn`. -/
theorem lineDeriv_fun_smul_of_differentiableOn {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    [Module R F] [ContinuousSMul R F] {g : E → R} (hg : DifferentiableOn ℝ g Ω) {n : ℕ∞}
    (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (x v : E) :
    lineDeriv ℝ (fun y => g y • φ y) x v = g x • lineDeriv ℝ φ x v + fderiv ℝ g x v • φ x := by
  have hφx : DifferentiableAt ℝ φ x :=
    φ.contDiff.differentiable (mod_cast (zero_lt_one.trans_le hn).ne') x
  by_cases hx : x ∈ tsupport φ
  · have hgx : DifferentiableAt ℝ g x :=
      hg.differentiableAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))
    -- Scalar multiplication is a continuous real-bilinear map, so the product rule applies.
    have h := (((ContinuousLinearMap.lsmulReal R F).hasFDerivAt_of_bilinear hgx.hasFDerivAt
      hφx.hasFDerivAt).hasLineDerivAt v)
    simp only [ContinuousLinearMap.lsmulReal_apply] at h
    rw [h.lineDeriv, hφx.lineDeriv_eq_fderiv]
    simp
  · -- Off `tsupport φ`, the functions `φ` and `g φ` and their derivatives vanish.
    have hx' : x ∉ tsupport fun y => g y • φ y := fun h ↦ hx (tsupport_smul_subset_right g φ h)
    rw [TauCeti.lineDeriv_of_notMem_tsupport hx', TauCeti.lineDeriv_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport hx, smul_zero, smul_zero, add_zero]

/-- **The product rule for `TestFunction.smulLeftCLM`**: for a smooth `g`, the directional
derivative of the test function `g φ` is `∂_v (g φ) = g ∂_v φ + (∂_v g) φ`. -/
theorem lineDerivOp_smulLeftCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓(Ω, F)) (v x : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g φ) x = g x • ∂_{v} φ x + fderiv ℝ g x v • φ x := by
  rw [lineDerivOp_apply, smulLeftCLM_apply hg, lineDerivOp_apply,
    lineDeriv_fun_smul_of_differentiableOn (hg.differentiable (by simp)).differentiableOn φ le_top]

/-- **The product rule for `TestFunction.smulLeftCLM`**, as an equality of test functions: for a
smooth `g`, `∂_v (g φ) = g ∂_v φ + (∂_v g) φ`. -/
theorem lineDerivOp_smulLeftCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g φ) =
      smulLeftCLM Ω F ⊤ g (∂_{v} φ) + smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ g x v) φ := by
  have hdg : ContDiff ℝ ∞ fun x ↦ fderiv ℝ g x v :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  ext x
  rw [lineDerivOp_smulLeftCLM_apply hg, add_apply, smulLeftCLM_apply_apply (n := ⊤) hg,
    smulLeftCLM_apply_apply (n := ⊤) hdg]

end TestFunction

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- **The Laplacian of test functions commutes with directional derivatives**:
`∂_{v} (Δφ) = Δ (∂_{v} φ)`. -/
theorem lineDerivOp_laplacianCLM (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (laplacianCLM ℝ E 𝓓(Ω, F) φ) = laplacianCLM ℝ E 𝓓(Ω, F) (∂_{v} φ) := by
  simp only [laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E), lineDerivOp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivOp_comm, lineDerivOp_comm φ v]

open Laplacian in
/-- Summing the second directional derivatives of a `C^n` test function along an orthonormal basis,
taken through `C^k` and `C^l` test functions with `k + 1 ≤ n` and `l + 1 ≤ k`, evaluates pointwise
to its classical Laplacian. -/
theorem sum_lineDerivCLM_lineDerivCLM_apply {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] [Fintype ι] {n k l : ℕ∞}
    (φ : 𝓓^{n}(Ω, F)) (hk : k + 1 ≤ n) (hl : l + 1 ≤ k) (b : OrthonormalBasis ι ℝ E) (x : E) :
    (∑ i, (lineDerivCLM 𝕜 (b i) (lineDerivCLM 𝕜 (b i) φ : 𝓓^{k}(Ω, F)) : 𝓓^{l}(Ω, F))) x =
      Δ (φ : E → F) x := by
  simpa only [sum_apply, lineDerivCLM_lineDerivCLM_apply φ hk hl] using
    (TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b (φ : E → F) x).symm

open InnerProductSpace Laplacian in
/-- The test-function Laplacian agrees pointwise with the classical Laplacian. -/
@[simp]
theorem laplacianCLM_apply (φ : 𝓓(Ω, F)) (x : E) :
    (laplacianCLM ℝ E (𝓓(Ω, F)) φ) x = Δ (φ : E → F) x := by
  simpa only [laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E), lineDerivOp_eq_lineDerivCLM ℝ] using
    φ.sum_lineDerivCLM_lineDerivCLM_apply (𝕜 := ℝ) le_top le_top (stdOrthonormalBasis ℝ E) x

open MeasureTheory InnerProductSpace Laplacian in
/-- The Laplacian of a `C^n` test function on `Ω`, `2 ≤ n`, scales a function locally integrable on
`Ω` to a globally integrable one. -/
theorem integrable_laplacian_smul [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {n : ℕ∞} (φ : 𝓓^{n}(Ω, ℝ)) (hn : 2 ≤ n) {u : E → F} (hu : LocallyIntegrableOn u Ω μ) :
    Integrable (fun x ↦ Δ (φ : E → ℝ) x • u x) μ := by
  let b := stdOrthonormalBasis ℝ E
  simpa only [φ.sum_lineDerivCLM_lineDerivCLM_apply (𝕜 := ℝ)
      (one_add_one_eq_two.trans_le hn) (zero_add 1).le b] using
    (∑ i, (lineDerivCLM ℝ (b i) (lineDerivCLM ℝ (b i) φ : 𝓓^{1}(Ω, ℝ)) :
      𝓓^{0}(Ω, ℝ))).integrable_smul hu

open MeasureTheory InnerProductSpace Laplacian in
/-- The pairing of a function `u` locally integrable on `Ω` with the Laplacian of a `C^n` test
function `ψ` on `Ω` has norm at most a bound `C` for `|Δψ|` times the integral of `‖u‖` over the
support of `ψ`. -/
theorem norm_integral_laplacian_smul_le_mul_setIntegral_norm [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {n : ℕ∞} (ψ : 𝓓^{n}(Ω, ℝ)) {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) {C : ℝ} (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    ‖∫ x, Δ (ψ : E → ℝ) x • u x ∂μ‖ ≤ C * ∫ x in tsupport (ψ : E → ℝ), ‖u x‖ ∂μ := by
  have hK : IsCompact (tsupport (ψ : E → ℝ)) := ψ.hasCompactSupport.isCompact
  have hCu : IntegrableOn (fun x ↦ C * ‖u x‖) (tsupport (ψ : E → ℝ)) μ :=
    (hu.integrableOn_compact_subset ψ.tsupport_subset hK).norm.const_mul C
  rw [← integral_const_mul, ← integral_indicator hK.measurableSet]
  refine norm_integral_le_of_norm_le (hCu.integrable_indicator hK.measurableSet)
    (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (ψ : E → ℝ)
  · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hx, TauCeti.laplacian_of_notMem_tsupport hx, zero_smul, norm_zero]

end TestFunction

namespace TestFunction

open TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

/-- The directional derivative along `v` of a `C^n` test function, taken as a `C^k` test function
with `k + 1 ≤ n`, is the pairing of `v` with its gradient. -/
theorem lineDerivCLM_apply_eq_inner {n k : ℕ∞} (phi : 𝓓^{n}(Ω, ℝ)) (hk : k + 1 ≤ n) (v x : E) :
    (lineDerivCLM ℝ v phi : 𝓓^{k}(Ω, ℝ)) x = ⟪v, ∇ (phi : E → ℝ) x⟫_ℝ := by
  rw [lineDerivCLM_apply_of_le hk, real_inner_comm, gradient,
    InnerProductSpace.toDual_symm_apply, phi.lineDeriv_eq_fderiv (le_add_self.trans hk)]

end TestFunction

namespace TauCeti

open TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

/-- The product `ζ φ` of a `C^n` test function `φ` on `U`, `1 ≤ n`, with a function `ζ` that is
`C^n` on `U ∩ Ω` is a `C^n` test function on `Ω`, with gradient `ζ ∇φ + φ ∇ζ`, provided the supports
of `ζ` and `φ` meet only inside `Ω`, that is, `tsupport ζ ∩ tsupport φ ⊆ Ω`. -/
theorem exists_testFunction_mul {n : ℕ∞} {U : Opens E} {ζ : E → ℝ} (hn : 1 ≤ n)
    (hζ : ContDiffOn ℝ n ζ ((U : Set E) ∩ Ω)) (phi : 𝓓^{n}(U, ℝ))
    (hts : tsupport ζ ∩ tsupport phi ⊆ Ω) :
    ∃ psi : 𝓓^{n}(Ω, ℝ), (psi : E → ℝ) = (fun x => ζ x * phi x) ∧
      ∀ x, ∇ (psi : E → ℝ) x = ζ x • ∇ (phi : E → ℝ) x + phi x • ∇ ζ x := by
  have hV : IsOpen ((U : Set E) ∩ Ω) := U.isOpen.inter Ω.isOpen
  have hsub {x : E} (hx : x ∈ tsupport ζ ∩ tsupport phi) : x ∈ (U : Set E) ∩ Ω :=
    ⟨phi.tsupport_subset hx.2, hts hx⟩
  have hsupp : tsupport (fun x => ζ x * phi x) ⊆ tsupport ζ ∩ tsupport phi := fun _ hx ↦
    ⟨tsupport_mul_subset_left hx, tsupport_mul_subset_right hx⟩
  refine ⟨⟨fun x => ζ x * phi x, (hζ.mul phi.contDiff.contDiffOn).contDiff_of_tsupport_subset hV
    (hsupp.trans fun _ ↦ hsub), phi.hasCompactSupport.mul_left, hsupp.trans hts⟩,
    TestFunction.coe_mk, fun x => ?_⟩
  rw [TestFunction.coe_mk]
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_add, map_smul]
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := mod_cast (zero_lt_one.trans_le hn).ne'
  by_cases hx : x ∈ tsupport ζ ∩ tsupport phi
  · exact fderiv_fun_mul ((hζ.differentiableOn hn0).differentiableAt (hV.mem_nhds (hsub hx)))
      (phi.contDiff.differentiable hn0 x)
  -- Off `tsupport ζ ∩ tsupport φ`, one factor and the product vanish near `x`.
  have hx' : x ∉ tsupport (fun x => ζ x * phi x) := fun h ↦ hx (hsupp h)
  rw [fderiv_of_notMem_tsupport ℝ hx']
  rcases not_and_or.1 hx with h | h <;>
    simp [fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h]

end TauCeti
