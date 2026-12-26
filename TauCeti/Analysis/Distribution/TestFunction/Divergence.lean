/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Translation
public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.Analysis.Calculus.FDeriv.Smul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# The divergence of a test vector field

For an open set `Ω` of a finite-dimensional real normed space `E`, a test vector field
`φ ∈ 𝓓(Ω, E)` has divergence `div φ = tr (Dφ)`, which is again a test function on `Ω`. This file
packages the divergence as a continuous linear map `𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ)`, in the style of
Mathlib's `TestFunction.fderivCLM`, and expands it in the coordinates of any finite basis.
The kernel of this map is the submodule of solenoidal test vector fields.

The divergence of test vector fields is the operator dual to the distributional gradient: the
total variation of a function and the perimeter of a set are suprema of the pairings
`∫ u div φ` over test vector fields `φ` with `‖φ‖ ≤ 1`.

## Main declarations

* `TestFunction.divergenceCLM`: the divergence `𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ)`.
* `TestFunction.divergenceCLM_apply`: pointwise, it is the trace of the Fréchet derivative.
* `TestFunction.solenoidalSubmodule`: the kernel of `divergenceCLM` on test vector fields.
* `TestFunction.mem_solenoidalSubmodule_iff`: membership means that the bundled divergence vanishes.
* `TestFunction.divergenceCLM_monoCLM`: the divergence commutes with extending a test vector
  field from `Ω'` to a larger open set `Ω`.
* `TestFunction.divergenceCLM_postcompCLM_toSpanSingleton`: the divergence of the vector field
  `φ v` is the directional derivative `∂_v φ`.
* `TestFunction.divergenceCLM_apply_eq_deriv`: on the real line, the divergence of a test
  function is its derivative.
* `TestFunction.divergenceCLM_lineTestFunction`: the divergence of the restriction of a scalar
  test function to a line is its directional derivative along the line.
* `TestFunction.divergenceCLM_apply_eq_sum`: in a basis `b`, it is the sum of the derivatives of
  the coordinate functions `b.repr (φ ·) i` in the directions `b i`.
* `TestFunction.divergenceCLM_apply_eq_sum_inner`: in an orthonormal basis `b` of an inner product
  space, it is `∑ i, ⟪b i, ∂_{b i} φ⟫`.
* `TestFunction.sliceRight_lineDerivOp_prod_zero_mem_solenoidalSubmodule`: if the slices
  `y ↦ Φ (x, y)` of a test field on a product are divergence-free, so are those of `∂_{(v, 0)} Φ`.
* `TauCeti.divergenceCLM_translateTestFunction`: the divergence of a translated test vector field
  is the translate of its divergence.
* `TauCeti.integral_divergenceCLM_mul_congr_ae`: the pairing `∫ u div φ` only depends on `u`
  almost everywhere on `Ω`.
* `TauCeti.smulTestField`: a `Cⁿ` scalar test function times a vector field of class `Cⁿ` on `Ω`.
* `TestFunction.exists_divergenceCLM_eventuallyEq_finrank`: near each point of `Ω`, some test
  vector field has divergence equal to the dimension.
* `TauCeti.divergenceCLM_smulTestField`: the divergence product rule for this test field.
* `TauCeti.trace_fderiv_eq_sum_fderiv_apply_single`: on `EuclideanSpace ℝ ι`, the divergence
  `tr (D f)` is the sum `∑ⱼ ∂ⱼ fⱼ` of the coordinate derivatives.
* `TauCeti.trace_fderiv_exp_neg_smul`: the weighted divergence
  `div (e^{−W} φ) = (div φ − DW φ) e^{−W}`.
* `TauCeti.exists_testFunction_sum_smul_comp_add`: weighting translates of a test vector field
  `φ` by nonnegative smooth functions `ζ k` compactly supported in `Ω` with sum at most one gives
  a test vector field `∑ k, ζ k φ(· + τ k)` on `Ω`, of norm at most one when `‖φ‖ ≤ 1`, whose
  divergence is given by the Leibniz rule.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω Ω' : Opens E}

/-- The **divergence** `div φ = tr (Dφ)` of a test vector field `φ ∈ 𝓓(Ω, E)`, as a continuous
linear map into the scalar test functions `𝓓(Ω, ℝ)`. It is the composite of the Fréchet
derivative `TestFunction.fderivCLM` with the trace `TauCeti.traceCLM`. -/
noncomputable def divergenceCLM : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ) :=
  postcompCLM (TauCeti.traceCLM ℝ E) ∘L fderivCLM ℝ ⊤ ⊤

/-- Smooth compactly supported vector fields with zero divergence on the open set. -/
noncomputable def solenoidalSubmodule (Ω : Opens E) : Submodule ℝ 𝓓(Ω, E) :=
  (divergenceCLM (Ω := Ω)).ker

/-- A test field is solenoidal exactly when its bundled divergence vanishes. -/
@[simp]
theorem mem_solenoidalSubmodule_iff {φ : 𝓓(Ω, E)} :
    φ ∈ solenoidalSubmodule Ω ↔ divergenceCLM φ = 0 :=
  (Iff.rfl)

/-- The divergence of a test vector field is pointwise the trace of its Fréchet derivative. -/
@[simp]
theorem divergenceCLM_apply (φ : 𝓓(Ω, E)) (x : E) :
    divergenceCLM φ x = LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) x : E →ₗ[ℝ] E) := by
  simp [divergenceCLM]

/-- The divergence of a test vector field extended from `Ω'` to a larger open set `Ω` is the
divergence of the original field. -/
@[simp]
theorem divergenceCLM_monoCLM (h : Ω' ≤ Ω) (φ : 𝓓(Ω', E)) :
    (divergenceCLM (monoCLM ℝ φ : 𝓓(Ω, E)) : E → ℝ) = divergenceCLM φ := by
  ext x
  simp [monoCLM_apply, h]

/-- The divergence of the test vector field `φ v`, for a scalar test function `φ` and a fixed
vector `v`, is the directional derivative `∂_v φ`. -/
@[simp]
theorem divergenceCLM_postcompCLM_toSpanSingleton (φ : 𝓓(Ω, ℝ)) (v : E) :
    divergenceCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) = ∂_{v} φ := by
  ext x
  have hφ : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
  have hcoe : ⇑(postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) = fun y => φ y • v := by
    ext y
    simp
  rw [divergenceCLM_apply, hcoe, fderiv_smul_const hφ, lineDerivOp_eq_lineDerivCLM ℝ,
    lineDerivCLM_apply_of_le le_top, hφ.lineDeriv_eq_fderiv]
  exact LinearMap.trace_smulRight _ _

/-- On the real line, a test function is a test vector field whose divergence is its
derivative. -/
theorem divergenceCLM_apply_eq_deriv {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) (x : ℝ) :
    divergenceCLM φ x = deriv φ x := by
  have hφ : postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ = φ := by
    ext; simp
  conv_lhs => rw [← hφ]
  rw [divergenceCLM_postcompCLM_toSpanSingleton, lineDerivOp_one_apply_eq_deriv]

/-- The divergence of the restriction of a scalar test function `ψ` to a line is the derivative
`∂_e ψ` along it. -/
@[simp high]
theorem divergenceCLM_lineTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (ψ : 𝓓(Ω, ℝ)) (y e : E) (he : e ≠ 0) (t : ℝ) :
    divergenceCLM (ψ.lineTestFunction y e he) t = ∂_{e} ψ (y + t • e) := by
  rw [divergenceCLM_apply_eq_deriv, lineDerivOp_apply, deriv_lineTestFunction]

/-- **The divergence in a basis**: `div φ = ∑ i, ∂_{b i} (b.repr (φ ·) i)`. -/
theorem divergenceCLM_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (φ : 𝓓(Ω, E)) (x : E) :
    divergenceCLM φ x = ∑ i, lineDeriv ℝ (fun y => b.repr (φ y) i) x (b i) := by
  classical
  rw [divergenceCLM_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : HasFDerivAt (fun y => b.repr (φ y) i)
      ((LinearMap.toContinuousLinearMap (b.coord i)).comp (fderiv ℝ (φ : E → E) x)) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [(hd.hasLineDerivAt (b i)).lineDeriv]
  simp [LinearMap.toMatrix_apply]

open scoped InnerProductSpace in
/-- **The divergence in an orthonormal basis**: `div φ = ∑ i, ⟪b i, ∂_{b i} φ⟫`. -/
theorem divergenceCLM_apply_eq_sum_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {U : Opens H} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (φ : 𝓓(U, H)) (x : H) :
    divergenceCLM φ x = ∑ i, ⟪b i, ∂_{b i} φ x⟫_ℝ := by
  rw [divergenceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivOp_apply_eq_fderiv, ContinuousLinearMap.coe_coe]

section Solenoidal

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : Opens (X × H)} {U : Opens H}
  {hU : Set.MapsTo Prod.snd (W : Set (X × H)) U}

/-- If every slice `y ↦ Φ (x, y)` of a test field `Φ` on `W ⊆ X × H` is divergence-free, then so is
every slice of its derivative `∂_{(v, 0)} Φ` along the first factor: mixed partial derivatives
commute. -/
theorem sliceRight_lineDerivOp_prod_zero_mem_solenoidalSubmodule {Φ : 𝓓(W, H)}
    (hΦ : ∀ x, sliceRight hU Φ x ∈ solenoidalSubmodule U) (v x : X) :
    sliceRight hU (∂_{((v, 0) : X × H)} Φ) x ∈ solenoidalSubmodule U := by
  set b := stdOrthonormalBasis ℝ H
  rw [mem_solenoidalSubmodule_iff]
  ext y
  simp only [divergenceCLM_apply_eq_sum_inner b, ← sliceRight_lineDerivOp_zero_prod,
    lineDerivOp_comm Φ _ ((v, 0) : X × H), sliceRight_apply, lineDerivOp_apply_eq_fderiv]
  -- The divergence `∑ i, ⟪b i, ∂_{(0, b i)} Φ (x + τ v, y)⟫` of the slice at `x + τ v` vanishes,
  -- and its derivative at `τ = 0` is the sum above.
  have hℓ : HasDerivAt (fun τ : ℝ ↦ (x + τ • v, y)) (v, 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).prodMk (hasDerivAt_const (0 : ℝ) y)
    rwa [one_smul] at this
  have hd : HasDerivAt (fun τ : ℝ ↦ ∑ i, ⟪b i, ∂_{((0 : X), b i)} Φ (x + τ • v, y)⟫_ℝ)
      (∑ i, ⟪b i, fderiv ℝ ((∂_{((0 : X), b i)} Φ : 𝓓(W, H)) : X × H → H) (x, y) (v, 0)⟫_ℝ) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt _
      (((∂_{((0 : X), b i)} Φ).contDiff.differentiable (by simp) (x, y)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq _ hℓ (by simp))
  have h₀ : (fun τ : ℝ ↦ ∑ i, ⟪b i, ∂_{((0 : X), b i)} Φ (x + τ • v, y)⟫_ℝ) = fun _ ↦ 0 := by
    funext τ
    have := congrArg (fun φ : 𝓓(U, ℝ) ↦ φ y) (mem_solenoidalSubmodule_iff.1 (hΦ (x + τ • v)))
    simpa [divergenceCLM_apply_eq_sum_inner b, ← sliceRight_lineDerivOp_zero_prod] using this
  rw [h₀] at hd
  exact hd.unique (hasDerivAt_const 0 0)

end Solenoidal

end TestFunction

namespace TauCeti

open Set TestFunction TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω V : Opens E} {h : E}

omit [FiniteDimensional ℝ E] in
/-- The test vector field `φ b`, for a `Cⁿ` test function `φ` and a vector field `b` of class
`Cⁿ` on `Ω`. -/
noncomputable def smulTestField {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ)) : 𝓓^{n}(Ω, E) :=
  ⟨fun x ↦ φ x • b x, hb.contDiff_smul_of_tsupport_subset Ω.isOpen φ.contDiff.contDiffOn
    φ.tsupport_subset, φ.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩

omit [FiniteDimensional ℝ E] in
/-- The test field `φ b` evaluated at a point. -/
@[simp]
theorem smulTestField_apply {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ))
    (x : E) : smulTestField hb φ x = φ x • b x :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- The test field `φ b`, as a function. -/
@[simp]
theorem coe_smulTestField {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ)) : ⇑(smulTestField hb φ) = fun x ↦ φ x • b x :=
  (rfl)

open Module in
open scoped Topology in
/-- Near each point of an open set, some test vector field has divergence equal to the
dimension. -/
theorem _root_.TestFunction.exists_divergenceCLM_eventuallyEq_finrank {x : E} (hx : x ∈ Ω) :
    ∃ φ : 𝓓(Ω, E), divergenceCLM φ =ᶠ[𝓝 x] fun _ ↦ (finrank ℝ E : ℝ) := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq.trans_subset hrΩ⟩
  let φ : 𝓓(Ω, E) := smulTestField (b := id) contDiffOn_id ψ
  have hψ : ⇑ψ = χ := TestFunction.coe_mk
  have hφ : ⇑φ =ᶠ[𝓝 x] id := χ.eventuallyEq_one.mono fun y hy ↦ by
    simp [φ, hψ, hy]
  refine ⟨φ, (hφ.fderiv (𝕜 := ℝ)).mono fun y hy ↦ ?_⟩
  rw [divergenceCLM_apply, hy, fderiv_id]
  exact LinearMap.trace_id ℝ E

/-- The divergence of a translated test vector field is the translate of its divergence. -/
@[simp]
theorem divergenceCLM_translateTestFunction (hVO : MapsTo (· + h) V Ω) (φ : 𝓓(V, E)) :
    divergenceCLM (translateTestFunction hVO φ) =
      translateTestFunction hVO (divergenceCLM φ) := by
  ext y
  simp only [divergenceCLM_apply, fderiv_translateTestFunction, translateTestFunction_apply]

/-- **The divergence in Euclidean coordinates**: the trace of the derivative of a map
`f : ℝⁿ → ℝⁿ` is `∑ⱼ ∂ⱼ fⱼ`, the sum of the derivatives of its coordinates in the coordinate
directions. -/
theorem trace_fderiv_eq_sum_fderiv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) :
    LinearMap.trace ℝ _ (fderiv ℝ f x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      ∑ j, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : HasFDerivAt (fun y ↦ f y j) ((EuclideanSpace.proj j).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt
  rw [hd.fderiv]
  simp [EuclideanSpace.inner_single_left]

open scoped Gradient InnerProductSpace in
/-- On `Ω`, the divergence of `φ b` is `φ div b + ⟪∇φ, b⟫`. -/
theorem divergenceCLM_smulTestField {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens F} {b : F → F}
    (hb : ContDiffOn ℝ ∞ b Ω) (φ : 𝓓(Ω, ℝ))
    {x : F} (hx : x ∈ Ω) :
    TestFunction.divergenceCLM (smulTestField hb φ) x =
      φ x * LinearMap.trace ℝ F (fderiv ℝ b x : F →ₗ[ℝ] F) +
        ⟪∇ (φ : F → ℝ) x, b x⟫_ℝ := by
  rw [TestFunction.divergenceCLM_apply, coe_smulTestField, trace_fderiv_smul
      (φ.contDiff.differentiable (by simp) x)
      ((hb.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)), gradient,
    InnerProductSpace.toDual_symm_apply]

/-- **The weighted divergence.** For a differentiable weight `W` and vector field `X`,
`div (e^{−W} X) = (div X − DW X) e^{−W}`, where `div = tr ∘ D`. -/
theorem trace_fderiv_exp_neg_smul {W : E → ℝ} {X : E → E} {x : E}
    (hW : DifferentiableAt ℝ W x) (hX : DifferentiableAt ℝ X x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => Real.exp (-W y) • X y) x : E →ₗ[ℝ] E) =
      (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - fderiv ℝ W x (X x)) *
        Real.exp (-W x) := by
  have hW' : DifferentiableAt ℝ (fun y => -W y) x := hW.neg
  rw [trace_fderiv_smul hW'.exp hX, fderiv_exp hW', fderiv_fun_neg]
  simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul]
  ring

/-- Let `ζ k`, for `k ∈ s`, be nonnegative smooth functions compactly supported in `Ω` whose sum
is at most one, and `φ` a test vector field on `Ω` with `‖φ‖ ≤ 1`. For any vectors `τ k`, the
field `∑ k ∈ s, ζ k φ(· + τ k)` is a test vector field on `Ω` of norm at most one, whose
divergence is given by the Leibniz rule `div (ζ φ) = ζ div φ + Dζ φ`. The translates
`φ(· + τ k)` need not be supported in `Ω`: the weights `ζ k` cut them off. -/
theorem exists_testFunction_sum_smul_comp_add {ι : Type*} {s : Finset ι} {ζ : ι → E → ℝ}
    (hζ : ∀ k ∈ s, ContDiff ℝ ∞ (ζ k) ∧ HasCompactSupport (ζ k) ∧ tsupport (ζ k) ⊆ Ω)
    (hζ0 : ∀ k ∈ s, ∀ x, 0 ≤ ζ k x) (hζ1 : ∀ x, ∑ k ∈ s, ζ k x ≤ 1)
    (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) (τ : ι → E) :
    ∃ Φ : 𝓓(Ω, E), (∀ y, Φ y = ∑ k ∈ s, ζ k y • φ (y + τ k)) ∧ (∀ y, ‖Φ y‖ ≤ 1) ∧
      ∀ y, divergenceCLM Φ y =
        ∑ k ∈ s, (ζ k y * divergenceCLM φ (y + τ k) + fderiv ℝ (ζ k) y (φ (y + τ k))) := by
  have hφτ (k : ι) : ContDiff ℝ ∞ (fun y => φ (y + τ k)) :=
    φ.contDiff.comp (contDiff_id.add contDiff_const)
  set L : Set E := ⋃ k ∈ s, tsupport (ζ k)
  have hL : IsCompact L := s.isCompact_biUnion fun k hk => (hζ k hk).2.1
  have hLΩ : L ⊆ Ω := iUnion₂_subset fun k hk => (hζ k hk).2.2
  have hΦL : Function.support (fun y => ∑ k ∈ s, ζ k y • φ (y + τ k)) ⊆ L := fun y hy => by
    by_contra hyL
    refine hy (Finset.sum_eq_zero fun k hk => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h => hyL (mem_iUnion₂.2 ⟨k, hk, h⟩), zero_smul]
  have hΦt : tsupport (fun y => ∑ k ∈ s, ζ k y • φ (y + τ k)) ⊆ L :=
    closure_minimal hΦL hL.isClosed
  refine ⟨⟨fun y => ∑ k ∈ s, ζ k y • φ (y + τ k),
    ContDiff.sum fun k hk => (hζ k hk).1.smul (hφτ k),
    .of_support_subset_isCompact hL hΦL, hΦt.trans hLΩ⟩, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · simp only [TestFunction.coe_mk]
  · simp only [TestFunction.coe_mk]
    calc ‖∑ k ∈ s, ζ k y • φ (y + τ k)‖
        ≤ ∑ k ∈ s, ‖ζ k y • φ (y + τ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, ζ k y := Finset.sum_le_sum fun k hk => by
          rw [norm_smul, Real.norm_of_nonneg (hζ0 k hk y)]
          exact mul_le_of_le_one_right (hζ0 k hk y) (hφ _)
      _ ≤ 1 := hζ1 y
  · have hζd (k : ι) (hk : k ∈ s) : DifferentiableAt ℝ (ζ k) y :=
      (hζ k hk).1.differentiable (by simp) y
    have hd (k : ι) : DifferentiableAt ℝ (fun y => φ (y + τ k)) y :=
      (hφτ k).differentiable (by simp) y
    rw [divergenceCLM_apply]
    simp only [TestFunction.coe_mk]
    rw [fderiv_fun_sum (A := fun k y => ζ k y • φ (y + τ k)) fun k hk => (hζd k hk).smul (hd k),
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trace_fderiv_smul (hζd k hk) (hd k), fderiv_comp_add_right, divergenceCLM_apply]

/-- The pairing `∫ u div φ` of `u` with a test vector field `φ` on `Ω` only depends on `u` almost
everywhere on `Ω`, since `div φ` vanishes off `Ω`. -/
theorem integral_divergenceCLM_mul_congr_ae [MeasurableSpace E] {μ : MeasureTheory.Measure E}
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict Ω] v) (φ : 𝓓(Ω, E)) :
    ∫ x, divergenceCLM φ x * u x ∂μ = ∫ x, divergenceCLM φ x * v x ∂μ := by
  have hΩ (w : E → ℝ) :
      ∫ x in (Ω : Set E), divergenceCLM φ x * w x ∂μ = ∫ x, divergenceCLM φ x * w x ∂μ :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hmem =>
        hx ((divergenceCLM φ).tsupport_subset hmem), zero_mul]
  rw [← hΩ, ← hΩ]
  exact MeasureTheory.integral_congr_ae (huv.mono fun x hx => by simp only [hx])

end TauCeti
