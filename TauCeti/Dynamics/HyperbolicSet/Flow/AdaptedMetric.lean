/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Dynamics.HyperbolicSet.Flow.WeakBundle
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.LinearAlgebra.Projection
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SlidingWindow
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Complementary.Projection
import TauCeti.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Riemannian.Extension
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Adapted metrics for hyperbolic sets of flows

Let `Λ` be a hyperbolic set of a `C¹` flow `φ` of a Hausdorff σ-compact manifold, with generator
`X` and rate `κ`, and let `r < κ`. There is a continuous Riemannian metric on the whole manifold,
*adapted* to the splitting `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` over `Λ`, for which
`|Dφ^t v| ≤ e^(−rt)|v|` on `E^s_x` and `|Dφ^(−t) v| ≤ e^(−rt)|v|` on `E^u_x` for all `t ≥ 0`. For
this metric the three summands are orthogonal, and `X(x)` keeps its original length for `x ∈ Λ`
(`TauCeti.FlowHyperbolicSplitting.exists_adaptedMetric`). When `r > 0`, the same subspaces form a
hyperbolic splitting for such a metric with constant `C = 1` and rate `r`
(`TauCeti.FlowHyperbolicSplitting.withAdaptedMetric`,
`TauCeti.IsFlowHyperbolicSet.exists_flowHyperbolicSplitting_C_eq_one`).

On `Λ` the adapted inner product is an average over a finite time. Choose `T > 0` with
`Ce^(−κT) ≤ e^(−rT)` and put `|v|'² = ∫₀ᵀ e^(2rs) |Dφ^s v|² ds` on `E^s_x`, the same with the
reversed flow on `E^u_x`, keep the given norm on `ℝX(x)`, and make the three subspaces orthogonal.
Replacing `v` by `Dφ^t v` multiplies the integral by `e^(−2rt)` and moves the window of integration
to `[t, t + T]`. This does not increase the integral, because the integrand at time `s + T` is at
most the integrand at time `s`. The inner product is continuous on `Λ` because the projections onto
the three summands are, and it extends from the closed set `Λ` to a continuous Riemannian metric on
the manifold.

## References

* R. Bowen, D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), 181–202,
  §1.
* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

namespace FlowHyperbolicSplitting

variable {φ : Flow ℝ M} {Λ : Set M}

/-- **A contracting metric has constant `C = 1`.** Let `g` be a continuous Riemannian metric with
`|Dφ^t v|_g ≤ e^(−rt)|v|_g` on the stable subspaces and `|Dφ^(−t) v|_g ≤ e^(−rt)|v|_g` on the
unstable subspaces of a hyperbolic splitting of a flow, for all `t ≥ 0`, where `r > 0` and
`|v|_g = √(g_x(v, v))`. For `g` the same subspaces form a hyperbolic splitting with constant `1`
and rate `r`. -/
def withAdaptedMetric (S : FlowHyperbolicSplitting I φ Λ)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _))
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.stable x,
      Real.sqrt (g.inner (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v)) ≤
        Real.exp (-(r * t)) * Real.sqrt (g.inner x v v))
    (hu : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.unstable x,
      Real.sqrt (g.inner (φ (-t) x) (mfderiv I I (φ (-t)) x v) (mfderiv I I (φ (-t)) x v)) ≤
        Real.exp (-(r * t)) * Real.sqrt (g.inner x v v)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    haveI := hg
    FlowHyperbolicSplitting I φ Λ :=
  -- The structure is built with `@` so that the fields of `S` are read with the installed metric.
  @FlowHyperbolicSplitting.mk _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ 1 r S.stable S.unstable one_pos hr
    S.stable_eq_bot S.unstable_eq_bot S.disjoint_span_generator S.isCompl S.map_stable
    S.map_unstable
  (fun x hx t ht v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g, one_mul]
    exact hs x hx t ht v hv)
  (fun x hx t ht v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g, one_mul]
    exact hu x hx t ht v hv)

section withAdaptedMetric

variable (S : FlowHyperbolicSplitting I φ Λ) (g : RiemannianMetric (TangentSpace I : M → Type _))
  (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsContinuousRiemannianBundle E (TangentSpace I : M → Type _))
  {r : ℝ} (hr : 0 < r)
  (hs : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.stable x,
    Real.sqrt (g.inner (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v)) ≤
      Real.exp (-(r * t)) * Real.sqrt (g.inner x v v))
  (hu : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.unstable x,
    Real.sqrt (g.inner (φ (-t) x) (mfderiv I I (φ (-t)) x v) (mfderiv I I (φ (-t)) x v)) ≤
      Real.exp (-(r * t)) * Real.sqrt (g.inner x v v))

/-- The splitting for an adapted metric has constant `1`. -/
@[simp]
theorem withAdaptedMetric_C :
    @FlowHyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.withAdaptedMetric g hg hr hs hu) = 1 := by
  rfl

/-- The splitting for an adapted metric has the contraction exponent of the metric as its rate. -/
@[simp]
theorem withAdaptedMetric_rate :
    @FlowHyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.withAdaptedMetric g hg hr hs hu) = r := by
  rfl

/-- The splitting for an adapted metric has the stable subspaces of `S`. -/
@[simp]
theorem withAdaptedMetric_stable :
    @FlowHyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.withAdaptedMetric g hg hr hs hu) = S.stable := by
  rfl

/-- The splitting for an adapted metric has the unstable subspaces of `S`. -/
@[simp]
theorem withAdaptedMetric_unstable :
    @FlowHyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.withAdaptedMetric g hg hr hs hu) = S.unstable := by
  rfl

end withAdaptedMetric

/-! ### The time average of the metric along the flow -/

section TimeAverage

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- The bilinear form `(v, w) ↦ ∫₀ᵀ e^(cs) ⟨Dφ^s v, Dφ^s w⟩ ds` on `T_xM`. -/
private def timeInner (φ : Flow ℝ M) (c T : ℝ) {x : M} (v w : TangentSpace I x) : ℝ :=
  ∫ s in 0..T, Real.exp (c * s) * inner ℝ (mfderiv I I (φ s) x v) (mfderiv I I (φ s) x w)

private theorem timeInner_comm (φ : Flow ℝ M) (c T : ℝ) {x : M} (v w : TangentSpace I x) :
    timeInner φ c T v w = timeInner φ c T w v := by
  simp only [timeInner, real_inner_comm]

private theorem timeInner_smul_left (φ : Flow ℝ M) (c T a : ℝ) {x : M} (v w : TangentSpace I x) :
    timeInner φ c T (a • v) w = a * timeInner φ c T v w := by
  simp only [timeInner, map_smul, real_inner_smul_left, mul_left_comm _ a,
    intervalIntegral.integral_const_mul]

private theorem timeInner_zero_left (φ : Flow ℝ M) (c T : ℝ) {x : M} (w : TangentSpace I x) :
    timeInner φ c T 0 w = 0 := by
  simp [timeInner]

private theorem timeInner_zero_right (φ : Flow ℝ M) (c T : ℝ) {x : M} (v : TangentSpace I x) :
    timeInner φ c T v 0 = 0 := by
  simp [timeInner]

private theorem timeInner_self (φ : Flow ℝ M) (c T : ℝ) {x : M} (v : TangentSpace I x) :
    timeInner φ c T v v = ∫ s in 0..T, Real.exp (c * s) * ‖mfderiv I I (φ s) x v‖ ^ 2 := by
  simp only [timeInner, real_inner_self_eq_norm_sq]

private theorem timeInner_self_nonneg (φ : Flow ℝ M) (c : ℝ) {T : ℝ} (hT : 0 ≤ T) {x : M}
    (v : TangentSpace I x) : 0 ≤ timeInner φ c T v v := by
  rw [timeInner_self]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦ by positivity

/-- The derivative of `φ^(s+t)` is that of `φ^s` after that of `φ^t`, in norm. -/
private theorem norm_mfderiv_mfderiv (hφ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry φ.toFun))
    (s t : ℝ) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I I (φ s) (φ t x) (mfderiv I I (φ t) x v)‖ = ‖mfderiv I I (φ (s + t)) x v‖ := by
  have hd (a : ℝ) : MDifferentiable I I (φ a) :=
    (hφ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have h : φ (s + t) = φ s ∘ φ t := funext (φ.map_add s t)
  rw [h, mfderiv_comp_apply x (hd s _) (hd t x), comp_apply]

end TimeAverage

section TimeAverageContinuity

variable (hφ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry φ.toFun)) (c T : ℝ)
include hφ

/-- The integrand `e^(cs) ⟨Dφ^s v, Dφ^s w⟩` depends continuously on the time and the vectors. -/
private theorem continuous_timeInner_integrand {Y : Type*} [TopologicalSpace Y] {s : Y → ℝ}
    (hs : Continuous s) {b : Y → M} {v w : ∀ y, TangentSpace I (b y)}
    (hv : Continuous fun y ↦ (TotalSpace.mk' E (b y) (v y) : TangentBundle I M))
    (hw : Continuous fun y ↦ (TotalSpace.mk' E (b y) (w y) : TangentBundle I M)) :
    Continuous fun y ↦ Real.exp (c * s y) *
      inner ℝ (mfderiv I I (φ (s y)) (b y) (v y)) (mfderiv I I (φ (s y)) (b y) (w y)) := by
  have hD : Continuous fun p : ℝ × TangentBundle I M ↦ tangentMap I I (φ p.1) p.2 :=
    (hφ.contMDiff_tangentMap_family (n := 0) (by simp)).continuous
  exact (Real.continuous_exp.comp (continuous_const.mul hs)).mul
    ((hD.comp (hs.prodMk hv)).inner_bundle (hD.comp (hs.prodMk hw)))

private theorem continuous_timeInner_integrand_time {x : M} (v w : TangentSpace I x) :
    Continuous fun s : ℝ ↦ Real.exp (c * s) *
      inner ℝ (mfderiv I I (φ s) x v) (mfderiv I I (φ s) x w) :=
  continuous_timeInner_integrand hφ c continuous_id continuous_const continuous_const

private theorem timeInner_add_left {x : M} (v₁ v₂ w : TangentSpace I x) :
    timeInner φ c T (v₁ + v₂) w = timeInner φ c T v₁ w + timeInner φ c T v₂ w := by
  simp only [timeInner, map_add, inner_add_left, mul_add]
  exact intervalIntegral.integral_add
    ((continuous_timeInner_integrand_time hφ c v₁ w).intervalIntegrable _ _)
    ((continuous_timeInner_integrand_time hφ c v₂ w).intervalIntegrable _ _)

private theorem continuous_timeInner {Y : Type*} [TopologicalSpace Y] {b : Y → M}
    {v w : ∀ y, TangentSpace I (b y)}
    (hv : Continuous fun y ↦ (TotalSpace.mk' E (b y) (v y) : TangentBundle I M))
    (hw : Continuous fun y ↦ (TotalSpace.mk' E (b y) (w y) : TangentBundle I M)) :
    Continuous fun y ↦ timeInner φ c T (v y) (w y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_timeInner_integrand hφ c continuous_snd (hv.comp continuous_fst)
      (hw.comp continuous_fst)) 0 T

variable {T} in
private theorem timeInner_self_pos (hT : 0 < T) {x : M} {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < timeInner φ c T v v := by
  have hd (s : ℝ) : 0 < ‖mfderiv I I (φ s) x v‖ := by
    -- `Dφ^(−s)` maps `Dφ^s v` to `v`, so `Dφ^s v` is not zero.
    refine norm_pos_iff.2 fun h0 ↦ hv (norm_eq_zero.1 ?_)
    have h := norm_mfderiv_mfderiv hφ (-s) s x v
    have hid : φ 0 = id := funext φ.map_zero_apply
    rw [h0, map_zero, norm_zero, neg_add_cancel, hid, mfderiv_id,
      ContinuousLinearMap.id_apply] at h
    exact h.symm
  have h := continuous_timeInner_integrand_time hφ c v v
  simp only [real_inner_self_eq_norm_sq] at h
  rw [timeInner_self]
  exact intervalIntegral.intervalIntegral_pos_of_pos (h.intervalIntegrable _ _)
    (fun s ↦ mul_pos (Real.exp_pos _) (pow_pos (hd s) 2)) hT

/-- **Contraction of the time average.** If `|Dφ^(s+T) v| ≤ e^(−rT)|Dφ^s v|` for all `s ≥ 0`, then
`Dφ^t` contracts the time average with weight `e^(2rs)` over `[0, T]` by `e^(−2rt)`. -/
private theorem timeInner_mfderiv_le {r t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) {x : M}
    {v : TangentSpace I x}
    (hle : ∀ s, 0 ≤ s → ‖mfderiv I I (φ (s + T)) x v‖ ≤
      Real.exp (-(r * T)) * ‖mfderiv I I (φ s) x v‖) :
    timeInner φ (2 * r) T (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v) ≤
      Real.exp (-(r * t)) ^ 2 * timeInner φ (2 * r) T v v := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * ‖mfderiv I I (φ s) x v‖ ^ 2
  have hψ : Continuous ψ := by
    simpa only [real_inner_self_eq_norm_sq] using
      continuous_timeInner_integrand_time hφ (2 * r) v v
  have hexp (a : ℝ) : Real.exp (-(r * a)) ^ 2 = Real.exp (-(2 * r * a)) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hstep (s : ℝ) (hs : 0 ≤ s) : ψ (s + T) ≤ ψ s := by
    calc ψ (s + T)
        ≤ Real.exp (2 * r * (s + T)) * (Real.exp (-(r * T)) * ‖mfderiv I I (φ s) x v‖) ^ 2 := by
          dsimp only [ψ]
          gcongr
          exact hle s hs
      _ = ψ s := by
          dsimp only [ψ]
          rw [mul_pow, hexp, ← mul_assoc, ← Real.exp_add]
          ring_nf
  calc timeInner φ (2 * r) T (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v)
      = ∫ s in 0..T, Real.exp (-(r * t)) ^ 2 * ψ (s + t) := by
        rw [timeInner_self]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [ψ]
        rw [norm_mfderiv_mfderiv hφ, hexp, ← mul_assoc, ← Real.exp_add]
        ring_nf
    _ = Real.exp (-(r * t)) ^ 2 * ∫ s in (0 + t)..(T + t), ψ s := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
    _ ≤ Real.exp (-(r * t)) ^ 2 * timeInner φ (2 * r) T v v := by
        rw [timeInner_self]
        gcongr
        exact intervalIntegral_add_right_le_of_forall_le hT ht (hψ.intervalIntegrable _ _)
          fun s hs ↦ by simpa only [sub_zero] using hstep s hs.1

end TimeAverageContinuity

/-! ### The averaged inner product over `Λ` -/

variable (S : FlowHyperbolicSplitting I φ Λ)

/-- For `r < κ` some time `T > 0` has `Ce^(−κT) ≤ e^(−rT)`. -/
private theorem exists_C_mul_exp_le {r : ℝ} (hr : r < S.rate) :
    ∃ T : ℝ, 0 < T ∧ S.C * Real.exp (-(S.rate * T)) ≤ Real.exp (-(r * T)) := by
  have hlim : Tendsto (fun T : ℝ ↦ (S.rate - r) * T) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.2 hr)
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually_ge_atTop (Real.log S.C)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨T, hT0, ?_⟩
  rw [← Real.exp_log S.C_pos, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Along the orbit of a stable vector the derivative over the time `T` contracts by `e^(−rT)`,
when `Ce^(−κT) ≤ e^(−rT)`. -/
private theorem norm_mfderiv_add_le (h : IsFlowHyperbolicSet I φ Λ) {r T : ℝ} (hT : 0 ≤ T)
    (hCT : S.C * Real.exp (-(S.rate * T)) ≤ Real.exp (-(r * T))) {x : M} (hx : x ∈ Λ)
    {v : TangentSpace I x} (hv : v ∈ S.stable x) (s : ℝ) :
    ‖mfderiv I I (φ (s + T)) x v‖ ≤ Real.exp (-(r * T)) * ‖mfderiv I I (φ s) x v‖ := by
  rw [add_comm, ← norm_mfderiv_mfderiv h.contMDiff]
  exact (S.norm_stable_le _ (h.isInvariant s hx) T hT _
    (S.map_stable x hx s ▸ Submodule.mem_map_of_mem hv)).trans (by gcongr)

/-- The time average with weight `e^(2rs)` over `[0, T]` is contracted by `Dφ^t` on the stable
subspaces, when `Ce^(−κT) ≤ e^(−rT)`. -/
private theorem sqrt_timeInner_mfderiv_le (h : IsFlowHyperbolicSet I φ Λ) {r T t : ℝ}
    (hT : 0 ≤ T) (hCT : S.C * Real.exp (-(S.rate * T)) ≤ Real.exp (-(r * T))) (ht : 0 ≤ t)
    {x : M} (hx : x ∈ Λ) {v : TangentSpace I x} (hv : v ∈ S.stable x) :
    Real.sqrt (timeInner φ (2 * r) T (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v)) ≤
      Real.exp (-(r * t)) * Real.sqrt (timeInner φ (2 * r) T v v) := by
  refine (Real.sqrt_le_sqrt (timeInner_mfderiv_le h.contMDiff T hT ht
    fun s _ ↦ S.norm_mfderiv_add_le h hT hCT hx hv s)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

variable [FiniteDimensional ℝ E]

/-- The projection of `T_xM` onto `E^s_x` along `E^u_x ⊕ ℝX(x)`. -/
private abbrev projStable (x : Λ) : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) :=
  BundleSubspace.projection E (fun x : Λ ↦ S.stable x)
    (fun x : Λ ↦ S.unstable x ⊔ Submodule.span ℝ {φ.generator I (x : M)})
    (fun x ↦ (S.isCompl_unstable_sup_span x.property).symm) x

/-- The projection of `T_xM` onto `E^u_x` along `E^s_x ⊕ ℝX(x)`. -/
private abbrev projUnstable (x : Λ) : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) :=
  BundleSubspace.projection E (fun x : Λ ↦ S.unstable x)
    (fun x : Λ ↦ S.stable x ⊔ Submodule.span ℝ {φ.generator I (x : M)})
    (fun x ↦ (S.isCompl x x.property).symm) x

/-- The projection of `T_xM` onto the flow direction `ℝX(x)` along `E^s_x ⊕ E^u_x`. -/
private abbrev projFlow (x : Λ) : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) :=
  BundleSubspace.projection E (fun x : Λ ↦ Submodule.span ℝ {φ.generator I (x : M)})
    (fun x : Λ ↦ S.stable x ⊔ S.unstable x) (fun x ↦ S.isCompl_span_generator x.property) x

section Projections

variable {x : Λ} {v : TangentSpace I (x : M)}

private theorem proj_of_mem_stable (hv : v ∈ S.stable x) :
    S.projStable x v = v ∧ S.projUnstable x v = 0 ∧ S.projFlow x v = 0 := by
  simp only [BundleSubspace.projection_apply]
  exact ⟨Submodule.projection_apply_of_mem_left _ hv,
    Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_left hv),
    Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_left hv)⟩

private theorem proj_of_mem_unstable (hv : v ∈ S.unstable x) :
    S.projStable x v = 0 ∧ S.projUnstable x v = v ∧ S.projFlow x v = 0 := by
  simp only [BundleSubspace.projection_apply]
  exact ⟨Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_left hv),
    Submodule.projection_apply_of_mem_left _ hv,
    Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_right hv)⟩

private theorem proj_generator (x : Λ) :
    S.projStable x (φ.generator I (x : M)) = 0 ∧ S.projUnstable x (φ.generator I (x : M)) = 0 ∧
      S.projFlow x (φ.generator I (x : M)) = φ.generator I (x : M) := by
  have hX := Submodule.mem_span_singleton_self (R := ℝ) (φ.generator I (x : M))
  simp only [BundleSubspace.projection_apply]
  exact ⟨Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_right hX),
    Submodule.projection_apply_of_mem_right _ (Submodule.mem_sup_right hX),
    Submodule.projection_apply_of_mem_left _ hX⟩

/-- A vector whose three projections vanish is zero. -/
private theorem eq_zero_of_proj_eq_zero (hs : S.projStable x v = 0) (hu : S.projUnstable x v = 0)
    (hX : S.projFlow x v = 0) : v = 0 := by
  rw [BundleSubspace.projection_apply, Submodule.projection_apply_eq_zero_iff] at hs
  obtain ⟨u, hu', w, hw, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  obtain ⟨-, hu₁, hu₂⟩ := S.proj_of_mem_unstable hu'
  obtain ⟨-, hX₁, hX₂⟩ := S.proj_generator x
  rw [map_add, map_smul, hu₁, hX₁, smul_zero, add_zero] at hu
  rw [map_add, map_smul, hu₂, hX₂, zero_add] at hX
  rw [hu, hX, add_zero]

end Projections

section AveragedInner

variable (h : IsFlowHyperbolicSet I φ Λ) (c T : ℝ)

/-- The averaged inner product over `Λ`: the time average for `φ` on `E^s_x`, the time average for
the reversed flow on `E^u_x`, and the given inner product on `ℝX(x)`, with the three subspaces
orthogonal. -/
private def averagedInner (x : Λ) :
    TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) →L[ℝ] ℝ :=
  haveI := VectorBundle.finiteDimensional ℝ E (TangentSpace I : M → Type _) (x : M)
  (LinearMap.mk₂ ℝ (fun v w ↦ timeInner φ c T (S.projStable x v) (S.projStable x w) +
      timeInner φ.reverse c T (S.projUnstable x v) (S.projUnstable x w) +
      inner ℝ (S.projFlow x v) (S.projFlow x w))
    (fun v₁ v₂ w ↦ by
      simp only [map_add, timeInner_add_left h.contMDiff,
        timeInner_add_left h.reverse.contMDiff, inner_add_left]
      ring)
    (fun a v w ↦ by
      simp only [map_smul, timeInner_smul_left, real_inner_smul_left, smul_eq_mul]
      ring)
    (fun v w₁ w₂ ↦ by
      simp only [map_add, timeInner_comm _ _ _ (S.projStable x v),
        timeInner_comm _ _ _ (S.projUnstable x v), timeInner_add_left h.contMDiff,
        timeInner_add_left h.reverse.contMDiff, inner_add_right]
      ring)
    (fun a v w ↦ by
      simp only [map_smul, timeInner_comm _ _ _ (S.projStable x v),
        timeInner_comm _ _ _ (S.projUnstable x v), timeInner_smul_left, real_inner_smul_right,
        smul_eq_mul]
      ring)).toContinuousBilinearMap

private theorem averagedInner_apply (x : Λ) (v w : TangentSpace I (x : M)) :
    S.averagedInner h c T x v w = timeInner φ c T (S.projStable x v) (S.projStable x w) +
      timeInner φ.reverse c T (S.projUnstable x v) (S.projUnstable x w) +
      inner ℝ (S.projFlow x v) (S.projFlow x w) := by
  rw [averagedInner, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]

private theorem averagedInner_comm (x : Λ) (v w : TangentSpace I (x : M)) :
    S.averagedInner h c T x v w = S.averagedInner h c T x w v := by
  rw [averagedInner_apply, averagedInner_apply, timeInner_comm φ, timeInner_comm φ.reverse,
    real_inner_comm]

private theorem averagedInner_of_mem_stable {x : Λ} {v : TangentSpace I (x : M)}
    (hv : v ∈ S.stable x) (w : TangentSpace I (x : M)) :
    S.averagedInner h c T x v w = timeInner φ c T v (S.projStable x w) := by
  obtain ⟨h₁, h₂, h₃⟩ := S.proj_of_mem_stable hv
  rw [averagedInner_apply, h₁, h₂, h₃, timeInner_zero_left, inner_zero_left, add_zero, add_zero]

private theorem averagedInner_of_mem_unstable {x : Λ} {v : TangentSpace I (x : M)}
    (hv : v ∈ S.unstable x) (w : TangentSpace I (x : M)) :
    S.averagedInner h c T x v w = timeInner φ.reverse c T v (S.projUnstable x w) := by
  obtain ⟨h₁, h₂, h₃⟩ := S.proj_of_mem_unstable hv
  rw [averagedInner_apply, h₁, h₂, h₃, timeInner_zero_left, inner_zero_left, zero_add, add_zero]

private theorem averagedInner_self_of_mem_stable {x : M} (hx : x ∈ Λ) {v : TangentSpace I x}
    (hv : v ∈ S.stable x) : S.averagedInner h c T ⟨x, hx⟩ v v = timeInner φ c T v v := by
  rw [S.averagedInner_of_mem_stable h c T (x := ⟨x, hx⟩) hv,
    (S.proj_of_mem_stable (x := ⟨x, hx⟩) hv).1]

private theorem averagedInner_self_of_mem_unstable {x : M} (hx : x ∈ Λ) {v : TangentSpace I x}
    (hv : v ∈ S.unstable x) :
    S.averagedInner h c T ⟨x, hx⟩ v v = timeInner φ.reverse c T v v := by
  rw [S.averagedInner_of_mem_unstable h c T (x := ⟨x, hx⟩) hv,
    (S.proj_of_mem_unstable (x := ⟨x, hx⟩) hv).2.1]

private theorem averagedInner_generator (x : Λ) (w : TangentSpace I (x : M)) :
    S.averagedInner h c T x (φ.generator I (x : M)) w =
      inner ℝ (φ.generator I (x : M)) (S.projFlow x w) := by
  obtain ⟨h₁, h₂, h₃⟩ := S.proj_generator x
  rw [averagedInner_apply, h₁, h₂, h₃, timeInner_zero_left, timeInner_zero_left, zero_add,
    zero_add]

variable {T} in
private theorem averagedInner_pos (hT : 0 < T) (x : Λ) {v : TangentSpace I (x : M)}
    (hv : v ≠ 0) : 0 < S.averagedInner h c T x v v := by
  have h₁ := timeInner_self_nonneg φ c hT.le (S.projStable x v)
  have h₂ := timeInner_self_nonneg φ.reverse c hT.le (S.projUnstable x v)
  have h₃ := real_inner_self_nonneg (x := S.projFlow x v)
  rw [averagedInner_apply]
  -- The three projections of `v` do not all vanish.
  by_cases hs : S.projStable x v = 0
  · by_cases hu : S.projUnstable x v = 0
    · have hX : S.projFlow x v ≠ 0 := fun hX ↦ hv (S.eq_zero_of_proj_eq_zero hs hu hX)
      exact add_pos_of_nonneg_of_pos (add_nonneg h₁ h₂) (real_inner_self_pos.2 hX)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos h₁ (timeInner_self_pos h.reverse.contMDiff c hT hu)) h₃
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (timeInner_self_pos h.contMDiff c hT hs) h₂) h₃

private theorem continuous_averagedInner :
    Continuous fun x : Λ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M)
      (S.averagedInner h c T x) := by
  refine continuous_totalSpaceMk_bilinear_comp_of_continuousOn continuous_subtypeVal
    fun y v w ↦ ?_
  set e := trivializationAt E (TangentSpace I : M → Type _) y
  rw [continuousOn_iff_continuous_domRestrict]
  let U : Set Λ := Subtype.val ⁻¹' e.baseSet
  -- The section `x ↦ e⁻¹ v` over the base set of `e` is continuous, and so is its image under a
  -- family of endomorphisms that is continuous on the total space.
  have hsec {P : ∀ x : Λ, TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M)}
      (hP : Continuous fun v : {v : TangentBundle I M // v.proj ∈ Λ} ↦
        (TotalSpace.mk' E v.val.proj (P ⟨v.val.proj, v.property⟩ v.val.snd) : TangentBundle I M))
      (v : E) : Continuous fun x : U ↦
        (TotalSpace.mk' E ((x : Λ) : M) (P x (e.symm (x : Λ) v)) : TangentBundle I M) := by
    have h₁ : Continuous fun x : U ↦
        (TotalSpace.mk' E ((x : Λ) : M) (e.symm (x : Λ) v) : TangentBundle I M) := by
      refine (e.continuous_mk_symmL (𝕜 := ℝ) (continuous_subtypeVal.comp continuous_subtypeVal)
        (continuous_const (y := v)) fun x : U ↦ x.property).congr fun x ↦ ?_
      exact congrArg (TotalSpace.mk' E ((x : Λ) : M)) (e.symmL_apply x.property v)
    exact hP.comp (h₁.subtype_mk (p := (·.proj ∈ Λ)) fun x ↦ (x : Λ).property)
  have hs := hsec (P := S.projStable) (BundleSubspace.continuous_mk_projection _ _ _
    (S.isClosed_setOf_snd_mem_stable h) (S.isClosed_setOf_snd_mem_unstable_sup_span h))
  have hu := hsec (P := S.projUnstable) (BundleSubspace.continuous_mk_projection _ _ _
    (S.isClosed_setOf_snd_mem_unstable h) (S.isClosed_setOf_snd_mem_stable_sup_span h))
  have hX := hsec (P := S.projFlow) (BundleSubspace.continuous_mk_projection _ _ _
    h.isClosed_setOf_snd_mem_span_generator (S.isClosed_setOf_snd_mem_stable_sup_unstable h))
  simp only [averagedInner_apply]
  exact ((continuous_timeInner h.contMDiff c T (hs v) (hs w)).add
    (continuous_timeInner h.reverse.contMDiff c T (hu v) (hu w))).add
    ((hX v).inner_bundle (hX w))

end AveragedInner

variable [T2Space M] [SigmaCompactSpace M]

/-- **Existence of adapted metrics for flows.** Let `Λ` be a hyperbolic set of a `C¹` flow `φ` with
generator `X`, with a hyperbolic splitting of rate `κ`, and let `r < κ`. Some continuous Riemannian
metric `g` on `M` satisfies `|Dφ^t v|_g ≤ e^(−rt)|v|_g` for `v ∈ E^s_x` and
`|Dφ^(−t) v|_g ≤ e^(−rt)|v|_g` for `v ∈ E^u_x`, for all `x ∈ Λ` and `t ≥ 0`, where
`|v|_g = √(g_x(v, v))`. For every `x ∈ Λ` it makes `E^s_x`, `ℝX(x)` and `E^u_x` pairwise orthogonal
and gives `X(x)` its original length. -/
theorem exists_adaptedMetric (h : IsFlowHyperbolicSet I φ Λ) {r : ℝ} (hr : r < S.rate) :
    ∃ g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _),
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.stable x,
        Real.sqrt (g.inner (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x v)) ≤
          Real.exp (-(r * t)) * Real.sqrt (g.inner x v v)) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ S.unstable x,
        Real.sqrt (g.inner (φ (-t) x) (mfderiv I I (φ (-t)) x v) (mfderiv I I (φ (-t)) x v)) ≤
          Real.exp (-(r * t)) * Real.sqrt (g.inner x v v)) ∧
      (∀ x ∈ Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) ∧
      (∀ x ∈ Λ, ∀ v ∈ S.stable x ⊔ S.unstable x, g.inner x (φ.generator I x) v = 0) ∧
      ∀ x ∈ Λ, g.inner x (φ.generator I x) (φ.generator I x) = ‖φ.generator I x‖ ^ 2 := by
  obtain ⟨T, hT, hCT⟩ := S.exists_C_mul_exp_le hr
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨g, hg⟩ := exists_continuousRiemannianMetric_extension_of_subtype h.isCompact.isClosed
    (S.continuous_averagedInner h (2 * r) T) (S.averagedInner_comm h (2 * r) T)
    fun x _ hv ↦ S.averagedInner_pos h (2 * r) hT x hv
  refine ⟨g, fun x hx t ht v hv ↦ ?_, fun x hx t ht v hv ↦ ?_, fun x hx v hv w hw ↦ ?_,
    fun x hx v hv ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hg ⟨x, hx⟩, hg ⟨φ t x, h.isInvariant t hx⟩, S.averagedInner_self_of_mem_stable h _ T hx hv,
      S.averagedInner_self_of_mem_stable h _ T (h.isInvariant t hx)
        (S.map_stable x hx t ▸ Submodule.mem_map_of_mem hv)]
    exact S.sqrt_timeInner_mfderiv_le h hT.le hCT ht hx hv
  · -- The unstable subspaces are the stable subspaces of the reversed flow.
    rw [hg ⟨x, hx⟩, hg ⟨φ (-t) x, h.isInvariant (-t) hx⟩,
      S.averagedInner_self_of_mem_unstable h _ T hx hv,
      S.averagedInner_self_of_mem_unstable h _ T (h.isInvariant (-t) hx)
        (S.map_unstable x hx (-t) ▸ Submodule.mem_map_of_mem hv), ← Flow.coe_reverse_apply]
    exact S.reverse.sqrt_timeInner_mfderiv_le h.reverse hT.le hCT ht hx hv
  · rw [hg ⟨x, hx⟩, S.averagedInner_of_mem_stable h _ T (x := ⟨x, hx⟩) hv,
      (S.proj_of_mem_unstable (x := ⟨x, hx⟩) hw).1, timeInner_zero_right]
  · rw [hg ⟨x, hx⟩, S.averagedInner_generator h _ T ⟨x, hx⟩, BundleSubspace.projection_apply,
      Submodule.projection_apply_of_mem_right _ hv, inner_zero_right]
  · rw [hg ⟨x, hx⟩, S.averagedInner_generator h _ T ⟨x, hx⟩, (S.proj_generator ⟨x, hx⟩).2.2,
      real_inner_self_eq_norm_sq]

end FlowHyperbolicSplitting

/-- **Adapted metrics on hyperbolic sets of flows.** For a hyperbolic splitting of rate `κ` of a
hyperbolic set `Λ` of a flow `φ` and every `0 < r < κ`, there is a continuous Riemannian metric `g`
on `M` for which the same subspaces form a hyperbolic splitting with constant `C = 1` and rate `r`,
and `E^s_x`, `ℝX(x)`, `E^u_x` are pairwise orthogonal for every `x ∈ Λ`. -/
theorem IsFlowHyperbolicSet.exists_flowHyperbolicSplitting_C_eq_one [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] {φ : Flow ℝ M} {Λ : Set M} (h : IsFlowHyperbolicSet I φ Λ)
    (S : FlowHyperbolicSplitting I φ Λ) {r : ℝ} (hr0 : 0 < r) (hr : r < S.rate) :
    ∃ (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
      (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)),
      -- The splitting `T` is read with the norms of `g`.
      (∃ T : @FlowHyperbolicSplitting _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ _ hg φ Λ,
        @FlowHyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ _ hg φ Λ T = 1 ∧
        @FlowHyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ _ hg φ Λ T = r ∧
        @FlowHyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ _ hg φ Λ T =
          S.stable ∧
        @FlowHyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g.toRiemannianMetric⟩ _ hg φ Λ T =
          S.unstable) ∧
      (∀ x ∈ Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x, g.inner x v w = 0) ∧
      ∀ x ∈ Λ, ∀ v ∈ S.stable x ⊔ S.unstable x, g.inner x (φ.generator I x) v = 0 := by
  obtain ⟨g, hs, hu, horth, hX, -⟩ := S.exists_adaptedMetric h hr
  exact ⟨g, inferInstance,
    ⟨S.withAdaptedMetric g.toRiemannianMetric inferInstance hr0 hs hu,
      FlowHyperbolicSplitting.withAdaptedMetric_C ..,
      FlowHyperbolicSplitting.withAdaptedMetric_rate ..,
      FlowHyperbolicSplitting.withAdaptedMetric_stable ..,
      FlowHyperbolicSplitting.withAdaptedMetric_unstable ..⟩, horth, hX⟩

end TauCeti
