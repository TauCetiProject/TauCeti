/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Calculus on spaces of continuous maps

This file develops bounded pointwise operations and integration operators on continuous paths
for constructing and differentiating Picard residuals.

## Main results

* `ContinuousMap.applyContinuousLinearMap`: pointwise application of a continuous family of
  continuous linear maps, as a bounded bilinear operator.
* `ContinuousMap.smulContinuousLinearMap`: pointwise multiplication by a continuous scalar
  function, as a bounded bilinear operator.
* `ContinuousMap.intervalIntegralOperator` and `ContinuousMap.unitIntervalIntegral`: the Volterra
  integral operator on continuous paths over a compact real interval and over the unit interval.
* `ContinuousMap.hasFDerivAt_of_apply`: pointwise differentiation of a parameter family in
  the uniform norm, given continuity of its derivative family in that norm;
  `ContinuousMap.hasDerivAt_of_apply` is the form for curves.
* `ContinuousMap.hasDerivAt_apply`: conversely, a parameter family differentiable in the uniform
  norm is differentiable at every point, and continuous
  (`ContinuousMap.continuous_of_forall_hasDerivAt`).
-/

public section

open scoped ContinuousMap ContDiff

noncomputable section

universe u v

namespace ContinuousMap

section Apply

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise application of a continuous family of continuous linear maps between seminormed
spaces to a continuous map, as a bounded bilinear operator. -/
def applyContinuousLinearMap :
    C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) := by
  let L : C(K, E →L[𝕜] F) →ₗ[𝕜] C(K, E) →ₗ[𝕜] C(K, F) :=
    { toFun := fun A =>
        { toFun := fun f => ⟨fun x => A x (f x), by fun_prop⟩
          map_add' := fun _ _ => by ext x; simp
          map_smul' := fun _ _ => by ext x; simp }
      map_add' := fun _ _ => by ext f x; simp
      map_smul' := fun _ _ => by ext f x; simp }
  exact LinearMap.mkContinuous₂ (𝕜 := 𝕜) (𝕜₂ := 𝕜) (𝕜₃ := 𝕜)
    (σ₁₃ := RingHom.id 𝕜) (σ₂₃ := RingHom.id 𝕜) L 1 fun
      (A : C(K, E →L[𝕜] F)) (f : C(K, E)) => by
      rw [one_mul]
      apply (norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg f))).2
      intro x
      exact (ContinuousLinearMap.le_opNorm (A x) (f x)).trans <|
        mul_le_mul (norm_coe_le_norm A x) (norm_coe_le_norm f x)
          (norm_nonneg _) (norm_nonneg _)

/-- Evaluating `applyContinuousLinearMap A f` at `x` applies `A x` to `f x`. -/
@[simp]
theorem applyContinuousLinearMap_apply (A : C(K, E →L[𝕜] F)) (f : C(K, E)) (x : K) :
    applyContinuousLinearMap A f x = A x (f x) := by
  simp [applyContinuousLinearMap]

/-- Pointwise scalar multiplication of a continuous map by a continuous scalar function, as a
bounded bilinear operator. -/
def smulContinuousLinearMap : C(K, 𝕜) →L[𝕜] C(K, E) →L[𝕜] C(K, E) := by
  let L : C(K, 𝕜) →ₗ[𝕜] C(K, E) →ₗ[𝕜] C(K, E) :=
    { toFun := fun g =>
        { toFun := fun f => g • f
          map_add' := fun _ _ => by ext x; simp
          map_smul' := fun _ _ => by ext x; simp [smul_comm (g x)] }
      map_add' := fun _ _ => by ext f x; simp [add_smul]
      map_smul' := fun _ _ => by ext f x; simp [smul_smul] }
  exact LinearMap.mkContinuous₂ L 1 fun g f => by
    rw [one_mul]
    exact norm_smul_le g f

/-- `smulContinuousLinearMap g f` is the action `g • f` of `C(K, 𝕜)` on `C(K, E)`. -/
theorem smulContinuousLinearMap_apply_eq_smul (g : C(K, 𝕜)) (f : C(K, E)) :
    smulContinuousLinearMap g f = g • f := by
  simp [smulContinuousLinearMap]

/-- Evaluating `smulContinuousLinearMap g f` at `x` multiplies `f x` by `g x`. -/
@[simp]
theorem smulContinuousLinearMap_apply (g : C(K, 𝕜)) (f : C(K, E)) (x : K) :
    smulContinuousLinearMap g f x = g x • f x := by
  rw [smulContinuousLinearMap_apply_eq_smul, smul_apply']

/-- Pointwise scalar multiplication has operator norm at most one. -/
theorem norm_smulContinuousLinearMap_le :
    ‖smulContinuousLinearMap (K := K) (𝕜 := 𝕜) (E := E)‖ ≤ 1 := by
  rw [smulContinuousLinearMap]
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end Apply

section IntervalIntegral

open MeasureTheory

section Extension

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant extension from a compact interval, bundled as a continuous linear map. -/
private def intervalExtension (a b : ℝ) [Fact (a ≤ b)] :
    C(Set.Icc a b, E) →L[ℝ] C(ℝ, E) :=
  (projIccCM (X := ℝ) (a := a) (b := b)).compCLM ℝ E

@[simp]
private theorem intervalExtension_apply (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) (t : ℝ) :
    intervalExtension a b f t = f (Set.projIcc a b Fact.out t) := rfl

end Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primitive of a continuous path on a compact real interval, using constant extension before
integration. -/
private def intervalPrimitive (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) : C(Set.Icc a b, E) :=
  ⟨fun t ↦ ∫ s in a..t, intervalExtension a b f s,
    (intervalIntegral.continuous_primitive
      (fun x y ↦ (intervalExtension a b f).continuous.intervalIntegrable x y) a).comp
        continuous_subtypeVal⟩

private theorem intervalPrimitive_apply (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalPrimitive a b f t = ∫ s in a..t, intervalExtension a b f s := rfl

/-- Volterra integration as a continuous linear operator on continuous paths over an arbitrary
compact real interval. The input is extended constantly outside the interval before integration. -/
def intervalIntegralOperator (a b : ℝ) (hab : a ≤ b) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  let L : C(Set.Icc a b, E) →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := intervalPrimitive a b
      map_add' := fun f g ↦ by
        ext t
        rw [intervalPrimitive_apply, add_apply, intervalPrimitive_apply,
          intervalPrimitive_apply, map_add]
        exact intervalIntegral.integral_add
          ((intervalExtension a b f).continuous.intervalIntegrable _ _)
          ((intervalExtension a b g).continuous.intervalIntegrable _ _)
      map_smul' := fun c f ↦ by
        ext t
        rw [intervalPrimitive_apply, smul_apply, intervalPrimitive_apply, map_smul]
        simpa only [smul_apply, RingHom.id_apply] using
          intervalIntegral.integral_smul c (intervalExtension a b f) }
  have L_apply (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
      L f t = intervalPrimitive a b f t := rfl
  exact LinearMap.mkContinuous L (b - a) fun f ↦ by
    apply (norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).2
    intro t
    rw [L_apply, intervalPrimitive_apply]
    calc
      ‖∫ s in a..(t : ℝ), intervalExtension a b f s‖ ≤ ‖f‖ * |(t : ℝ) - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
          norm_coe_le_norm f (projIccCM s)
      _ ≤ (b - a) * ‖f‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) (norm_nonneg f)

/-- The Volterra integral operator on `[a, b]` has operator norm at most the interval length. -/
theorem norm_intervalIntegralOperator_le (a b : ℝ) (hab : a ≤ b) :
    ‖intervalIntegralOperator (E := E) a b hab‖ ≤ b - a := by
  rw [intervalIntegralOperator]
  exact LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr hab) _

/-- Evaluating the Volterra operator at `t` integrates the input's constant extension from the left
endpoint to `t`. -/
@[simp]
theorem intervalIntegralOperator_apply (a b : ℝ) (hab : a ≤ b)
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalIntegralOperator a b hab f t =
      ∫ s in a..t, f (Set.projIcc a b hab s) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  rw [intervalIntegralOperator, LinearMap.mkContinuous_apply]
  simpa only [LinearMap.coe_mk, AddHom.coe_mk, intervalExtension_apply] using
    intervalPrimitive_apply a b f t

/-- Volterra integration on the unit interval, obtained from the general compact-interval
operator. -/
def unitIntervalIntegral :
    C(Set.Icc (0 : ℝ) 1, E) →L[ℝ] C(Set.Icc (0 : ℝ) 1, E) :=
  intervalIntegralOperator 0 1 zero_le_one

/-- The Volterra integral operator on the unit interval has operator norm at most one. -/
theorem norm_unitIntervalIntegral_le_one :
    ‖unitIntervalIntegral (E := E)‖ ≤ 1 := by
  simpa only [unitIntervalIntegral, sub_zero] using
    norm_intervalIntegralOperator_le (E := E) 0 1 zero_le_one

/-- Evaluating the Volterra operator at `t` integrates the input's constant extension from zero
to `t`. -/
@[simp]
theorem unitIntervalIntegral_apply (f : C(Set.Icc (0 : ℝ) 1, E))
    (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalIntegral f t =
      ∫ s in (0 : ℝ)..t, f (Set.projIcc 0 1 zero_le_one s) := by
  simpa only [unitIntervalIntegral] using intervalIntegralOperator_apply 0 1 zero_le_one f t

end IntervalIntegral

section Eval

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A family of continuous maps on a compact space that is differentiable in the uniform norm is
differentiable at every point, with derivative the value of the derivative there. -/
theorem hasDerivAt_apply {f : 𝕜 → C(K, F)} {f' : C(K, F)} {a : 𝕜} (h : HasDerivAt f f' a)
    (x : K) : HasDerivAt (fun y ↦ f y x) (f' x) a :=
  -- `h` is stated with the compact-open topology of `C(K, F)`; `by exact` matches it with the
  -- normed topology that `HasFDerivAt.comp_hasDerivAt` asks for.
  HasFDerivAt.comp_hasDerivAt (f := f) a (evalCLM (R := 𝕜) (M := F) x).hasFDerivAt (by exact h)

/-- A family of continuous maps on a compact space that is differentiable in the uniform norm is
continuous. -/
theorem continuous_of_forall_hasDerivAt {f f' : 𝕜 → C(K, F)} (h : ∀ a, HasDerivAt f (f' a) a) :
    Continuous f :=
  -- As in `ContinuousMap.hasDerivAt_apply`, `by exact` matches the compact-open topology of
  -- `Continuous f` with the normed topology of `HasDerivAt.continuousAt`.
  continuous_iff_continuousAt.2 fun a ↦ by exact HasDerivAt.continuousAt (F := C(K, F)) (h a)

end Eval

section Parameter

open Filter Metric Set Topology

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise derivatives give a derivative in the uniform norm when the family of
derivatives is continuous in that norm at the parameter. -/
theorem hasFDerivAt_of_apply {f : E → C(K, F)} {g : E → C(K, E →L[𝕜] F)} {a : E}
    (hf : ∀ᶠ x in 𝓝 a, ∀ t, HasFDerivAt (fun y ↦ f y t) (g x t) x)
    (hg : ContinuousAt g a) :
    HasFDerivAt f ((applyContinuousLinearMap (g a)).comp (ContinuousLinearMap.const 𝕜 K)) a := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hg.eventually (ball_mem_nhds (g a) hc)))
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ, fun x hx ↦ (norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_⟩
  have hb (y : E) (hy : y ∈ ball a δ) : ‖g y t - g a t‖ ≤ c :=
    ((g y - g a).norm_coe_le_norm t).trans
      (by rw [← dist_eq_norm]; exact (hd hy).2.le)
  simpa only [sub_apply, ContinuousLinearMap.comp_apply, applyContinuousLinearMap_apply,
    ContinuousLinearMap.const_apply_apply] using
    (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy ↦ ((hd hy).1 t).hasFDerivWithinAt) hb (mem_ball_self hδ) hx

/-- Pointwise derivatives of a curve of continuous maps give its derivative in the uniform norm
when the derivatives are continuous in that norm at the parameter. -/
theorem hasDerivAt_of_apply {f f' : 𝕜 → C(K, F)} {a : 𝕜}
    (hf : ∀ᶠ x in 𝓝 a, ∀ t, HasDerivAt (fun y ↦ f y t) (f' x t) x) (hf' : ContinuousAt f' a) :
    HasDerivAt f (f' a) a := by
  let L : C(F, 𝕜 →L[𝕜] F) := ⟨ContinuousLinearMap.toSpanSingleton 𝕜,
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 F).continuous⟩
  have hL (y : F) : L y = ContinuousLinearMap.toSpanSingleton 𝕜 y := rfl
  refine (hasFDerivAt_of_apply (g := fun x ↦ L.comp (f' x))
    (hf.mono fun x hx t ↦ (hx t).hasFDerivAt)
    ((ContinuousMap.continuous_postcomp _).continuousAt.comp hf')).hasDerivAt.congr_deriv ?_
  ext t
  simp only [ContinuousLinearMap.comp_apply, applyContinuousLinearMap_apply, comp_apply,
    ContinuousLinearMap.const_apply_apply, hL, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

end Parameter

end ContinuousMap
