/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of continuous functions on a compact space

Throughout, `X` is a compact space whose measurable sets include the open sets
(`OpensMeasurableSpace X`). On such a space, every continuous function is integrable against a
finite measure (`Continuous.integrable_of_compactSpace`, `ContinuousMap.integrable`), as is its
product with an integrable function against any measure
(`MeasureTheory.Integrable.mul_continuous_of_compactSpace`). Likewise a function continuous on a
compact set `K` is integrable against every finite measure on the subtype `K`
(`ContinuousOn.integrable_subtype_of_isCompact`). When the finite measure is positive on
nonempty open sets, a continuous nonnegative function with integral zero vanishes
(`Continuous.eq_zero_of_integral_eq_zero_of_nonneg`), as does a continuous `u` with
`∫ ⟪u, u⟫ dμ = 0` (`Continuous.eq_zero_of_integral_inner_self_eq_zero`), and a pointwise bound
`u + v ≤ C (p + q)` between continuous real functions integrates to the same bound on integrals
(`TauCeti.integral_add_integral_le_mul_of_forall_le`). Integration against a finite
measure is Lipschitz, hence continuous, in the integrand for the sup norm on `C(X, E)`
(`MeasureTheory.Measure.lipschitzWith_integral_continuousMap`,
`TauCeti.continuous_integral_continuousMap`). This is what lets an identity between integrals
pass from a dense subset of `C(X, E)` to all of it. Consequently, integrating a jointly continuous
function of a parameter and of `x ∈ X` gives a continuous function of the parameter
(`TauCeti.continuous_parametric_integral_of_compactSpace`).

For `𝕜 = ℝ` or `ℂ`, integration against a finite measure is a positive linear functional on
`C(X, 𝕜)` (`ContinuousMap.integralPositiveLinearMap`), the compact-space, `𝕜`-valued counterpart of
Mathlib's `CompactlySupportedContinuousMap.integralPositiveLinearMap`. For `𝕜 = ℂ` it is a positive
functional on the commutative C⋆-algebra `C(X, ℂ)`, and a state when the measure is a probability
measure. In particular, integration against a probability measure concentrated on a compact set `K`
is a state on `C(K, 𝕜)` (`ContinuousMap.integralPositiveLinearMap_comap_subtypeVal_one`).

A `𝕜`-linear functional on `C(X, 𝕜)` that agrees with integration on real functions agrees with it
everywhere (`LinearMap.apply_eq_integral_of_forall_realToRCLike`), since every `f : C(X, 𝕜)` is
`re f + i im f`. This turns a Riesz–Markov–Kakutani measure of a real positive functional into a
representation of its complexification.

More generally, pairing `f : C(X, E)` through a continuous `𝕜`-bilinear map
`B : E →L[𝕜] F →L[𝕜] G` with an `L¹` weight `g : X → F` produces an integrable integrand against
any Borel-compatible measure `μ` (`ContinuousLinearMap.integrable_bilin_continuousMap_left`), and
`f ↦ ∫ x, B (f x) (g x) ∂μ` defines a continuous `𝕜`-linear operator
`ContinuousLinearMap.continuousMapIntegralCLM : C(X, E) →L[𝕜] G` of norm at most
`‖B‖ * ∫ x, ‖g x‖ ∂μ`.
-/

public section

open MeasureTheory Set
open scoped ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

section Integrable

/-- On a compact space, a continuous function is integrable against every finite measure. -/
theorem Continuous.integrable_of_compactSpace {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- On a compact space, a continuous function is integrable against every finite measure. -/
theorem ContinuousMap.integrable {E : Type*} [NormedAddCommGroup E] (f : C(X, E))
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  f.continuous.integrable_of_compactSpace

/-- A function continuous on a compact set `K` is integrable against every finite measure on the
subtype `K`. -/
theorem ContinuousOn.integrable_subtype_of_isCompact {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] {K : Set Y} [MeasurableSpace K] [OpensMeasurableSpace K] {f : Y → E}
    (hf : ContinuousOn f K) (hK : IsCompact K) {μ : Measure K} [IsFiniteMeasure μ] :
    Integrable (fun y : K ↦ f y) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact hf.domRestrict.integrable_of_compactSpace

/-- On a compact space, the product of an integrable function with a continuous function is
integrable. -/
theorem MeasureTheory.Integrable.mul_continuous_of_compactSpace {𝕜 : Type*} [NormedRing 𝕜]
    {φ f : X → 𝕜} {μ : Measure X} (hφ : Integrable φ μ) (hf : Continuous f) :
    Integrable (fun x ↦ φ x * f x) μ :=
  hφ.mul_of_top_left (hf.memLp_top_of_hasCompactSupport (.of_compactSpace _) μ)

/-- On a compact space with a finite measure `μ` positive on nonempty open sets, a continuous
nonnegative function with integral zero vanishes. -/
theorem Continuous.eq_zero_of_integral_eq_zero_of_nonneg {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {u : X → ℝ} (hu : Continuous u) (hu₀ : 0 ≤ u) (h : ∫ x, u x ∂μ = 0) :
    u = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  exact (hu.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _) hu₀ hx).ne' h

/-- On a compact space with a finite measure `μ` positive on nonempty open sets, a continuous
function `u` with values in an inner product space and `∫ ⟪u, u⟫ dμ = 0` vanishes. -/
theorem Continuous.eq_zero_of_integral_inner_self_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {u : X → E} (hu : Continuous u) (h : ∫ x, inner 𝕜 (u x) (u x) ∂μ = 0) :
    u = 0 := by
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal,
    RCLike.ofReal_eq_zero] at h
  have h₀ := (hu.norm.pow 2).eq_zero_of_integral_eq_zero_of_nonneg (fun _ ↦ sq_nonneg _) h
  exact funext fun x ↦ by simpa using congrFun h₀ x

/-- On a compact space, a pointwise bound `u + v ≤ C (p + q)` between continuous real functions
integrates to `∫ u + ∫ v ≤ C (∫ p + ∫ q)` against a finite measure. This is how pointwise bounds on
a value and on its derivative give a bound on squared `H¹` norms. -/
theorem TauCeti.integral_add_integral_le_mul_of_forall_le {μ : Measure X} [IsFiniteMeasure μ]
    {u v p q : X → ℝ} (hu : Continuous u) (hv : Continuous v) (hp : Continuous p)
    (hq : Continuous q) {C : ℝ} (h : ∀ x, u x + v x ≤ C * (p x + q x)) :
    ∫ x, u x ∂μ + ∫ x, v x ∂μ ≤ C * (∫ x, p x ∂μ + ∫ x, q x ∂μ) := by
  rw [← integral_add hu.integrable_of_compactSpace hv.integrable_of_compactSpace,
    ← integral_add hp.integrable_of_compactSpace hq.integrable_of_compactSpace,
    ← integral_const_mul]
  exact integral_mono (hu.add hv).integrable_of_compactSpace
    (continuous_const.mul (hp.add hq)).integrable_of_compactSpace h

end Integrable

section integralPositiveLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ]

/-- Integration against a finite measure on a compact space, as a positive linear functional on
`C(X, 𝕜)`. -/
noncomputable def ContinuousMap.integralPositiveLinearMap : C(X, 𝕜) →ₚ[𝕜] 𝕜 :=
  PositiveLinearMap.mk₀
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add (f.integrable μ) (g.integrable μ)
      map_smul' c f := integral_smul c f }
    fun _ hf ↦ integral_nonneg fun x ↦ hf x

/-- `ContinuousMap.integralPositiveLinearMap μ` integrates against `μ`. -/
@[simp]
theorem ContinuousMap.integralPositiveLinearMap_apply (f : C(X, 𝕜)) :
    integralPositiveLinearMap μ f = ∫ x, f x ∂μ :=
  (rfl)

/-- Integration against `μ` sends the constant function `1` to the total mass of `μ`, so it is a
state exactly when `μ` is a probability measure. -/
theorem ContinuousMap.integralPositiveLinearMap_one :
    integralPositiveLinearMap μ (1 : C(X, 𝕜)) = (μ.real univ : 𝕜) := by
  simp [integral_const, RCLike.real_smul_eq_coe_mul]

end integralPositiveLinearMap

/-- Integration against a probability measure `μ` on a Hausdorff space concentrated on a compact
set `K` is a state on `C(K, 𝕜)`. -/
theorem ContinuousMap.integralPositiveLinearMap_comap_subtypeVal_one {X 𝕜 : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [RCLike 𝕜]
    {K : Set X} [CompactSpace K] {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) :
    integralPositiveLinearMap (μ.comap ((↑) : K → X)) (1 : C(K, 𝕜)) = 1 := by
  have hK : MeasurableSet K := (isCompact_iff_compactSpace.2 ‹_›).isClosed.measurableSet
  rw [integralPositiveLinearMap_one, Measure.real,
    (MeasurableEmbedding.subtypeVal hK).comap_apply]
  simp [(prob_compl_eq_zero_iff hK).1 hμ]

/-- On a compact space, a `𝕜`-linear functional `φ` on `C(X, 𝕜)` that agrees with integration
against a finite measure `μ` on real functions is integration against `μ`. -/
theorem LinearMap.apply_eq_integral_of_forall_realToRCLike {𝕜 : Type*} [RCLike 𝕜]
    (φ : C(X, 𝕜) →ₗ[𝕜] 𝕜) {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ g : C(X, ℝ), φ (g.realToRCLike 𝕜) = ((∫ x, g x ∂μ : ℝ) : 𝕜)) (f : C(X, 𝕜)) :
    φ f = ∫ x, f x ∂μ := by
  -- Split `f` into its real and imaginary parts, and apply the real case to each.
  let u : C(X, ℝ) := f.rclikeToReal
  let v : C(X, ℝ) := ⟨fun x ↦ RCLike.im (f x), by fun_prop⟩
  have hf : f = u.realToRCLike 𝕜 + (RCLike.I : 𝕜) • v.realToRCLike 𝕜 := by
    ext x
    simp [u, v, mul_comm RCLike.I]
  rw [← integral_re_add_im (f.integrable μ), congrArg φ hf]
  -- By linearity of `φ` and `h`, both sides are now `∫ re f + (∫ im f) * I`.
  simp [h, u, v, mul_comm]

section LipschitzIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a compact space whose measurable sets include the open sets, integration against a finite
measure `μ` is Lipschitz in the integrand, with constant the total mass of `μ`, for the sup norm
on `C(X, E)`. -/
theorem MeasureTheory.Measure.lipschitzWith_integral_continuousMap (μ : Measure X)
    [IsFiniteMeasure μ] : LipschitzWith (μ univ).toNNReal fun f : C(X, E) ↦ ∫ x, f x ∂μ :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [dist_eq_norm, ← integral_sub (f.integrable μ) (g.integrable μ),
      sub_apply, mul_comm, measureReal_def, ENNReal.coe_toNNReal_eq_toReal] using
      norm_integral_le_of_norm_le_const (ae_of_all μ fun x ↦ (f - g).norm_coe_le_norm x)

/-- On a compact space whose measurable sets include the open sets, integration against a finite
measure is a continuous function of the integrand for the topology of uniform convergence on
`C(X, E)`. -/
@[fun_prop]
theorem TauCeti.continuous_integral_continuousMap {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous fun f : C(X, E) ↦ ∫ x, f x ∂μ :=
  μ.lipschitzWith_integral_continuousMap.continuous

/-- Integrating a jointly continuous function `f y x` in `x` against a finite measure on a compact
space gives a continuous function of the parameter `y`: `y ↦ f y` is continuous for the sup norm,
and so is integration. -/
theorem TauCeti.continuous_parametric_integral_of_compactSpace {Y : Type*} [TopologicalSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f : Y → X → E} (hf : Continuous (Function.uncurry f)) :
    Continuous fun y ↦ ∫ x, f y x ∂μ :=
  ((continuous_integral_continuousMap (μ := μ)).comp
    (ContinuousMap.curry ⟨_, hf⟩).continuous).congr fun y ↦ by simp

end LipschitzIntegral

namespace ContinuousLinearMap

open Filter

variable {𝕜 E F G : Type*} {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section Integrable

/-- Pairing a continuous map on a compact space with an integrable function through a continuous
bilinear map yields an integrable function, even when the ambient measure is infinite. -/
theorem integrable_bilin_continuousMap_left (B : E →L[𝕜] F →L[𝕜] G) (f : C(X, E))
    {g : X → F} (hg : Integrable g μ) :
    Integrable (fun x ↦ B (f x) (g x)) μ :=
  B.integrable_of_bilin_of_bdd_left ‖f‖ f.continuous.aestronglyMeasurable_of_compactSpace
    (Eventually.of_forall f.norm_coe_le_norm) hg

/-- Pairing an integrable function with a continuous map on a compact space through a continuous
bilinear map yields an integrable function. -/
theorem integrable_bilin_continuousMap_right (B : E →L[𝕜] F →L[𝕜] G) {f : X → E}
    (hf : Integrable f μ) (g : C(X, F)) :
    Integrable (fun x ↦ B (f x) (g x)) μ := by
  simpa only [flip_apply] using B.flip.integrable_bilin_continuousMap_left g hf

end Integrable

section IntegralCLM

variable [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]

/-- Weighted Bochner integration `f ↦ ∫ x, B (f x) (g x) ∂μ` on a compact space as a continuous
`𝕜`-linear map `C(X, E) →L[𝕜] G`. For an incomplete codomain `G`, Mathlib defines the Bochner
integral to be zero, so this operator is zero as well. -/
noncomputable def continuousMapIntegralCLM (B : E →L[𝕜] F →L[𝕜] G) {g : X → F}
    (hg : Integrable g μ) : C(X, E) →L[𝕜] G :=
  B.integralBilinCLM (ContinuousMap.evalCLM 𝕜)
    (fun f ↦ f.norm_coe_le_norm)
    (fun f ↦ f.continuous.aestronglyMeasurable_of_compactSpace) hg

/-- Applying `B.continuousMapIntegralCLM hg` to `f` evaluates `∫ x, B (f x) (g x) ∂μ`. -/
@[simp]
theorem continuousMapIntegralCLM_apply (B : E →L[𝕜] F →L[𝕜] G) {g : X → F}
    (hg : Integrable g μ) (f : C(X, E)) :
    B.continuousMapIntegralCLM hg f = ∫ x, B (f x) (g x) ∂μ := by
  exact B.integralBilinCLM_apply (ContinuousMap.evalCLM 𝕜) _ _ hg f

/-- The operator norm of `B.continuousMapIntegralCLM hg` is bounded by `‖B‖ * ∫ x, ‖g x‖ ∂μ`. -/
theorem norm_continuousMapIntegralCLM_le (B : E →L[𝕜] F →L[𝕜] G) {g : X → F}
    (hg : Integrable g μ) :
    ‖B.continuousMapIntegralCLM hg‖ ≤ ‖B‖ * ∫ x, ‖g x‖ ∂μ :=
  B.norm_integralBilinCLM_le _ _ _ hg

/-- Pairing through the zero bilinear map induces the zero integration operator. -/
@[simp]
theorem continuousMapIntegralCLM_zero_left {g : X → F} (hg : Integrable g μ) :
    (0 : E →L[𝕜] F →L[𝕜] G).continuousMapIntegralCLM hg = 0 := by
  ext f
  simp

/-- Pairing against the zero weight induces the zero integration operator. -/
@[simp]
theorem continuousMapIntegralCLM_zero_right (B : E →L[𝕜] F →L[𝕜] G) :
    B.continuousMapIntegralCLM (integrable_zero X F μ) = 0 := by
  ext f
  simp

end IntegralCLM

end ContinuousLinearMap
