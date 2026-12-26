/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Integrability of the applied derivative and of derivative energy densities

The derivative of a `C¹` function with compact support is continuous and compactly supported,
hence bounded. So along a strongly measurable family of points `G`, the derivative applied to an
integrable family of vectors `Z` is integrable: it is dominated by a constant times `‖Z‖`. No
finiteness of the measure is needed. Likewise, a directional derivative of a scalar `C¹` function
with compact support scales a locally integrable function to an integrable one.

Over any nontrivially normed field, squared norms of the derivative of a `C¹` map in two given
directions, and cutoff-weighted versions of them, are integrable when the map or the cutoff has
compact support. A weighted squared defect `c z * ‖fderiv w z e₁ + A z (fderiv w z e₂)‖ ^ 2` is
integrable when it vanishes off a compact set on which `c` and `A` are continuous, so they need
not be continuous elsewhere.

Integrability of the squared norm of the derivative implies integrability of the squared norm of
the derivative applied to any fixed vector. Conversely, for a map out of an `RCLike` field that
satisfies a Cauchy--Riemann equation `∂ₜu = A (∂ₛu)` with `‖A‖` bounded, integrability of the
squared norm of the real-direction derivative `∂ₛu` implies integrability of `‖du‖²`.
Precomposing with a measure-preserving continuous linear equivalence does not change whether
the squared norm of the derivative is integrable.

For a map which is `C¹` up to the boundary of a closed ball in a finite-dimensional real space,
every continuous function of its derivative is integrable on the open ball, for any measure finite
on compact sets, since the derivative extends continuously to the closed ball. For a map which is
`C¹` on a punctured ball, a pointwise bound `‖dv(e)‖² ≤ A g + B` in a fixed direction `e`, by a
function `g` integrable on the ball, makes `‖dv(e)‖²` integrable on the ball for any measure finite
on compact sets for which points are null, since the puncture is then a null set.

On a Euclidean product `ℝ × V`, the derivative of such a function in a fixed direction is also
integrable on the product of a half-line with `V`. On any product `X × Y`, the derivatives in the
first variable of the slices of a compactly supported `C¹` function, applied to a fixed vector,
have integrable squared norm for any measure finite on compact sets.

## Main results

* `TauCeti.integrable_fderiv_apply`: for `f` of class `C¹` with compact support, an a.e. strongly
  measurable `G` and an integrable `Z`, the map `x ↦ fderiv 𝕜 f (G x) (Z x)` is integrable.
* `TauCeti.integrable_fderiv_apply_of_tsupport_subset`: the same when `Z` is only integrable after
  cutting off to the points `x` with `G x` in a set `K` containing the topological support of `f`.
* `MeasureTheory.LocallyIntegrable.integrable_fderiv_smul`: for `φ` of class `C¹` with compact
  support and a locally integrable `g`, the map `x ↦ fderiv 𝕜 φ x v • g x` is integrable.
* `TauCeti.integrable_cutoff_fderiv_sq_mul_norm_sq`,
  `TauCeti.integrable_norm_fderiv_sq_add`, `TauCeti.integrable_cutoff_sq_mul_norm_fderiv_sq`,
  `TauCeti.integrable_mul_norm_defect_sq`: integrability of the derivative energy densities
  in two directions.
* `TauCeti.integrable_norm_fderiv_apply_sq`: integrability of `‖fderiv 𝕜 u z v‖ ^ 2` from
  integrability of `‖fderiv 𝕜 u z‖ ^ 2`.
* `LipschitzWith.memLp_norm_fderiv`,
  `LipschitzWith.integrable_norm_fderiv_sq`: `Lᵖ` and squared-energy integrability of
  `‖fderiv 𝕜 u‖` for a compactly supported Lipschitz map.
* `TauCeti.mul_integral_pow_mul_deriv_comp_smul_sq_le_integral_norm_fderiv_sq`: the weighted
  one-dimensional Dirichlet energy of a compactly supported Lipschitz radial function along a unit
  ray is bounded above by the full-space Dirichlet energy `∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ`.
* `TauCeti.integrableOn_norm_fderiv_sq_of_apply_I_eq`: integrability of `‖fderiv ℝ u z‖ ^ 2` from
  integrability of `‖fderiv ℝ u z 1‖ ^ 2` under a Cauchy--Riemann equation.
* `TauCeti.integrableOn_ball_comp_fderiv_of_contDiffOn`: for a map that is `C¹` on a closed ball,
  continuous functions of its derivative are integrable on the open ball.
* `TauCeti.integrableOn_sq_norm_fderiv_apply_ball_of_le_mul_add`: for a map that is `C¹` on a
  punctured ball, the squared norm of its derivative in a fixed direction is integrable on the ball
  if it is bounded by `A g + B` for a function `g` integrable on the ball.
* `ContinuousLinearEquiv.integrable_norm_fderiv_comp_sq_iff`: integrability of
  `‖fderiv (u ∘ e)‖ ^ 2` for a measure-preserving continuous linear equivalence `e` is that of
  `‖fderiv u‖ ^ 2`.
* `TauCeti.integrable_fderiv_apply_prod`: the directional derivative of a compactly supported
  `C¹` function on `ℝ × V` is integrable on the product of `Ioi a` with `V`.
* `TauCeti.integrable_norm_fderiv_slice_left_apply_sq`: the derivatives of the first-variable
  slices of a compactly supported `C¹` function on a product have integrable squared norm.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a `C¹` compactly supported function, evaluated along an a.e. strongly
measurable family of points `G` and applied to an integrable family of vectors `Z`, is integrable:
it is bounded by a constant times `‖Z‖`. -/
theorem integrable_fderiv_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : E → F}
    (hf : ContDiff 𝕜 1 f) (hfc : HasCompactSupport f) {G : α → E} (hG : AEStronglyMeasurable G μ)
    {Z : α → E} (hZ : Integrable Z μ) :
    Integrable (fun x ↦ fderiv 𝕜 f (G x) (Z x)) μ := by
  have hDf := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hDf.bounded_above_of_compact_support (hfc.fderiv 𝕜)
  exact (hZ.norm.const_mul C).mono'
    (Continuous.comp_aestronglyMeasurable₂ (g := fun (L : E →L[𝕜] F) w ↦ L w)
      (by fun_prop) (hDf.comp_aestronglyMeasurable hG) hZ.1)
    (.of_forall fun x ↦ (fderiv 𝕜 f _).le_of_opNorm_le (hC _) _)

/-- The derivative of a `C¹` compactly supported function `f`, evaluated along an a.e. strongly
measurable family of points `G` and applied to a family of vectors `Z`, is integrable as soon as
`Z` is integrable after cutting off to the points `x` with `G x ∈ K`, for a set `K` containing the
topological support of `f`: off `K` the derivative vanishes. -/
theorem integrable_fderiv_apply_of_tsupport_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : E → F} (hf : ContDiff 𝕜 1 f)
    (hfc : HasCompactSupport f) {K : Set E} (hfK : tsupport f ⊆ K) {G : α → E}
    (hG : AEStronglyMeasurable G μ) {Z : α → E}
    (hZ : Integrable ({x | G x ∈ K}.indicator Z) μ) :
    Integrable (fun x ↦ fderiv 𝕜 f (G x) (Z x)) μ :=
  (integrable_fderiv_apply hf hfc hG hZ).congr
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hxK : G x ∈ K
      · simp [hxK]
      · simp [hxK, fderiv_of_notMem_tsupport 𝕜 fun h ↦ hxK (hfK h)])

/-- A directional derivative of a scalar `C¹` function with compact support scales a locally
integrable function to an integrable one. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integrable_fderiv_smul [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {g : E → F} (hg : LocallyIntegrable g μ)
    {φ : E → 𝕜} (hφ : ContDiff 𝕜 1 φ) (hφc : HasCompactSupport φ) (v : E) :
    Integrable (fun x ↦ fderiv 𝕜 φ x v • g x) μ :=
  hg.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hφc.fderiv_apply (𝕜 := 𝕜) v)

/-- On a finite measure space, the squared operator norm of the derivative of a Lipschitz
map into a complete space is integrable. -/
theorem _root_.LipschitzWith.integrable_norm_fderiv_sq_of_isFiniteMeasure
    [MeasurableSpace E] [OpensMeasurableSpace E] [CompleteSpace F]
    {μ : Measure E} [IsFiniteMeasure μ] {u : E → F} {K : ℝ≥0} (hu : LipschitzWith K u) :
    Integrable (fun x ↦ ‖fderiv 𝕜 u x‖ ^ 2) μ := by
  borelize (E →L[𝕜] F)
  refine Integrable.of_bound ((measurable_fderiv 𝕜 u).norm.pow_const 2).aestronglyMeasurable
    ((K : ℝ) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz 𝕜 hu) 2

section Energy

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

/-- The cutoff-derivative error density of a `C¹` cutoff with compact support is integrable
against the squared norm of a continuous map. -/
theorem integrable_cutoff_fderiv_sq_mul_norm_sq [NormedSpace ℝ E] {u : E → F} {χ : E → ℝ}
    (hu : Continuous u) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (e₁ e₂ : E) :
    Integrable (fun z ↦ (fderiv ℝ χ z e₁ ^ 2 + fderiv ℝ χ z e₂ ^ 2) * ‖u z‖ ^ 2) μ := by
  have := hχ.continuous_fderiv one_ne_zero
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    (hc.fderiv ℝ).mono <| Function.support_subset_iff'.2 fun z hz ↦ by
      simp [Function.notMem_support.1 hz]

/-- The derivative energy of a compactly supported `C¹` map is integrable, in two directions. -/
theorem integrable_norm_fderiv_sq_add {w : E → F} (hw : ContDiff 𝕜 1 w) (hc : HasCompactSupport w)
    (e₁ e₂ : E) :
    Integrable (fun z ↦ ‖fderiv 𝕜 w z e₁‖ ^ 2 + ‖fderiv 𝕜 w z e₂‖ ^ 2) μ := by
  have := hw.continuous_fderiv one_ne_zero
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    (hc.fderiv 𝕜).mono <| Function.support_subset_iff'.2 fun z hz ↦ by
      simp [Function.notMem_support.1 hz]

/-- A cutoff-weighted derivative energy density of a `C¹` map is integrable when the weight has
compact support. -/
theorem integrable_cutoff_sq_mul_norm_fderiv_sq {u : E → F} {χ : E → ℝ} (hu : ContDiff 𝕜 1 u)
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (e₁ e₂ : E) :
    Integrable (fun z ↦ χ z ^ 2 * (‖fderiv 𝕜 u z e₁‖ ^ 2 + ‖fderiv 𝕜 u z e₂‖ ^ 2)) μ := by
  have := hu.continuous_fderiv one_ne_zero
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    hc.mono <| Function.support_subset_iff'.2 fun z hz ↦ by simp [Function.notMem_support.1 hz]

/-- A weighted squared defect `c z * ‖fderiv 𝕜 w z e₁ + A z (fderiv 𝕜 w z e₂)‖ ^ 2` of a `C¹` map
is integrable once it vanishes off a compact set on which the coefficients are continuous. -/
theorem integrable_mul_norm_defect_sq (e₁ e₂ : E) {w : E → F} {c : E → ℝ} {A : E → F →L[𝕜] F}
    {S : Set E} (hw : ContDiff 𝕜 1 w) (hc : ContinuousOn c S) (hS : IsCompact S)
    (hA : ContinuousOn A S)
    (hsub : Function.support
      (fun z ↦ c z * ‖fderiv 𝕜 w z e₁ + A z (fderiv 𝕜 w z e₂)‖ ^ 2) ⊆ S) :
    Integrable (fun z ↦ c z * ‖fderiv 𝕜 w z e₁ + A z (fderiv 𝕜 w z e₂)‖ ^ 2) μ := by
  have hdw := (hw.continuous_fderiv one_ne_zero).continuousOn (s := S)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp <|
    (hc.mul (((hdw.clm_apply continuousOn_const).add
      (hA.clm_apply (hdw.clm_apply continuousOn_const))).norm.pow 2)).integrableOn_compact hS

/-- If the squared norm of the derivative of a map into a complete space is integrable, then so is
the squared norm of the derivative applied to any fixed vector `v`: it is bounded by
`‖v‖ ^ 2 * ‖fderiv 𝕜 u z‖ ^ 2`. -/
theorem integrable_norm_fderiv_apply_sq [CompleteSpace F] {ν : Measure E} {u : E → F}
    (h : Integrable (fun z ↦ ‖fderiv 𝕜 u z‖ ^ 2) ν) (v : E) :
    Integrable (fun z ↦ ‖fderiv 𝕜 u z v‖ ^ 2) ν := by
  borelize F
  refine (h.const_mul (‖v‖ ^ 2)).mono'
    ((measurable_fderiv_apply_const 𝕜 u v).norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [norm_pow, norm_norm, ← mul_pow, mul_comm]
  gcongr
  exact (fderiv 𝕜 u z).le_opNorm v

/-- The operator norm of the Fréchet derivative of a compactly supported `K`-Lipschitz map into
a complete space belongs to `Lᵖ` for every `p ∈ [0, ∞]`. -/
theorem _root_.LipschitzWith.memLp_norm_fderiv [CompleteSpace F] {p : ℝ≥0∞} {K : ℝ≥0} {u : E → F}
    (hu : LipschitzWith K u) (hsupp : HasCompactSupport u) :
    MemLp (fun x ↦ ‖fderiv 𝕜 u x‖) p μ := by
  borelize (E →L[𝕜] F)
  refine (hsupp.fderiv 𝕜).norm.memLp_of_bound
    (measurable_fderiv 𝕜 u).norm.aestronglyMeasurable K
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_fderiv_le_of_lipschitz 𝕜 hu

/-- The squared operator norm of the Fréchet derivative of a compactly supported `K`-Lipschitz
map into a complete space is integrable. -/
theorem _root_.LipschitzWith.integrable_norm_fderiv_sq [CompleteSpace F] {K : ℝ≥0} {u : E → F}
    (hu : LipschitzWith K u) (hsupp : HasCompactSupport u) :
    Integrable (fun x ↦ ‖fderiv 𝕜 u x‖ ^ 2) μ := by
  borelize (E →L[𝕜] F)
  have hmem : MemLp (fun x ↦ ‖fderiv 𝕜 u x‖) 2 μ :=
    hu.memLp_norm_fderiv (𝕜 := 𝕜) hsupp
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
    (memLp_two_iff_integrable_sq_norm (measurable_fderiv 𝕜 u).norm.aestronglyMeasurable).1 hmem

end Energy

section Radial

/-- For a compactly supported `K`-Lipschitz radial real function `v : E → ℝ` on a finite-dimensional
real inner product space with an additive Haar measure `μ`, the weighted one-dimensional Dirichlet
energy along a unit ray `r ↦ v (r • e₀)` on `(0, ∞)` is bounded above by the full-space
Dirichlet energy `∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ`. -/
theorem mul_integral_pow_mul_deriv_comp_smul_sq_le_integral_norm_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {v : E → ℝ} (hv_lip : LipschitzWith K v) (hv_supp : HasCompactSupport v)
    (hv_rad : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    (Module.finrank ℝ E : ℝ) * (μ.real (Metric.ball (0 : E) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
          (deriv (fun r : ℝ ↦ v (r • e₀)) r) ^ 2) ≤
      ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ := by
  set n := Module.finrank ℝ E with hn_def
  have hv_grad_int := hv_lip.integrable_norm_fderiv_sq (𝕜 := ℝ) (μ := μ) hv_supp
  have hgrad_rad : ∀ x y : E, ‖x‖ = ‖y‖ → ‖fderiv ℝ v x‖ ^ 2 = ‖fderiv ℝ v y‖ ^ 2 :=
    fun x y hxy ↦ by rw [norm_fderiv_eq_of_norm_eq hv_rad hxy]
  have hφ_int : IntegrableOn (fun r ↦ r ^ (n - 1) * ‖fderiv ℝ v (r • e₀)‖ ^ 2) (Ioi 0) := by
    simpa only [smul_eq_mul, ← hn_def] using
      (integrable_iff_integrableOn_Ioi_of_radial μ hgrad_rad he₀).mp hv_grad_int
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * (deriv (fun s : ℝ ↦ v (s • e₀)) r) ^ 2 ≤
      r ^ (n - 1) * ‖fderiv ℝ v (r • e₀)‖ ^ 2 := fun r (hr : 0 < r) ↦
    mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_comp_smul_le hv_rad he₀ hr) 2)
      (pow_nonneg hr.le _)
  have hderiv_int :
      IntegrableOn (fun r ↦ r ^ (n - 1) * (deriv (fun s : ℝ ↦ v (s • e₀)) r) ^ 2) (Ioi 0) :=
    hφ_int.mono' (((continuous_pow (n - 1)).measurable.mul
      ((measurable_deriv fun s : ℝ ↦ v (s • e₀)).pow_const 2)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mem_Ioi.1 hr).le _) (sq_nonneg _))]
        exact hpt r hr)
  have hrad_le : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (deriv (fun s : ℝ ↦ v (s • e₀)) r) ^ 2 ≤
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ‖fderiv ℝ v (r • e₀)‖ ^ 2 :=
    setIntegral_mono_on hderiv_int hφ_int measurableSet_Ioi hpt
  calc (n : ℝ) * (μ.real (Metric.ball (0 : E) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (deriv (fun s : ℝ ↦ v (s • e₀)) r) ^ 2)
      ≤ (n : ℝ) * (μ.real (Metric.ball (0 : E) 1) *
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ‖fderiv ℝ v (r • e₀)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_le measureReal_nonneg)
          (Nat.cast_nonneg n)
    _ = ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ :=
        (integral_eq_mul_integral_Ioi_of_radial μ hgrad_rad he₀).symm

end Radial

section CauchyRiemann

variable {K : Type*} [RCLike K] [MeasurableSpace K] [OpensMeasurableSpace K] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **Energy from the real-direction energy.** If `u : K → G` out of an `RCLike` field satisfies the
Cauchy--Riemann equation `∂ₜu = A z (∂ₛu)` on a measurable set `s`, with `‖A z‖ ≤ M` there, and
`‖∂ₛu‖²` is integrable on `s`, then so is `‖du‖²`: it is bounded by `(1 + M)² ‖∂ₛu‖²`. -/
theorem integrableOn_norm_fderiv_sq_of_apply_I_eq {ν : Measure K} {u : K → G}
    {A : K → G →L[ℝ] G} {M : ℝ} {s : Set K} (hs : MeasurableSet s)
    (hCR : ∀ z ∈ s, fderiv ℝ u z RCLike.I = A z (fderiv ℝ u z 1)) (hA : ∀ z ∈ s, ‖A z‖ ≤ M)
    (h : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) s ν) :
    IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) s ν := by
  borelize (K →L[ℝ] G)
  refine (h.const_mul ((1 + M) ^ 2)).mono'
    ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (.of_forall fun z hz ↦ ?_))
  rw [norm_pow, norm_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((fderiv ℝ u z).norm_le_of_apply_I_eq (hCR z hz) (hA z hz) le_rfl) 2

end CauchyRiemann
section ClosedBall

variable {H V W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [OpensMeasurableSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W]

/-- If `u` is `C¹` on the closed ball `‖z - z₀‖ ≤ b` of a finite-dimensional real space, then for
every continuous `F` the function `z ↦ F (Du z)` is integrable on the open ball for any measure
finite on compact sets: the differential of `u` extends continuously to the closed ball. -/
theorem integrableOn_ball_comp_fderiv_of_contDiffOn {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
    {F : (H →L[ℝ] V) → W} (hF : Continuous F) {u : H → V} {z₀ : H} {b : ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.closedBall z₀ b)) :
    IntegrableOn (fun z ↦ F (fderiv ℝ u z)) (Metric.ball z₀ b) μ := by
  rcases le_or_gt b 0 with hb | hb
  · simp [Metric.ball_eq_empty.mpr hb]
  have hDu := hu.continuousOn_fderivWithin (uniqueDiffOn_closedBall z₀ hb) le_rfl
  refine (((hF.comp_continuousOn hDu).integrableOn_compact
    (ProperSpace.isCompact_closedBall z₀ b)).mono_set Metric.ball_subset_closedBall).congr_fun
    (fun z hz ↦ ?_) Metric.isOpen_ball.measurableSet
  -- On the open ball the derivative within the closed ball is the derivative.
  rw [Function.comp_apply, fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem hz)]

end ClosedBall

section PuncturedBall

open Metric

/-- **Finite energy from a pointwise bound.** If `v` is `C¹` on the punctured ball
`B_R(w₀) \ {w₀}` of a proper real normed space, with `‖dv(e)‖² ≤ A g + B` there for a fixed
direction `e` and a function `g` integrable on the ball, then `‖dv(e)‖²` is integrable on the ball,
for any measure finite on compact sets for which points are null. -/
theorem integrableOn_sq_norm_fderiv_apply_ball_of_le_mul_add {H W : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μ : Measure H} [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {v : H → W} {g : H → ℝ} {w₀ : H} {R A B : ℝ} (e : H)
    (hv : ContDiffOn ℝ 1 v (ball w₀ R \ {w₀})) (hg : IntegrableOn g (ball w₀ R) μ)
    (hvg : ∀ w ∈ ball w₀ R \ {w₀}, ‖fderiv ℝ v w e‖ ^ 2 ≤ A * g w + B) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ v w e‖ ^ 2) (ball w₀ R) μ := by
  have hS : IsOpen (ball w₀ R \ {w₀}) := isOpen_ball.sdiff isClosed_singleton
  -- The puncture is a null set, so integrability on the punctured ball suffices.
  exact (integrableOn_of_le_mul_add hS.measurableSet
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    ((((hv.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const).norm.pow
      2).aestronglyMeasurable hS.measurableSet)
    (hg.mono_set sdiff_subset) (fun _ _ ↦ sq_nonneg _) hvg).congr_set_ae
      (sdiff_null_ae_eq_self (measure_singleton _)).symm

end PuncturedBall

section CompContinuousLinearEquiv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure E} {ν : Measure F}

/-- Precomposing a map with a measure-preserving continuous linear equivalence `e` does not change
whether the squared norm of its derivative is integrable: the two derivatives differ by
composition with `e` or with its inverse, which change norms by at most `‖e‖` and `‖e.symm‖`. -/
theorem _root_.ContinuousLinearEquiv.integrable_norm_fderiv_comp_sq_iff (e : E ≃L[𝕜] F)
    (he : MeasurePreserving e μ ν) {u : F → G} :
    Integrable (fun w ↦ ‖fderiv 𝕜 (u ∘ e) w‖ ^ 2) μ ↔
      Integrable (fun z ↦ ‖fderiv 𝕜 u z‖ ^ 2) ν := by
  have hemb : MeasurableEmbedding e := by
    simpa only [e.coe_toHomeomorph] using e.toHomeomorph.measurableEmbedding
  rw [← he.integrable_comp_emb hemb]
  have hcomp (w : E) : fderiv 𝕜 (u ∘ e) w = (fderiv 𝕜 u (e w)).comp (e : E →L[𝕜] F) :=
    e.comp_right_fderiv
  have hsq {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b * c) : ‖a ^ 2‖ ≤ c ^ 2 * b ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, mul_comm c]
    gcongr
  constructor
  · intro h
    refine (h.const_mul (‖(e.symm : F →L[𝕜] E)‖ ^ 2)).mono'
      (((measurable_fderiv 𝕜 u).comp he.measurable).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ hsq (norm_nonneg _) ?_)
    have h' : fderiv 𝕜 u (e w) = (fderiv 𝕜 (u ∘ e) w).comp (e.symm : F →L[𝕜] E) := by
      ext v
      simp [hcomp]
    rw [h']
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · intro h
    refine (h.const_mul (‖(e : E →L[𝕜] F)‖ ^ 2)).mono'
      ((measurable_fderiv 𝕜 (u ∘ e)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ hsq (norm_nonneg _) ?_)
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _

end CompContinuousLinearEquiv

section Prod

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The directional derivative of a compactly supported `C¹` function is integrable on the
product of `Ioi a` with `V`. -/
theorem integrable_fderiv_apply_prod {g : WithLp 2 (ℝ × V) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (a : ℝ) (d : WithLp 2 (ℝ × V)) :
    Integrable (fun z : ℝ × V ↦ fderiv ℝ g (WithLp.toLp 2 z) d)
      ((volume.restrict (Ioi a)).prod volume) := by
  have hdc : Continuous fun x ↦ fderiv ℝ g x d :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h : Integrable (fun x ↦ fderiv ℝ g x d) volume :=
    hdc.integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) d)
  have hprod :=
    (WithLp.volume_preserving_toLp ℝ V).integrable_comp h.aestronglyMeasurable |>.mpr h
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hprod.integrableOn

/-- The derivatives in the first variable of the slices `x ↦ Ξ (x, y)` of a compactly supported
`C¹` function `Ξ` on a product, applied to a fixed vector `d`, have integrable squared norm for any
measure finite on compact sets: they are the values of the continuous compactly supported function
`p ↦ dΞ p (d, 0)`. -/
theorem integrable_norm_fderiv_slice_left_apply_sq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [MeasurableSpace X]
    [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)] {ρ : Measure (X × Y)}
    [IsFiniteMeasureOnCompacts ρ] {Ξ : X × Y → F} (hΞ : ContDiff 𝕜 1 Ξ)
    (hΞc : HasCompactSupport Ξ) (d : X) :
    Integrable (fun p : X × Y ↦ ‖fderiv 𝕜 (fun x ↦ Ξ (x, p.2)) p.1 d‖ ^ 2) ρ := by
  have h (p : X × Y) : fderiv 𝕜 (fun x ↦ Ξ (x, p.2)) p.1 d = fderiv 𝕜 Ξ p (d, 0) := by
    rw [fderiv_slice_left ((hΞ.differentiable one_ne_zero) (p.1, p.2))]
    simp
  simp_rw [h]
  exact ((hΞ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_norm_sq_of_hasCompactSupport (hΞc.fderiv_apply 𝕜 (d, 0))

end Prod

end TauCeti
