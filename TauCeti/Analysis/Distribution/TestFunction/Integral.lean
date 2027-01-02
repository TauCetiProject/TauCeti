/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Geometry.Manifold.Measure.PeakFunction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrals of test functions against measures

Let `Ω` be an open set of a real normed space `E`. A test function `φ ∈ 𝓓^{n}(Ω, F)` restricts to
a compactly supported continuous function on the subspace `Ω`, with topological support
`((↑) : Ω → E) ⁻¹' tsupport φ`. Let `ν` be a measure on `Ω`. If `K ⊆ E` contains the ordinary
support of `φ` and its preimage `K' = ((↑) : Ω → E) ⁻¹' K` has finite measure, then
`‖∫ φ dν‖ ≤ ν(K') ‖φ‖_∞`.

The integrability, normalization, positivity and determination results assume that open sets
in `E` are measurable. Under this assumption, integration against a measure finite on compact
sets gives a distribution of order zero by the estimate above. A test function pairs integrably
with any locally integrable function on `Ω` through a continuous bilinear or sesquilinear map.

In finite dimensions every nonempty open subset of the domain contains a nonnegative integral-one
test for any measure finite on compact sets and positive on nonempty open sets. We use the smooth
peak from `TauCeti.exists_contMDiff_nonneg_tsupport_subset_integral_eq_one`. These tests
recover the coefficient of a constant distribution on arbitrarily small neighborhoods. For such
a measure, every nonzero test function has positive squared-norm integral over `Ω`.

Against a left-invariant Borel measure, the directional derivative of a `C^n` test function
(`1 ≤ n`) has integral zero. A nonzero integral would force the measure to be Haar, so Mathlib's
integration by parts against the constant function `1` applies.

On a finite-dimensional space, against a measure finite on compact sets and positive on nonempty
open sets, a continuous Banach-valued function on an open set is determined there by its integrals
against smooth compactly supported functions, by Mathlib's fundamental lemma of the calculus of
variations. These integrals determine Banach-valued test functions on any real normed space.

## Main definitions

* `TestFunction.toCompactlySupportedContinuousMap`: the restriction of a test function on `Ω` to a
  compactly supported continuous function on the subspace `Ω`.

## Main results

* `TestFunction.tsupport_toCompactlySupportedContinuousMap`: the topological support of this
  restriction is `((↑) : Ω → E) ⁻¹' tsupport φ`.
* `TestFunction.coe_extendZero_toCompactlySupportedContinuousMap`: extending this restriction by
  zero (`CompactlySupportedContinuousMap.extendZero`) recovers the test function.
* `TestFunction.norm_integral_le_measureReal_mul_norm`: the sup-norm estimate above.
* `TestFunction.integrable_subtype`: a test function on `Ω` is integrable against every measure
  on `Ω` that is finite on compact sets.
* `TestFunction.integrable_alternatizeUncurryFin_fderiv_smulRight`: alternating `a ↦ Dφ(a) • g`
  gives an integrable field for `g` a locally integrable field of alternating forms.
* `TestFunction.measureReal_le_integral`: such a measure gives a set at most the integral of a
  nonnegative test function that is at least one on it.
* `TestFunction.integrable_bilin_subtype`: `x ↦ B (φ x) (g x)` is integrable for `g` locally
  integrable for a measure on `Ω` and a continuous bilinear or sesquilinear map `B`.
* `TestFunction.integral_smul_congr_of_eqOn`: `∫ φ • g₁ ∂μ = ∫ φ • g₂ ∂μ` whenever `g₁ = g₂` on `Ω`.
* `TestFunction.integralAgainstBilinCLM_congr_ae`: Mathlib's pairing
  `TestFunction.integralAgainstBilinCLM B μ g` only depends on `g` almost everywhere on `Ω`.
* `TestFunction.integralAgainstBilinCLM_add`, `TestFunction.integralAgainstBilinCLM_smul`: it is
  additive in `g` on locally integrable functions, and homogeneous.
* `TestFunction.integralAgainstBilinCLM_comp_monoCLM`: its restriction to a smaller open set.
* `TestFunction.integrable_smul_of_continuousOn`: `x ↦ φ x • f x` is integrable for `f` continuous
  on a set containing the topological support of `φ`.
* `TestFunction.norm_integral_smul_le_of_norm_le`: `‖∫ φ • f ∂μ‖ ≤ C D μ(Ω)` when `φ` and `f` are
  bounded by `C` and `D` on `Ω`.
* `TestFunction.integrable_inner_subtype`: the pairing `⟪φ x, v x⟫_𝕜` of a test vector field with
  a locally integrable field is integrable.
* `TestFunction.enorm_integral_inner_le_withDensity`: the pairing of a test field supported in `U`
  and bounded by `1` with `v` is at most the mass of `|v| m` on `U`.
* `TestFunction.exists_nonneg_integral_eq_one`: a nonnegative integral-one test supported in any
  nonempty open subset of the domain.
* `TestFunction.exists_integral_eq`: every vector of a Banach space is the integral of such a
  test function.
* `TestFunction.setIntegral_norm_sq_pos`: `0 < ∫_Ω ‖φ‖²` for a nonzero test function `φ`.
* `TestFunction.integral_lineDeriv_eq_zero`: `∫ ∂_w φ dμ = 0` for any `C^n` test function with
  `1 ≤ n` and any left-invariant Borel measure `μ`.
* `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero`: a continuous Banach-valued function on
  an open set `U` vanishes there if its integrals against smooth tests supported in `U` vanish.
* `TestFunction.ext_of_forall_integral_smul_eq`: a Banach-valued test function is determined by
  its integrals against smooth compactly supported functions.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions BoundedContinuousFunction CompactlySupported InnerProductSpace ENNReal

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

section ToCompactlySupported

/-- The restriction of a test function on `Ω` to a compactly supported continuous function on the
subspace `Ω`. -/
def toCompactlySupportedContinuousMap (φ : 𝓓^{n}(Ω, F)) : C_c(Ω, F) where
  toFun x := φ x
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro' (K := ((↑) : Ω → E) ⁻¹' tsupport φ) ?_
      ((isClosed_tsupport _).preimage continuous_subtypeVal)
      fun x hx => image_eq_zero_of_notMem_tsupport hx
    exact Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      φ.hasCompactSupport.isCompact (by simpa using φ.tsupport_subset)

@[simp]
theorem toCompactlySupportedContinuousMap_apply (φ : 𝓓^{n}(Ω, F)) (x : Ω) :
    φ.toCompactlySupportedContinuousMap x = φ x :=
  (rfl)

@[simp]
theorem toCompactlySupportedContinuousMap_zero :
    (0 : 𝓓^{n}(Ω, F)).toCompactlySupportedContinuousMap = 0 :=
  (rfl)

@[simp]
theorem toCompactlySupportedContinuousMap_add (φ ψ : 𝓓^{n}(Ω, F)) :
    (φ + ψ).toCompactlySupportedContinuousMap =
      φ.toCompactlySupportedContinuousMap + ψ.toCompactlySupportedContinuousMap :=
  (rfl)

@[simp]
theorem toCompactlySupportedContinuousMap_neg (φ : 𝓓^{n}(Ω, F)) :
    (-φ).toCompactlySupportedContinuousMap = -φ.toCompactlySupportedContinuousMap :=
  (rfl)

@[simp]
theorem toCompactlySupportedContinuousMap_sub (φ ψ : 𝓓^{n}(Ω, F)) :
    (φ - ψ).toCompactlySupportedContinuousMap =
      φ.toCompactlySupportedContinuousMap - ψ.toCompactlySupportedContinuousMap :=
  (rfl)

@[simp]
theorem toCompactlySupportedContinuousMap_smul {R : Type*} [Semiring R] [Module R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (φ : 𝓓^{n}(Ω, F)) :
    (c • φ).toCompactlySupportedContinuousMap = c • φ.toCompactlySupportedContinuousMap :=
  (rfl)

/-- The topological support of the restriction of a test function to `Ω` is the preimage of its
topological support. -/
@[simp]
theorem tsupport_toCompactlySupportedContinuousMap (φ : 𝓓^{n}(Ω, F)) :
    tsupport φ.toCompactlySupportedContinuousMap = ((↑) : Ω → E) ⁻¹' tsupport φ := by
  have h : ⇑φ.toCompactlySupportedContinuousMap = φ ∘ ((↑) : Ω → E) :=
    funext (toCompactlySupportedContinuousMap_apply φ)
  rw [h, tsupport, tsupport, Function.support_comp_eq_preimage]
  exact (Ω.isOpen.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage
    continuous_subtypeVal _).symm

/-- Extending the restriction of a test function on `Ω` by zero recovers the test function. -/
@[simp]
theorem coe_extendZero_toCompactlySupportedContinuousMap (φ : 𝓓^{n}(Ω, F)) :
    ⇑(φ.toCompactlySupportedContinuousMap.extendZero Ω.isOpenEmbedding') = ⇑φ := by
  ext x
  by_cases h : x ∈ Ω
  · exact CompactlySupportedContinuousMap.extendZero_apply _ _ (⟨x, h⟩ : Ω)
  · rw [CompactlySupportedContinuousMap.extendZero_apply_of_notMem_range _ _ (by simpa using h)]
    exact (φ.zero_on_compl h).symm

/-- Restricting a test function on `Ω` to a compactly supported continuous function on `Ω` is
injective. -/
theorem toCompactlySupportedContinuousMap_injective :
    Function.Injective (toCompactlySupportedContinuousMap : 𝓓^{n}(Ω, F) → C_c(Ω, F)) :=
  fun φ ψ h ↦ DFunLike.coe_injective <| by
    rw [← coe_extendZero_toCompactlySupportedContinuousMap φ,
      ← coe_extendZero_toCompactlySupportedContinuousMap ψ, h]

/-- Two test functions are equal if and only if their restrictions to `Ω` agree. -/
@[simp]
theorem toCompactlySupportedContinuousMap_inj (φ ψ : 𝓓^{n}(Ω, F)) :
    φ.toCompactlySupportedContinuousMap = ψ.toCompactlySupportedContinuousMap ↔ φ = ψ :=
  toCompactlySupportedContinuousMap_injective.eq_iff

/-- The restriction of a test function to `Ω` is zero if and only if the test function is zero. -/
@[simp]
theorem toCompactlySupportedContinuousMap_eq_zero (φ : 𝓓^{n}(Ω, F)) :
    φ.toCompactlySupportedContinuousMap = 0 ↔ φ = 0 := by
  simpa only [toCompactlySupportedContinuousMap_zero] using
    toCompactlySupportedContinuousMap_inj φ 0

end ToCompactlySupported

variable [MeasurableSpace E]

/-- The integral of a test function whose support lies in a set `K` of finite `ν`-measure on `Ω`
is at most the measure of `K` times the sup norm. -/
theorem norm_integral_le_measureReal_mul_norm (φ : 𝓓^{n}(Ω, F)) {K : Set E} {ν : Measure Ω}
    (hK : ν (((↑) : Ω → E) ⁻¹' K) < ⊤) (hφ : Function.support φ ⊆ K) :
    ‖∫ x, φ x ∂ν‖ ≤ ν.real (((↑) : Ω → E) ⁻¹' K) * ‖φ.toBoundedContinuousFunction‖ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((↑) : Ω → E) ⁻¹' K)
    (f := fun x : Ω => φ x) fun x hx => Function.support_subset_iff'.mp hφ x hx,
    mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hK fun x _ =>
    φ.toBoundedContinuousFunction.norm_coe_le_norm x

/-- A test function on `Ω` is integrable against every measure on the subspace `Ω` that is finite
on compact sets. -/
theorem integrable_subtype [OpensMeasurableSpace E] (φ : 𝓓^{n}(Ω, F)) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] : Integrable (fun x : Ω => φ x) ν :=
  φ.toCompactlySupportedContinuousMap.integrable

open scoped ContDiff in
/-- The derivative of a test function applied to a locally integrable vector field is integrable. -/
theorem integrable_fderiv_apply [OpensMeasurableSpace E] {μ : Measure E}
    (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) {w : E → E} (hw : LocallyIntegrableOn w Ω μ) :
    Integrable (fun x ↦ fderiv ℝ (φ : E → F) x (w x)) μ := by
  simpa only [fderivCLM_apply_of_le (𝕜 := ℝ) (k := 0) φ (by simpa using hn),
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply] using
    (fderivCLM ℝ n 0 φ).integrable_bilin (ContinuousLinearMap.apply ℝ F).flip hw

open scoped ContDiff in
/-- Alternating `a ↦ Dφ(a) • g` for a scalar test function `φ` and a field `g` of continuous
alternating forms locally integrable on `Ω` gives an integrable field of alternating forms. This is
the integrand of the weak exterior derivative tested against `φ`. -/
theorem integrable_alternatizeUncurryFin_fderiv_smulRight [OpensMeasurableSpace E]
    {μ : Measure E} (φ : 𝓓^{n}(Ω, ℝ)) (hn : 1 ≤ n) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {m : ℕ} {g : E → E [⋀^Fin m]→L[ℝ] G} (hg : LocallyIntegrableOn g Ω μ) :
    Integrable (fun x ↦ ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (φ : E → ℝ) x).smulRight (g x))) μ := by
  -- Cache the operator-space instances to keep typeclass synthesis shallow.
  let : NormedAddCommGroup (E →L[ℝ] E [⋀^Fin m]→L[ℝ] G) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E [⋀^Fin m]→L[ℝ] G) := inferInstance
  have hA : Integrable (fun x ↦ (fderiv ℝ (φ : E → ℝ) x).smulRight (g x)) μ := by
    simpa [fderivCLM_apply_of_le (𝕜 := ℝ) (k := 0) φ (by simpa using hn)] using
      (fderivCLM ℝ n 0 φ).integrable_bilin (𝕜 := ℝ)
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E [⋀^Fin m]→L[ℝ] G)) hg
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E G).integrable_comp hA

/-- A measure on the subspace `Ω` that is finite on compact sets gives the preimage of `K` at most
the integral of a nonnegative test function that is at least one on `K`. -/
theorem measureReal_le_integral [OpensMeasurableSpace E] {ψ : 𝓓^{n}(Ω, ℝ)} (ν : Measure Ω)
    [IsFiniteMeasureOnCompacts ν] (hψ : ∀ x, 0 ≤ ψ x) {K : Set E} (hK : ∀ x ∈ K, 1 ≤ ψ x) :
    ν.real (((↑) : Ω → E) ⁻¹' K) ≤ ∫ x, ψ x ∂ν := by
  exact ψ.integrable_subtype.measureReal_le_integral (ae_of_all _ fun x ↦ hψ x) fun x hx ↦ hK x hx

/-- A continuous pairing, semilinear in the test function and linear in the locally integrable
factor, is integrable on the subspace `Ω`. This includes both bilinear maps and inner products. -/
theorem integrable_bilin_subtype [OpensMeasurableSpace E] {𝕜 F₂ F₃ : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {σ : 𝕜 →+* 𝕜} (B : F →SL[σ] F₂ →L[𝕜] F₃)
    {ν : Measure Ω} {g : Ω → F₂} (hg : LocallyIntegrable g ν) (φ : 𝓓^{n}(Ω, F)) :
    Integrable (fun x : Ω => B (φ x) (g x)) ν := by
  let f := φ.toCompactlySupportedContinuousMap
  exact (hg.locallyIntegrableOn Set.univ).integrable_clm_apply_of_hasCompactSupport
    (A := B ∘ f) (B.continuous.comp f.continuous).continuousOn
    (f.hasCompactSupport.comp_left (map_zero B)) (Set.subset_univ _)

/-- Testing a Banach-valued function, locally integrable on a set containing the support of the test
function, after subtracting a constant subtracts the constant scaled by the integral of the test
function. -/
theorem integral_smul_sub_const [OpensMeasurableSpace E] [CompleteSpace F] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (ψ : 𝓓^{n}(Ω, ℝ)) {f : E → F} {s : Set E}
    (hf : LocallyIntegrableOn f s μ) (hψ : tsupport ψ ⊆ s) (c : F) :
    ∫ y, ψ y • (f y - c) ∂μ = (∫ y, ψ y • f y ∂μ) - (∫ y, ψ y ∂μ) • c := by
  have hcont := ψ.contDiff.continuous
  have hint : Integrable (fun y ↦ ψ y • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport hcont.continuousOn
      ψ.hasCompactSupport hψ
  simp only [smul_sub]
  rw [integral_sub hint ((hcont.integrable_of_hasCompactSupport ψ.hasCompactSupport).smul_const c),
    integral_smul_const]

/-- Integrating against a test function on `Ω` only sees the integrand on `Ω`: if `g₁ = g₂` on `Ω`,
then `∫ φ • g₁ ∂μ = ∫ φ • g₂ ∂μ`. -/
theorem integral_smul_congr_of_eqOn {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [SMulWithZero R F] (φ : 𝓓^{n}(Ω, R)) {μ : Measure E} {g₁ g₂ : E → F}
    (h : Set.EqOn g₁ g₂ Ω) : ∫ x, (φ : E → R) x • g₁ x ∂μ = ∫ x, (φ : E → R) x • g₂ x ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (Ω : Set E)
  · simp only [h hx]
  · simp [φ.zero_on_compl hx]

section IntegralAgainstBilin

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {F₂ F₃ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [NormedSpace ℝ F₃] [IsScalarTower ℝ 𝕜 F₃]

/-- Integration against a function `g` through a continuous bilinear map `B` only depends on `g`
almost everywhere on `Ω`. This is Mathlib's `Distribution.ofFun_congr_ae` for the general pairing
`TestFunction.integralAgainstBilinCLM`. -/
theorem integralAgainstBilinCLM_congr_ae [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    {μ : Measure E} {g₁ g₂ : E → F₂} (h : g₁ =ᵐ[μ.restrict Ω] g₂) :
    (integralAgainstBilinCLM B μ g₁ : 𝓓^{n}(Ω, F) →L[𝕜] F₃) = integralAgainstBilinCLM B μ g₂ := by
  by_cases hg : LocallyIntegrableOn g₁ Ω μ
  · ext φ
    rw [integralAgainstBilinCLM_eq_integral hg, integralAgainstBilinCLM_eq_integral (hg.congr h)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 h] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [hx hxΩ]
    · simp [φ.zero_on_compl hxΩ]
  · rw [integralAgainstBilinCLM_eq_zero hg,
      integralAgainstBilinCLM_eq_zero fun h' ↦ hg (h'.congr h.symm)]

/-- Integration against the zero function is zero. -/
@[simp]
theorem integralAgainstBilinCLM_zero [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    (μ : Measure E) : (integralAgainstBilinCLM B μ 0 : 𝓓^{n}(Ω, F) →L[𝕜] F₃) = 0 := by
  ext φ
  simp

/-- Integration against a sum of functions locally integrable on `Ω` is the sum of the
functionals. -/
theorem integralAgainstBilinCLM_add [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    {μ : Measure E} {g₁ g₂ : E → F₂} (h₁ : LocallyIntegrableOn g₁ Ω μ)
    (h₂ : LocallyIntegrableOn g₂ Ω μ) :
    (integralAgainstBilinCLM B μ (g₁ + g₂) : 𝓓^{n}(Ω, F) →L[𝕜] F₃) =
      integralAgainstBilinCLM B μ g₁ + integralAgainstBilinCLM B μ g₂ := by
  ext φ
  rw [_root_.add_apply, integralAgainstBilinCLM_eq_integral (h₁.add h₂),
    integralAgainstBilinCLM_eq_integral h₁, integralAgainstBilinCLM_eq_integral h₂,
    ← integral_add (φ.integrable_bilin B h₁) (φ.integrable_bilin B h₂)]
  simp

/-- Integration against a function is homogeneous in the function. This holds for every `g`, since
Mathlib's `TestFunction.integralAgainstBilinCLM` is zero if `g` is not locally integrable. -/
@[simp]
theorem integralAgainstBilinCLM_smul [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    (μ : Measure E) (c : 𝕜) (g : E → F₂) :
    (integralAgainstBilinCLM B μ (c • g) : 𝓓^{n}(Ω, F) →L[𝕜] F₃) =
      c • integralAgainstBilinCLM B μ g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  ext φ
  by_cases hg : LocallyIntegrableOn g Ω μ
  · simp [integralAgainstBilinCLM_eq_integral hg, integralAgainstBilinCLM_eq_integral (hg.smul c),
      integral_smul]
  · simp [hg, hc]

/-- Integration against the negative of a function is the negative of the functional. This holds for
every `g`, since Mathlib's `TestFunction.integralAgainstBilinCLM` is zero if `g` is not locally
integrable. -/
@[simp]
theorem integralAgainstBilinCLM_neg [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    (μ : Measure E) (g : E → F₂) :
    (integralAgainstBilinCLM B μ (-g) : 𝓓^{n}(Ω, F) →L[𝕜] F₃) = -integralAgainstBilinCLM B μ g := by
  rw [← neg_one_smul 𝕜 g, integralAgainstBilinCLM_smul, neg_one_smul]

/-- **Restriction of integration against a function.** For `g` locally integrable on `Ω` and
`Ω' ≤ Ω`, the functional of `g` on `Ω` restricts to that of `g` on `Ω'`. The class of the test
functions may be raised at the same time. -/
theorem integralAgainstBilinCLM_comp_monoCLM [OpensMeasurableSpace E] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    {μ : Measure E} {g : E → F₂} {Ω' : Opens E} {n' : ℕ∞} (hn : n ≤ n') (hΩ : Ω' ≤ Ω)
    (hg : LocallyIntegrableOn g Ω μ) :
    (integralAgainstBilinCLM B μ g : 𝓓^{n}(Ω, F) →L[𝕜] F₃) ∘L
        (monoCLM 𝕜 : 𝓓^{n'}(Ω', F) →L[𝕜] 𝓓^{n}(Ω, F)) =
      integralAgainstBilinCLM B μ g := by
  ext φ
  rw [ContinuousLinearMap.comp_apply, integralAgainstBilinCLM_eq_integral hg,
    integralAgainstBilinCLM_eq_integral (hg.mono_set hΩ), monoCLM_apply, ite_eq_left ⟨hn, hΩ⟩]

end IntegralAgainstBilin

omit [NormedSpace ℝ F] in
/-- A test function times a function continuous on a set containing its support is integrable for a
measure finite on compact sets. -/
theorem integrable_smul_of_continuousOn [OpensMeasurableSpace E] {R : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [SMulWithZero R F] [ContinuousSMul R F]
    (φ : 𝓓^{n}(Ω, R)) {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {f : E → F} {U : Set E}
    (hf : ContinuousOn f U) (hφ : tsupport φ ⊆ U) : Integrable (fun x => φ x • f x) μ :=
  ((φ.continuous.continuousOn.smul (hf.mono hφ)).integrableOn_compact
    φ.hasCompactSupport.isCompact).integrable_of_forall_notMem_eq_zero
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

/-- The pairing of a test function on `Ω` bounded by `C` with a function bounded by `D` on `Ω` is at
most `C * D` times the measure of `Ω`. -/
theorem norm_integral_smul_le_of_norm_le (φ : 𝓓^{n}(Ω, ℝ)) {μ : Measure E} (hΩ : μ Ω ≠ ⊤)
    {f : E → F} {C D : ℝ} (hφ : ∀ x ∈ Ω, ‖φ x‖ ≤ C) (hf : ∀ x ∈ Ω, ‖f x‖ ≤ D) :
    ‖∫ x, φ x • f x ∂μ‖ ≤ C * D * μ.real Ω := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h), zero_smul]]
  refine norm_setIntegral_le_of_norm_le_const hΩ.lt_top fun x hx => ?_
  rw [norm_smul]
  exact mul_le_mul (hφ x hx) (hf x hx) (norm_nonneg _) ((norm_nonneg _).trans (hφ x hx))

section InnerPairing

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedSpace ℝ G]

/-- The pairing of a test vector field with a locally integrable field is integrable. -/
theorem integrable_inner_subtype [OpensMeasurableSpace E] {m : Measure Ω} {v : Ω → G}
    (φ : 𝓓^{n}(Ω, G)) (hv : LocallyIntegrable v m) :
    Integrable (fun x : Ω => ⟪φ x, v x⟫_𝕜) m :=
  φ.integrable_bilin_subtype (innerSL 𝕜) hv

/-- The pairing of a test vector field supported in `U` and bounded by `1` with a field `v` is
bounded by the mass of the measure `|v| m` on `U`. -/
theorem enorm_integral_inner_le_withDensity {U : Set E} {φ : 𝓓^{n}(Ω, G)}
    (hφU : Function.support φ ⊆ U) (hφ : ∀ x, ‖φ x‖ ≤ 1) (m : Measure Ω) (v : Ω → G) :
    ‖∫ x : Ω, ⟪φ x, v x⟫_𝕜 ∂m‖ₑ ≤ m.withDensity (fun x => ‖v x‖ₑ) ((↑) ⁻¹' U) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((↑) : Ω → E) ⁻¹' U)
    (f := fun x : Ω ↦ ⟪φ x, v x⟫_𝕜) fun x hx ↦ by
      rw [Function.support_subset_iff'.mp hφU x hx, inner_zero_left]]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono fun x ↦ ?_).trans (withDensity_apply_le _ _))
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hφ x)))

end InnerPairing

section IntegralOne

open scoped Manifold

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- There is a nonnegative integral-one test supported in any nonempty open subset of the
domain. The measure need not be translation invariant. -/
theorem exists_nonneg_integral_eq_one {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) :
    ∃ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ U ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂μ = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hf, hfc, hf0, hfs, hint⟩ :=
    TauCeti.exists_contMDiff_nonneg_tsupport_subset_integral_eq_one 𝓘(ℝ, E) μ (hU.mem_nhds hx)
  exact ⟨⟨f, hf.contDiff.of_le (by simp), hfc, hfs.trans hUΩ⟩, hfs, hf0, hint⟩

/-- Every vector of a Banach space is the integral of a test function supported in any nonempty
open subset of the domain: a nonnegative test function of integral one times the vector. -/
theorem exists_integral_eq [CompleteSpace F] {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) (a : F) : ∃ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ U ∧ ∫ x, φ x ∂μ = a := by
  obtain ⟨χ, hχU, -, hχ⟩ := exists_nonneg_integral_eq_one (n := n) (μ := μ) hU hne hUΩ
  refine ⟨postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ a) χ, ?_, ?_⟩
  · simpa only [postcompCLM_apply] using (tsupport_comp_subset (map_zero _) χ).trans hχU
  · simp only [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [integral_smul_const, hχ, one_smul]

end IntegralOne

section Positivity

variable [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [μ.IsOpenPosMeasure]

/-- A nonzero test function has positive squared-norm integral over its domain, for a measure
finite on compact sets and positive on nonempty open sets. -/
theorem setIntegral_norm_sq_pos {φ : 𝓓^{n}(Ω, F)} (hφ : φ ≠ 0) :
    0 < ∫ x in Ω, ‖φ x‖ ^ 2 ∂μ := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [φ.zero_on_compl hy]]
  have hcs : HasCompactSupport (fun x => ‖φ x‖ ^ 2) :=
    φ.hasCompactSupport.comp_left (g := fun v : F => ‖v‖ ^ 2) (by simp)
  exact (φ.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hcs (fun y ↦ sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (by simpa using hx)))

end Positivity

section LineDeriv

variable [BorelSpace E] {μ : Measure E} [μ.IsAddLeftInvariant]

/-- The directional derivative of a vector-valued test function of class at least `C¹` has
integral zero against any left-invariant Borel measure. -/
theorem integral_lineDeriv_eq_zero (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w : E) :
    ∫ x, lineDeriv ℝ (φ : E → F) x w ∂μ = 0 := by
  rcases φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous with h | hE
  · simp [h, lineDeriv]
  have hc : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast hn)
  simp_rw [(hc.differentiable one_ne_zero _).lineDeriv_eq_fderiv]
  have hd : Continuous (fun x ↦ fderiv ℝ φ x w) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- A nonzero integral gives a nonempty open superlevel set of finite measure.
  -- Its translates cover every compact set, so the nonzero invariant measure is Haar.
  by_contra h
  have hi := Integrable.of_integral_ne_zero h
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero h
  have hp := half_pos (norm_pos_iff.2 hx)
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ hK ↦ measure_lt_top_of_isCompact_of_isAddLeftInvariant _
      (isOpen_lt continuous_const hd.norm) ⟨x, half_lt_self (norm_pos_iff.2 hx)⟩
      (hi.measure_norm_gt_lt_top hp).ne hK⟩
  have : NeZero μ := ⟨fun hμ ↦ h (by simp [hμ])⟩
  have : μ.IsAddHaarMeasure := {}
  exact h (TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hc φ.hasCompactSupport w)

end LineDeriv

section Determination

open Set
open scoped ContDiff

variable [OpensMeasurableSpace E] [CompleteSpace F] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- **Fundamental lemma of the calculus of variations for continuous functions.** A Banach-valued
function continuous on an open set `U` in a finite-dimensional space is zero there if its integrals
against all smooth functions compactly supported in `U` vanish. The measure is finite on compact
sets and positive on nonempty open sets. -/
theorem _root_.IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {d : E → F} (hd : ContinuousOn d U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x • d x ∂μ = 0) :
    EqOn d 0 U := by
  -- The test integrands are continuous with compact support, so restricting the measure
  -- to the Borel σ-algebra preserves their integrals and lets us use Mathlib's a.e. lemma.
  have hm := OpensMeasurableSpace.borel_le (X := E)
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (μ.trim hm) :=
    ⟨fun K hK ↦ (trim_measurableSet_eq hm hK.measurableSet).trans_lt hK.measure_lt_top⟩
  have : (μ.trim hm).IsOpenPosMeasure :=
    ⟨fun V hV hne ↦ ((hV.measure_pos μ hne).trans_le (le_trim hm)).ne'⟩
  refine (μ.trim hm).eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2
    (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.locallyIntegrableOn hU.measurableSet) ?_))
    hU hd continuousOn_const
  intro g hg hgc hgU
  have hc : Continuous (fun x ↦ g x • d x) := by
    refine continuous_of_tsupport fun x hx ↦ hg.continuous.continuousAt.smul ?_
    exact hd.continuousAt (hU.mem_nhds (hgU (tsupport_smul_subset_left g d hx)))
  exact (integral_trim hm (hc.stronglyMeasurable_of_hasCompactSupport hgc.smul_right)).symm.trans
    (h g hg hgc hgU)

/-- A Banach-valued test function on `Ω` is determined by its integrals against smooth functions
compactly supported in `Ω` for a measure finite on compact sets and positive on nonempty open
sets. -/
theorem ext_of_forall_integral_smul_eq {φ ψ : 𝓓^{n}(Ω, F)}
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
      ∫ x, g x • φ x ∂μ = ∫ x, g x • ψ x ∂μ) :
    φ = ψ := by
  rcases (φ.hasCompactSupport.sub ψ.hasCompactSupport).eq_zero_or_finiteDimensional ℝ
    (φ.continuous.sub ψ.continuous) with hzero | hE
  · exact DFunLike.coe_injective (sub_eq_zero.mp hzero)
  have hint (χ : 𝓓^{n}(Ω, F)) {g : E → ℝ} (hg : Continuous g) :
      Integrable (fun x ↦ g x • χ x) μ :=
    (hg.smul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.smul_left
  have hEq := Ω.isOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (d := ⇑φ - ⇑ψ)
    (φ.continuous.sub ψ.continuous).continuousOn fun g hg hgc hgΩ ↦ by
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub (hint φ hg.continuous) (hint ψ hg.continuous), h g hg hgc hgΩ, sub_self]
  apply toCompactlySupportedContinuousMap_injective
  ext x
  simpa [sub_eq_zero] using hEq x.property

end Determination

end TestFunction
