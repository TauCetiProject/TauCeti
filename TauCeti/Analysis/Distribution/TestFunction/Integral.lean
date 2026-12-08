/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integrals of test functions against measures

Let `Ω` be an open set of a real normed space `E`. A test function `φ ∈ 𝓓^{n}(Ω, F)` restricts to
a compactly supported continuous function on the subspace `Ω`, with exact support
`((↑) : Ω → E) ⁻¹' tsupport φ`. For a test function `φ ∈ 𝓓^{n}(Ω, F)` supported in a set `K` of
finite `ν`-measure on `Ω`, its integral is bounded by the sup norm:
`‖∫ φ dν‖ ≤ ν(K) ‖φ‖_∞`.

This is the estimate showing that integration against a measure finite on compact sets is a
distribution of order zero. Through a continuous `𝕜`-bilinear map, a test function also pairs
integrably with every function that is locally integrable for a measure on `Ω`.

Every nonempty open subset of the domain contains a nonnegative integral-one test, for any
measure finite on compact sets and positive on nonempty open sets. The construction normalizes
Mathlib's `exists_contDiff_tsupport_subset` by its positive integral. These tests recover the
coefficient of a constant distribution, including on arbitrarily small overlap neighborhoods. For
such a measure, every nonzero test function has positive squared-norm integral over `Ω`.

Against any left-invariant measure on `E` with measurable singletons, the directional derivative of
a `C^n` test function (`1 ≤ n`) has integral zero, by Riemann-sum dominated convergence.

On a finite-dimensional space, against a measure finite on compact sets and positive on nonempty
open sets, a function continuous on an open set is determined there by its integrals against smooth
compactly supported functions. In particular a test function on any normed space is determined by
these integrals.

## Main definitions

* `TestFunction.toCompactlySupportedContinuousMap`: the restriction of a test function on `Ω` to a
  compactly supported continuous function on the subspace `Ω`.

## Main results

* `TestFunction.tsupport_toCompactlySupportedContinuousMap`: the topological support of this
  restriction is `((↑) : Ω → E) ⁻¹' tsupport φ`.
* `TestFunction.coe_extendZero_toCompactlySupportedContinuousMap`: extending this restriction by
  zero (`CompactlySupportedContinuousMap.extendZero`) recovers the test function.
* `TestFunction.norm_integral_le_measureReal_mul_norm`: `‖∫ φ dν‖ ≤ ν(K) ‖φ‖_∞` for a test
  function `φ` whose support lies in a set `K` of finite `ν`-measure on `Ω`.
* `TestFunction.integrable_subtype`: a test function on `Ω` is integrable against every measure
  on `Ω` that is finite on compact sets.
* `TestFunction.integrable_bilin_subtype`: `x ↦ B (φ x) (g x)` is integrable for `g` locally
  integrable for a measure on `Ω` and a continuous `𝕜`-bilinear map `B`.
* `TestFunction.integral_smul_congr_of_eqOn`: `∫ φ • g₁ ∂μ = ∫ φ • g₂ ∂μ` whenever `g₁ = g₂` on `Ω`.
* `TestFunction.integralAgainstBilinCLM_congr_ae`: Mathlib's pairing
  `TestFunction.integralAgainstBilinCLM B μ g` only depends on `g` almost everywhere on `Ω`.
* `TestFunction.integrable_smul_of_continuousOn`: `x ↦ φ x • f x` is integrable for `f` continuous
  on a set containing the support of `φ`.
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
  `1 ≤ n` and any left-invariant measure `μ`.
* `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero`: a function continuous on an open set `U`
  whose integrals against smooth functions compactly supported in `U` vanish is zero on `U`.
* `TestFunction.ext_of_forall_integral_smul_eq`: a test function is determined by its integrals
  against smooth compactly supported functions.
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

/-- The restriction of a test function to `Ω` is zero if and only if the test function is zero. -/
@[simp]
theorem toCompactlySupportedContinuousMap_eq_zero (φ : 𝓓^{n}(Ω, F)) :
    φ.toCompactlySupportedContinuousMap = 0 ↔ φ = 0 := by
  simpa only [toCompactlySupportedContinuousMap_zero] using
    (toCompactlySupportedContinuousMap_injective (Ω := Ω) (F := F) (n := n)).eq_iff (b := 0)

end ToCompactlySupported

variable [MeasurableSpace E]

/-- The integral of a test function whose support lies in a set `K` of finite `ν`-measure on `Ω`
is at most the measure of `K` times the sup norm. -/
theorem norm_integral_le_measureReal_mul_norm (φ : 𝓓^{n}(Ω, F)) {K : Set E} {ν : Measure Ω}
    (hK : ν (((↑) : Ω → E) ⁻¹' K) < ⊤) (hφ : Function.support φ ⊆ K) :
    ‖∫ x, φ x ∂ν‖ ≤ ν.real (((↑) : Ω → E) ⁻¹' K) * ‖φ.toBoundedContinuousFunction‖ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((↑) : Ω → E) ⁻¹' K)
    (f := fun x : Ω => φ x) fun x hx => Function.notMem_support.1 fun h => hx (hφ h),
    mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hK fun x _ => by
    simpa [TestFunction.coe_toBoundedContinuousFunction] using
      φ.toBoundedContinuousFunction.norm_coe_le_norm x

/-- A test function on `Ω` is integrable against every measure on the subspace `Ω` that is finite
on compact sets. -/
theorem integrable_subtype [OpensMeasurableSpace E] (φ : 𝓓^{n}(Ω, F)) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] : Integrable (fun x : Ω => φ x) ν :=
  φ.toCompactlySupportedContinuousMap.integrable

/-- A test function on `Ω` pairs integrably, through a continuous `𝕜`-bilinear map `B`, with every
function `g` that is locally integrable for a measure on the subspace `Ω`. -/
theorem integrable_bilin_subtype [OpensMeasurableSpace E] {𝕜 F₂ F₃ : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] (B : F →L[𝕜] F₂ →L[𝕜] F₃)
    {ν : Measure Ω} {g : Ω → F₂} (hg : LocallyIntegrable g ν) (φ : 𝓓^{n}(Ω, F)) :
    Integrable (fun x : Ω => B (φ x) (g x)) ν := by
  set f := φ.toCompactlySupportedContinuousMap
  have hf : (f : Ω → F) = fun x : Ω => φ x := funext (toCompactlySupportedContinuousMap_apply φ)
  have hon : IntegrableOn (fun x => B (f x) (g x)) (tsupport f) ν := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact B.memLp_of_bilin 1 (f.continuous.memLp_top_of_hasCompactSupport f.hasCompactSupport _)
      (memLp_one_iff_integrable.2 (hg.integrableOn_isCompact f.hasCompactSupport))
  rw [hf] at hon
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hon
  exact subset_tsupport _ fun hφx => hx (by simp [(congrFun hf x).symm.trans hφx])

/-- Integrating against a test function on `Ω` only sees the integrand on `Ω`: if `g₁ = g₂` on `Ω`,
then `∫ φ • g₁ ∂μ = ∫ φ • g₂ ∂μ`. -/
theorem integral_smul_congr_of_eqOn {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [SMulWithZero R F] (φ : 𝓓^{n}(Ω, R)) {μ : Measure E} {g₁ g₂ : E → F}
    (h : Set.EqOn g₁ g₂ Ω) : ∫ x, (φ : E → R) x • g₁ x ∂μ = ∫ x, (φ : E → R) x • g₂ x ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (Ω : Set E)
  · simp only [h hx]
  · simp [φ.zero_on_compl hx]

section CongrAE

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

end CongrAE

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

section InnerPairing

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedSpace ℝ G]

/-- The pairing of a test vector field with a locally integrable field is integrable. -/
theorem integrable_inner_subtype [OpensMeasurableSpace E] {m : Measure Ω} {v : Ω → G}
    (φ : 𝓓^{n}(Ω, G)) (hv : LocallyIntegrable v m) :
    Integrable (fun x : Ω => ⟪φ x, v x⟫_𝕜) m := by
  set f := φ.toCompactlySupportedContinuousMap
  have hfm : AEStronglyMeasurable (fun x : Ω => φ x) (m.restrict (tsupport f)) :=
    (f.continuous.stronglyMeasurable_of_hasCompactSupport f.hasCompactSupport).aestronglyMeasurable
  have hbound : IntegrableOn (fun x : Ω => ‖φ.toBoundedContinuousFunction‖ * ‖v x‖)
      (tsupport f) m :=
    (hv.integrableOn_isCompact f.hasCompactSupport).norm.const_mul _
  have hon : IntegrableOn (fun x : Ω => ⟪φ x, v x⟫_𝕜) (tsupport f) m :=
    hbound.mono' (continuous_inner.comp_aestronglyMeasurable
      (hfm.prodMk (hv.integrableOn_isCompact f.hasCompactSupport).aestronglyMeasurable))
      (ae_of_all _ fun x => (norm_inner_le_norm (φ x) (v x)).trans <|
        mul_le_mul_of_nonneg_right (by
          simpa [TestFunction.coe_toBoundedContinuousFunction] using
            φ.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _))
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hon
  exact subset_tsupport _ fun hφx => hx (by
    rw [toCompactlySupportedContinuousMap_apply] at hφx
    simp [hφx])

/-- The pairing of a test vector field supported in `U` and bounded by `1` with a field `v` is
bounded by the mass of the measure `|v| m` on `U`. -/
theorem enorm_integral_inner_le_withDensity {U : Set E} {φ : 𝓓^{n}(Ω, G)}
    (hφU : Function.support φ ⊆ U) (hφ : ∀ x, ‖φ x‖ ≤ 1) (m : Measure Ω) (v : Ω → G) :
    ‖∫ x : Ω, ⟪φ x, v x⟫_𝕜 ∂m‖ₑ ≤ m.withDensity (fun x => ‖v x‖ₑ) ((↑) ⁻¹' U) := by
  rw [measure_eq_iInf]
  refine le_iInf₂ fun t ht => le_iInf fun htm => ?_
  rw [withDensity_apply _ htm, ← lintegral_indicator htm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  by_cases hx : x ∈ t
  · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hφ x)))
  · have hzero : φ x = 0 := Function.notMem_support.1 fun hx' => hx (ht (hφU hx'))
    simp [hx, hzero]

end InnerPairing

section IntegralOne

open Set
open scoped Topology

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- There is a nonnegative integral-one test supported in any nonempty open subset of the
domain. The measure need not be translation invariant. -/
theorem exists_nonneg_integral_eq_one {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) :
    ∃ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ U ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂μ = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hfs, hfc, hfd, hf01, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := n) (hU.mem_nhds hx)
  have hfi : Integrable f μ := hfd.continuous.integrable_of_hasCompactSupport hfc
  have hf0 : ∀ y, 0 ≤ f y := fun y ↦ (hf01 (mem_range_self y)).1
  have hpos : 0 < ∫ y, f y ∂μ :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := x) hfd.continuous hfi hf0
      (by rw [hfx]; exact one_ne_zero)
  let φ : 𝓓^{n}(Ω, ℝ) := ⟨f, hfd, hfc, hfs.trans hUΩ⟩
  refine ⟨(∫ y, f y ∂μ)⁻¹ • φ, ?_, ?_, ?_⟩
  · simpa only [FunLike.coe_smul, Pi.smul_def, φ, coe_mk] using
      (tsupport_smul_subset_right (fun _ : E ↦ (∫ y, f y ∂μ)⁻¹) f).trans hfs
  · exact fun y ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hf0 y)
  · simp only [_root_.smul_apply, smul_eq_mul, φ, coe_mk, integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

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

omit [NormedSpace ℝ E] in
/-- Under a left-invariant measure with measurable singletons, every left translation is almost
everywhere measurable. -/
private lemma aemeasurable_add_left_of_addLeftInvariant [MeasurableSingletonClass E]
    {μ : Measure E} [μ.IsAddLeftInvariant] (a : E) :
    AEMeasurable (a + ·) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact aemeasurable_zero_measure
  by_contra hna
  have hdirac : μ = Measure.dirac Classical.ofNonempty :=
    (Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) a).symm.trans
      (Measure.map_of_not_aemeasurable_of_ne_zero hna hμ)
  exact hna (hdirac ▸ aemeasurable_dirac)

omit [NormedSpace ℝ E] in
/-- Under a left-invariant measure `μ`, if left translation by `a` is a.e. measurable, then
translating a null-measurable set preserves null-measurability and measure. -/
private lemma nullMeasurableSet_preimage_add_left_and_measure {μ : Measure E}
    [μ.IsAddLeftInvariant] {a : E} (ha : AEMeasurable (a + ·) μ) {s : Set E}
    (hs : NullMeasurableSet s μ) :
    NullMeasurableSet ((a + ·) ⁻¹' s) μ ∧ μ ((a + ·) ⁻¹' s) = μ s := by
  obtain ⟨t₁, ht₁s, ht₁m, hμ₁⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨t₂, hst₂, ht₂m, hμ₂⟩ := hs.exists_measurable_superset_ae_eq
  have hdiff : μ ((a + ·) ⁻¹' (t₂ \ t₁)) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable ha (ht₂m.diff ht₁m),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
    exact (ae_eq_set.1 (hμ₁.trans hμ₂.symm)).2
  have hae : (a + ·) ⁻¹' s =ᵐ[μ] (a + ·) ⁻¹' t₁ :=
    ae_eq_set.2 ⟨measure_mono_null (fun x hx => show a + x ∈ t₂ \ t₁ from ⟨hst₂ hx.1, hx.2⟩) hdiff,
      measure_mono_null (fun _ hx => (hx.2 (ht₁s hx.1)).elim) measure_empty⟩
  refine ⟨(ha.nullMeasurableSet_preimage ht₁m).congr hae.symm, ?_⟩
  rw [measure_congr hae, ← Measure.map_apply_of_aemeasurable ha ht₁m,
    Measure.IsAddLeftInvariant.map_add_left_eq_self, measure_congr hμ₁]

omit [MeasurableSpace E] in
/-- On an interval `[a, b]`, if `t ↦ ∂_w φ(x + t w)` stays within `C` of its value at `a`, then
the linear approximation `(b - a) • ∂_w φ(x + a w)` approximates `φ(x + b w) - φ(x + a w)` within
`C * (b - a)`. -/
private lemma norm_smul_lineDeriv_sub_increment_le (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w x : E)
    {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ t ∈ Set.Icc a b,
      ‖lineDeriv ℝ (φ : E → F) (x + a • w) w - lineDeriv ℝ (φ : E → F) (x + t • w) w‖ ≤ C) :
    ‖(b - a) • lineDeriv ℝ (φ : E → F) (x + a • w) w - (φ (x + b • w) - φ (x + a • w))‖ ≤
      C * (b - a) := by
  have hd : Differentiable ℝ (φ : E → F) :=
    φ.contDiff.differentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  let g : E → F := fun y ↦ lineDeriv ℝ (φ : E → F) y w
  let ψ : ℝ → F := fun t => t • g (x + a • w) - φ (x + t • w)
  have hψd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt ψ (g (x + a • w) - g (x + t • w)) (Set.Icc a b) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => s • g (x + a • w)) (g (x + a • w)) t := by
      simpa using (hasDerivAt_id t).smul_const (g (x + a • w))
    have hγ : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h2 : HasDerivAt (fun s : ℝ => φ (x + s • w)) (g (x + t • w)) t := by
      have hcomp := (hd (x + t • w)).hasFDerivAt.comp_hasDerivAt t hγ
      rwa [← (hd (x + t • w)).lineDeriv_eq_fderiv] at hcomp
    exact (h1.sub h2).hasDerivWithinAt
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hψd hC
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hψeq : ψ b - ψ a = (b - a) • g (x + a • w) - (φ (x + b • w) - φ (x + a • w)) := by
    simp only [ψ, sub_smul]; abel
  rw [hψeq, Real.norm_of_nonneg (sub_nonneg.2 hab)] at hmvt
  exact hmvt

omit [MeasurableSpace E] in
/-- Left Riemann sums of the directional derivative `t ↦ ∂_w φ(x + t w)` on `[0, 1]` converge to
the increment `φ(x + w) - φ(x)`. -/
private lemma tendsto_riemannSum_lineDeriv (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w x : E) :
    Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        lineDeriv ℝ (φ : E → F) (x + ((k : ℝ) / (N + 1 : ℕ)) • w) w)
      Filter.atTop (nhds (φ (x + w) - φ x)) := by
  set g : E → F := fun y ↦ lineDeriv ℝ (φ : E → F) y w
  have hφ' : ⇑(lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)) = g :=
    funext fun _ ↦ lineDerivCLM_apply_of_le (by simpa using hn)
  have huc : UniformContinuousOn (fun t : ℝ => g (x + t • w)) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((hφ' ▸ (lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).continuous).comp (by fun_prop)).continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨N₀, fun N hN => ?_⟩
  set m : ℕ := N + 1; set h : ℝ := (m : ℝ)⁻¹
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.succ_pos N)
  have hhpos : 0 < h := inv_pos.2 hmpos
  have hhδ : h < δ := by
    rw [inv_lt_comm₀ hmpos hδ]
    exact hN₀.trans_le (by exact_mod_cast hN.trans (Nat.le_succ N))
  have htele : φ (x + w) - φ x = ∑ k ∈ Finset.range m,
      (φ (x + (((k + 1 : ℕ) : ℝ) * h) • w) - φ (x + ((k : ℝ) * h) • w)) := by
    simpa [h, mul_inv_cancel₀ hmpos.ne'] using
      (Finset.sum_range_sub (fun k : ℕ => φ (x + ((k : ℝ) * h) • w)) m).symm
  have hterm : ∀ k ∈ Finset.range m,
      ‖h • g (x + ((k : ℝ) * h) • w) -
          (φ (x + (((k + 1 : ℕ) : ℝ) * h) • w) - φ (x + ((k : ℝ) * h) • w))‖ ≤
        ε / 2 * h := fun k hk => by
    set a : ℝ := (k : ℝ) * h; set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hab : b - a = h := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
    have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun t ht =>
      ⟨le_trans (mul_nonneg (Nat.cast_nonneg k) hhpos.le) ht.1, ht.2.trans <| by
        rw [show (1 : ℝ) = (m : ℝ) * h by simp [h]]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.1 hk) hhpos.le⟩
    simpa only [hab] using norm_smul_lineDeriv_sub_increment_le φ hn w x (a := a) (b := b)
      (by linarith) fun t ht => by
        have hdt : dist a t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.1)]; linarith [ht.2]
        exact (dist_eq_norm (g (x + a • w)) (g (x + t • w)) ▸
          hδ_bound a (hsub ⟨le_rfl, by linarith⟩) t (hsub ht) hdt).le
  rw [dist_eq_norm, htele, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp_rw [div_eq_mul_inv]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hcard : ∑ _k ∈ Finset.range m, (ε / 2 * h) = ε / 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]; field_simp
  linarith

omit [MeasurableSpace E] in
/-- Pointwise bound on a left Riemann sum of `∂_w φ` on `[0, 1]` by the indicator of any set `T`
covering `tsupport φ - [0, 1] • w`. -/
private lemma norm_riemannSum_lineDeriv_le (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w : E) {T : Set E}
    (hT : (fun p : E × ℝ => p.1 - p.2 • w) '' (tsupport φ ×ˢ Set.Icc 0 1) ⊆ T) (N : ℕ) (x : E) :
    ‖((N + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        lineDeriv ℝ (φ : E → F) (x + ((k : ℝ) / (N + 1 : ℕ)) • w) w‖ ≤
      T.indicator (fun _ =>
        ‖(lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).toBoundedContinuousFunction‖) x := by
  set g : E → F := fun y ↦ lineDeriv ℝ (φ : E → F) y w
  set Mg := ‖(lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).toBoundedContinuousFunction‖
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hgle (y : E) : ‖g y‖ ≤ Mg := by
      simpa [hn, g, TestFunction.coe_toBoundedContinuousFunction] using
        (lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).toBoundedContinuousFunction.norm_coe_le_norm y
    have hle : ‖∑ k ∈ Finset.range (N + 1), g (x + ((k : ℝ) / (N + 1 : ℕ)) • w)‖ ≤
        (N + 1 : ℕ) * Mg := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun k _ => hgle _).trans (by simp)
    calc ((N + 1 : ℕ) : ℝ)⁻¹ * _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ((N + 1 : ℕ) * Mg) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Mg := by field_simp
  · have htsupp_g : tsupport g ⊆ tsupport φ := by
      have hfd : g = fun y => fderiv ℝ (φ : E → F) y w := funext fun y =>
        (φ.contDiff.differentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
          y).lineDeriv_eq_fderiv
      rw [hfd]
      exact (tsupport_comp_subset (g := fun L : E →L[ℝ] F => L w) (by simp)
        (fderiv ℝ (φ : E → F))).trans (tsupport_fderiv_subset ℝ)
    have hzero : ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        g (x + ((k : ℝ) / (N + 1 : ℕ)) • w) = 0 :=
      smul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun k hk => by
        set t : ℝ := (k : ℝ) / (N + 1 : ℕ)
        have htI : t ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one
          (Nat.cast_pos.2 (Nat.succ_pos N))).2 (by exact_mod_cast (Finset.mem_range.1 hk).le)⟩
        exact image_eq_zero_of_notMem_tsupport fun hmem =>
          hx (hT ⟨(x + t • w, t), ⟨htsupp_g hmem, htI⟩, by simp⟩)))
    rw [hzero, norm_zero, Set.indicator_of_notMem hx]

/-- For a left-invariant measure `μ` with measurable singletons, if `g = ∂_w φ` is `μ`-integrable
and every compact set is covered by a finite-measure measurable set, then
`∫ (φ(x + w) - φ(x)) dμ = ∫ ∂_w φ dμ`. -/
private lemma integral_translate_sub_eq_integral_lineDeriv [MeasurableSingletonClass E]
    {μ : Measure E} [μ.IsAddLeftInvariant] (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w : E)
    (hgint : Integrable (fun x ↦ lineDeriv ℝ (φ : E → F) x w) μ)
    (hcover : ∀ {K : Set E}, IsCompact K → ∃ T : Set E, K ⊆ T ∧ MeasurableSet T ∧ μ T < ⊤) :
    ∫ x, (φ (x + w) - φ x) ∂μ = ∫ x, lineDeriv ℝ (φ : E → F) x w ∂μ := by
  set g : E → F := fun x ↦ lineDeriv ℝ (φ : E → F) x w
  have htrans (a : E) : Integrable (fun x => g (x + a)) μ ∧ ∫ x, g (x + a) ∂μ = ∫ x, g x ∂μ := by
    have ha := aemeasurable_add_left_of_addLeftInvariant (μ := μ) a
    have hmap := Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) a
    have hi := (integrable_map_measure (g := g) (hmap.symm ▸ hgint.aestronglyMeasurable) ha).1
      (hmap.symm ▸ hgint)
    have heq := (integral_map ha (hmap.symm ▸ hgint.aestronglyMeasurable)).symm.trans (by rw [hmap])
    simpa [add_comm] using ⟨hi, heq⟩
  let S : ℕ → E → F := fun N x => ((N + 1 : ℕ) : ℝ)⁻¹ •
    ∑ k ∈ Finset.range (N + 1), g (x + ((k : ℝ) / (N + 1 : ℕ)) • w)
  have hK : IsCompact ((fun p : E × ℝ => p.1 - p.2 • w) '' (tsupport φ ×ˢ Set.Icc 0 1)) :=
    (φ.hasCompactSupport.isCompact.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨T, hT, hTm, hTfin⟩ := hcover hK
  have hS_eq (N : ℕ) : ∫ x, S N x ∂μ = ∫ x, g x ∂μ := by
    simp only [S, integral_smul, integral_finsetSum _ fun _ _ => (htrans _).1, (htrans _).2,
      Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)), one_smul]
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence
      (T.indicator (fun _ => ‖(lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).toBoundedContinuousFunction‖))
      (fun N => ((integrable_finsetSum _ fun _ _ => (htrans _).1).smul _).aestronglyMeasurable)
      ((integrableOn_const hTfin.ne).integrable_indicator hTm)
      (fun N => ae_of_all _ fun x => norm_riemannSum_lineDeriv_le φ hn w hT N x)
      (ae_of_all _ fun x => tendsto_riemannSum_lineDeriv φ hn w x))
    (tendsto_const_nhds.congr fun N => (hS_eq N).symm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Under a left-invariant measure, if a continuous function `g` is integrable and nonzero at `x₀`,
then every compact set is contained in a measurable set of finite measure. -/
private lemma exists_measurable_superset_lt_top_of_continuous_integrable {μ : Measure E}
    [μ.IsAddLeftInvariant] {g : E → F} (hgc : Continuous g) (hgint : Integrable g μ) {x₀ : E}
    (hx₀ : g x₀ ≠ 0) {K : Set E} (hK : IsCompact K) :
    ∃ T : Set E, K ⊆ T ∧ MeasurableSet T ∧ μ T < ⊤ := by
  by_cases ha : ∀ a : E, AEMeasurable (a + ·) μ; swap
  · push Not at ha
    obtain ⟨a, hna⟩ := ha
    have hμ0 : μ ≠ 0 := fun h0 => hna (h0 ▸ aemeasurable_zero_measure)
    have hdirac : μ = Measure.dirac Classical.ofNonempty :=
      (Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) a).symm.trans
        (Measure.map_of_not_aemeasurable_of_ne_zero hna hμ0)
    exact ⟨Set.univ, Set.subset_univ _, MeasurableSet.univ, by simp [hdirac]⟩
  let U : Set E := {x | ‖g x₀‖ / 2 < ‖g x‖}
  have hUo : IsOpen U := isOpen_lt continuous_const hgc.norm
  have hx₀U : x₀ ∈ U := half_lt_self (norm_pos_iff.2 hx₀)
  have hUm : NullMeasurableSet U μ :=
    hgint.aestronglyMeasurable.norm.aemeasurable.nullMeasurableSet_preimage isOpen_Ioi.measurableSet
  have hμU_lt : μ U < ⊤ := lt_top_iff_ne_top.2 fun htop => hgint.2.ne <| top_unique <| by
    have hle : ENNReal.ofReal (‖g x₀‖ / 2) * μ U ≤ ∫⁻ x, ‖g x‖ₑ ∂μ :=
      (setLIntegral_const _ _).symm.le.trans <| (lintegral_mono_ae <|
        (ae_restrict_mem₀ hUm).mono fun x hx => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.le).trans
        (setLIntegral_le_lintegral U _)
    simpa [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos (norm_pos_iff.2 hx₀))).ne']
      using hle
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => (x₀ - y + ·) ⁻¹' U) fun y _ =>
    (hUo.preimage (continuous_const_add _)).mem_nhds (by simpa using hx₀U)
  have hBm : NullMeasurableSet (⋃ y ∈ t, (x₀ - y + ·) ⁻¹' U) μ :=
    NullMeasurableSet.biUnion t.countable_toSet fun y _ =>
      (nullMeasurableSet_preimage_add_left_and_measure (ha (x₀ - y)) hUm).1
  have hBfin : μ (⋃ y ∈ t, (x₀ - y + ·) ⁻¹' U) < ⊤ :=
    (measure_biUnion_finset_le t _).trans_lt <| ENNReal.sum_lt_top.2 fun y _ => by
      rw [(nullMeasurableSet_preimage_add_left_and_measure (ha (x₀ - y)) hUm).2]; exact hμU_lt
  obtain ⟨T, hBT, hTm, hTae⟩ := hBm.exists_measurable_superset_ae_eq
  exact ⟨T, ht.trans hBT, hTm, by rwa [measure_congr hTae]⟩

/-- Uniform `eNorm` bound on `∫ (φ(x + a) - φ(x)) dμ` independent of the translation `a`, given a
finite-measure measurable set `T₀` containing `tsupport φ`. -/
private lemma enorm_integral_translate_sub_le [MeasurableSingletonClass E] {μ : Measure E}
    [μ.IsAddLeftInvariant] (φ : 𝓓^{n}(Ω, F)) {T₀ : Set E}
    (hT₀ : tsupport φ ⊆ T₀) (hT₀m : MeasurableSet T₀) (hT₀fin : μ T₀ < ⊤) (a : E) :
    ‖∫ x, (φ (x + a) - φ x) ∂μ‖ₑ ≤
      ENNReal.ofReal (4 * ‖φ.toBoundedContinuousFunction‖ * μ.real T₀) := by
  have hT₁ := nullMeasurableSet_preimage_add_left_and_measure
    (aemeasurable_add_left_of_addLeftInvariant (μ := μ) a) hT₀m.nullMeasurableSet
  have hle : ‖∫ x, (φ (x + a) - φ x) ∂μ‖ₑ ≤
      ENNReal.ofReal (2 * ‖φ.toBoundedContinuousFunction‖) * (μ T₀ + μ ((a + ·) ⁻¹' T₀)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans <|
      (lintegral_mono (g := (T₀ ∪ ((a + ·) ⁻¹' T₀)).indicator
        (fun _ => ENNReal.ofReal (2 * ‖φ.toBoundedContinuousFunction‖))) fun x => ?_).trans ?_
    · by_cases hx : x ∈ T₀ ∪ ((a + ·) ⁻¹' T₀)
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        have hb (y : E) : ‖φ y‖ ≤ ‖φ.toBoundedContinuousFunction‖ := by
          simpa [TestFunction.coe_toBoundedContinuousFunction] using
            φ.toBoundedContinuousFunction.norm_coe_le_norm y
        exact ENNReal.ofReal_le_ofReal
          ((norm_sub_le _ _).trans (by linarith [hb (x + a), hb x]))
      · rw [Set.indicator_of_notMem hx]
        have h1 : x ∉ tsupport φ := fun h => hx (Or.inl (hT₀ h))
        have h2 : x + a ∉ tsupport φ := fun h => hx (Or.inr (by simpa [add_comm] using hT₀ h))
        simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
    · rw [lintegral_indicator_const₀ (hT₀m.nullMeasurableSet.union hT₁.1)]
      gcongr
      exact measure_union_le _ _
  rw [hT₁.2, ← two_mul] at hle
  refine hle.trans_eq ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hT₀fin.ne, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; simp only [Measure.real]; ring

/-- The directional derivative of a `C^n` test function, `1 ≤ n`, has integral zero against any
left-invariant measure with measurable singletons: `∫ ∂_w φ dμ = 0`. -/
theorem integral_lineDeriv_eq_zero [MeasurableSingletonClass E] {μ : Measure E}
    [μ.IsAddLeftInvariant] (φ : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) (w : E) :
    ∫ x, lineDeriv ℝ (φ : E → F) x w ∂μ = 0 := by
  set g : E → F := fun x ↦ lineDeriv ℝ (φ : E → F) x w
  by_cases hgint : Integrable g μ; swap
  · exact integral_undef hgint
  by_cases hg0 : ∀ x, g x = 0
  · simp [g, hg0]
  push Not at hg0
  obtain ⟨x₀, hx₀⟩ := hg0
  have hφ' : ⇑(lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)) = g :=
    funext fun _ ↦ lineDerivCLM_apply_of_le (by simpa using hn)
  have hcover {K : Set E} (hK : IsCompact K) :=
    exists_measurable_superset_lt_top_of_continuous_integrable
      (hφ' ▸ (lineDerivCLM ℝ w φ : 𝓓^{0}(Ω, F)).continuous) hgint hx₀ hK
  obtain ⟨T₀, hT₀, hT₀m, hT₀fin⟩ := hcover φ.hasCompactSupport.isCompact
  by_contra hne
  have hpos : 0 < ‖∫ x, g x ∂μ‖ := norm_pos_iff.2 hne
  set R : ℝ := (4 * ‖φ.toBoundedContinuousFunction‖ * μ.real T₀ + 1) / ‖∫ x, g x ∂μ‖
  have hR : 0 < R := by positivity
  have hd : Differentiable ℝ (φ : E → F) :=
    φ.contDiff.differentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  have hscale : (fun x ↦ lineDeriv ℝ (φ : E → F) x (R • w)) = fun x ↦ R • g x := funext fun x ↦ by
    simp only [g, (hd x).lineDeriv_eq_fderiv, map_smul]
  have hint_eq := integral_translate_sub_eq_integral_lineDeriv φ hn (R • w)
    (hscale ▸ hgint.smul R) hcover
  rw [hscale, integral_smul] at hint_eq
  have hle := enorm_integral_translate_sub_le φ hT₀ hT₀m hT₀fin (R • w)
  rw [hint_eq, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hR.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  rw [show R * ‖∫ x, g x ∂μ‖ = 4 * ‖φ.toBoundedContinuousFunction‖ * μ.real T₀ + 1 from
    div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

end LineDeriv

section Determination

open Set
open scoped ContDiff Topology

variable [OpensMeasurableSpace E] [CompleteSpace F] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- **Fundamental lemma of the calculus of variations for continuous functions.** A function
continuous on an open set `U` whose integrals against all smooth functions compactly supported in
`U` vanish is zero on `U`. -/
theorem _root_.IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {d : E → F} (hd : ContinuousOn d U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x • d x ∂μ = 0) :
    EqOn d 0 U := by
  intro x hx
  by_contra hdx
  have hpos : 0 < ‖d x‖ / 2 := half_pos (norm_pos_iff.2 hdx)
  have hcont : ContinuousAt d x := hd.continuousAt (hU.mem_nhds hx)
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.1
    (Filter.inter_mem (hU.mem_nhds hx) (hcont.eventually (Metric.ball_mem_nhds (d x) hpos)))
  obtain ⟨φ, hφV, hφ0, hφint⟩ := exists_nonneg_integral_eq_one (Ω := ⟨U, hU⟩) (n := ⊤) (μ := μ)
    hVo ⟨x, hxV⟩ (hVsub.trans inter_subset_left)
  have hφd : Integrable (fun y ↦ φ y • d y) μ :=
    φ.integrable_smul_of_continuousOn hd (hφV.trans (hVsub.trans inter_subset_left))
  have hφdx : Integrable (fun y ↦ φ y • d x) μ :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).smul_const (d x)
  have hsub : ∫ y, φ y • (d y - d x) ∂μ = -d x := by
    simp_rw [smul_sub]
    rw [integral_sub hφd hφdx, h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset,
      integral_smul_const, hφint, one_smul, zero_sub]
  have hbound : ‖∫ y, φ y • (d y - d x) ∂μ‖ ≤ ‖d x‖ / 2 := by
    calc ‖∫ y, φ y • (d y - d x) ∂μ‖
        ≤ ∫ y, ‖φ y • (d y - d x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, φ y * (‖d x‖ / 2) ∂μ := by
          refine integral_mono (hφd.sub hφdx |>.congr (ae_of_all _ fun y => (smul_sub _ _ _).symm)
            |>.norm) ((φ.continuous.integrable_of_hasCompactSupport
              φ.hasCompactSupport).mul_const _) fun y => ?_
          rw [norm_smul, Real.norm_of_nonneg (hφ0 y)]
          by_cases hy : y ∈ V
          · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_of_lt (hVsub hy).2)
              (hφ0 y)
          · simp [image_eq_zero_of_notMem_tsupport fun hy' => hy (hφV hy')]
      _ = ‖d x‖ / 2 := by rw [integral_mul_const, hφint, one_mul]
  rw [hsub, norm_neg] at hbound
  linarith

/-- A test function on `Ω` is determined by its integrals against smooth functions compactly
supported in `Ω`. -/
theorem ext_of_forall_integral_smul_eq {φ ψ : 𝓓^{n}(Ω, F)}
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
      ∫ x, g x • φ x ∂μ = ∫ x, g x • ψ x ∂μ) :
    φ = ψ := by
  by_cases hE : FiniteDimensional ℝ E; swap
  · exact DFunLike.coe_injective <|
      ((φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE).trans
        ((ψ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ ψ.continuous).resolve_right hE).symm
  have hint (χ : 𝓓^{n}(Ω, F)) {g : E → ℝ} (hg : Continuous g) :
      Integrable (fun x ↦ g x • χ x) μ :=
    (hg.smul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.smul_left
  have hEq := Ω.isOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (d := ⇑φ - ⇑ψ)
    (φ.continuous.sub ψ.continuous).continuousOn fun g hg hgc hgΩ ↦ by
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub (hint φ hg.continuous) (hint ψ hg.continuous), h g hg hgc hgΩ, sub_self]
  ext x
  by_cases hx : x ∈ (Ω : Set E)
  · simpa [sub_eq_zero] using hEq hx
  · rw [φ.zero_on_compl hx, ψ.zero_on_compl hx]

end Determination

end TestFunction
