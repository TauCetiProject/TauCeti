/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.CStarAlgebra.ContinuousMap.ZeroAtInfty.Order
public import TauCeti.Analysis.CStarAlgebra.Trace.Gauge
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.ZeroAtInfty
import TauCeti.Analysis.CStarAlgebra.Trace.Density
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

/-!
# The trace on `C₀(X, ℂ)` given by a measure

A measure `μ` on the Borel sets of a topological space `X` defines the map `τ_μ(f) = ∫ f dμ` on
the positive functions of `C₀(X, ℂ)`, with values in `[0, ∞]`. It is a trace on the commutative
C⋆-algebra `C₀(X, ℂ)` (`TauCeti.IsTrace`), in general unbounded, and the first example of a lower
semicontinuous one. This file defines it as `MeasureTheory.Measure.integralTrace` and computes its
domains and regularity properties in terms of `μ`:

* the finite `p`-th moments are given by `L^p`: `τ_μ(|f|^p)^(1/p)` is the `L^p` norm of `f`, so
  `{f : τ_μ(|f|^p) < ∞}` is `C₀(X, ℂ) ∩ L^p(μ)`, the square-integrable ideal `𝔫` is
  `C₀(X, ℂ) ∩ L²(μ)`, and the domain `𝔪` is `C₀(X, ℂ) ∩ L¹(μ)`;
* the linear extension of `τ_μ` to `𝔪` is the integral;
* `τ_μ` is lower semicontinuous, for every measure `μ`, by Fatou's lemma;
* `τ_μ` is densely defined if `μ` is finite on compact sets, and only then if `X` is a locally
  compact regular space (for example, locally compact Hausdorff);
* `τ_μ` is faithful if the support of `μ` is `X`, and only then if `X` is locally compact and
  regular.

As a function on all of `C₀(X, ℂ)`, the trace is defined to be `f ↦ ∫⁻ ‖f‖ dμ`; only its values on
positive functions matter.

The order of `C₀(X, ℂ)` is an arbitrary one that makes it a `StarOrderedRing`; it is automatically
the pointwise order, see `ZeroAtInftyContinuousMap.nonneg_iff`.

## Main definitions

* `MeasureTheory.Measure.integralTrace`: the trace of a measure.

## Main results

* `MeasureTheory.Measure.isTrace_integralTrace`,
  `MeasureTheory.Measure.lowerSemicontinuous_integralTrace`: it is a lower semicontinuous trace.
* `MeasureTheory.Measure.traceGauge_integralTrace`,
  `MeasureTheory.Measure.mem_powIntegrable_integralTrace_iff`,
  `MeasureTheory.Measure.mem_sqIntegrable_integralTrace_iff`,
  `MeasureTheory.Measure.mem_domain_integralTrace_iff`: its gauges and domains.
* `MeasureTheory.Measure.linearMap_integralTrace`: its linear extension is the integral.
* `MeasureTheory.Measure.isDenselyDefined_integralTrace_iff`,
  `MeasureTheory.Measure.isFaithful_integralTrace_iff`: when it is densely defined or faithful.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262.
-/

public section

open MeasureTheory TauCeti ZeroAtInftyContinuousMap
open scoped ComplexStarModule CStarAlgebra ComplexOrder ENNReal NNReal Topology ZeroAtInfty

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The **trace of a measure** `μ` on `C₀(X, ℂ)`: the map `f ↦ ∫ f dμ` on positive functions, with
values in `[0, ∞]`, extended to all functions as `f ↦ ∫⁻ ‖f‖ dμ`. -/
noncomputable def integralTrace (μ : Measure X) (f : C₀(X, ℂ)) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ∂μ

variable (μ : Measure X)

/-- The value of the trace of a measure. -/
theorem integralTrace_apply (f : C₀(X, ℂ)) : μ.integralTrace f = ∫⁻ x, ‖f x‖ₑ ∂μ :=
  (rfl)

variable [OpensMeasurableSpace X]

/-- The trace of a measure is lower semicontinuous on `C₀(X, ℂ)`, by Fatou's lemma. -/
theorem lowerSemicontinuous_integralTrace : LowerSemicontinuous μ.integralTrace := fun f ↦
  lowerSemicontinuousAt_lintegral (fun g ↦ (map_continuous g).eNorm.measurable.aemeasurable) <|
    .of_forall fun x ↦ by
      simpa using (evalCLM ℂ x : C₀(X, ℂ) →L[ℂ] ℂ).continuous.eNorm.lowerSemicontinuous f

variable {μ} {f : C₀(X, ℂ)}

/-- The trace of a measure is finite at `f` iff `f` is integrable. -/
theorem integralTrace_lt_top_iff : μ.integralTrace f < ∞ ↔ Integrable f μ := by
  rw [integralTrace_apply]
  exact ⟨fun h ↦ ⟨(map_continuous f).aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

variable [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)]

variable (μ) in
/-- The trace of a measure is a trace. -/
theorem isTrace_integralTrace : IsTrace μ.integralTrace where
  map_add_of_nonneg f g hf hg := by
    rw [integralTrace_apply, integralTrace_apply, integralTrace_apply,
      ← lintegral_add_left (map_continuous f).eNorm.measurable]
    refine lintegral_congr fun x ↦ ?_
    obtain ⟨a, ha, haf⟩ := RCLike.nonneg_iff_exists_ofReal.1 (nonneg_iff.1 hf x)
    obtain ⟨b, hb, hbg⟩ := RCLike.nonneg_iff_exists_ofReal.1 (nonneg_iff.1 hg x)
    rw [_root_.add_apply, ← haf, ← hbg, ← RCLike.ofReal_add]
    simp only [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg, ha.le, hb.le, add_nonneg,
      ENNReal.ofReal_add]
  map_nnreal_smul_of_nonneg c f _ := by
    rw [integralTrace_apply, integralTrace_apply,
      ← lintegral_const_mul _ (map_continuous f).eNorm.measurable]
    refine lintegral_congr fun x ↦ ?_
    simp [eNorm_eq_nnNorm]
  map_star_mul_self f := by rw [mul_comm]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The powers `|f|^p` in `C₀(X, ℂ)` are computed pointwise. -/
private theorem abs_nnrpow_apply {p : ℝ≥0} (hp : 0 < p) (f : C₀(X, ℂ)) (x : X) :
    (CFC.abs f ^ p) x = ((‖f x‖ ^ (p : ℝ) : ℝ) : ℂ) := by
  let φ := evalNonUnitalStarAlgHom ℂ ℂ x
  have h : φ (CFC.abs f ^ p) = φ (CFC.abs f) ^ p := by
    rw [CFC.nnrpow_def, CFC.nnrpow_def]
    exact φ.map_cfcₙ _ _ (hf₀ := by simp [hp.ne']) (hφ := map_continuous _)
      (ha := CFC.abs_nonneg f) (hφa := map_nonneg φ (CFC.abs_nonneg f))
  have habs : CFC.abs (f x) = algebraMap ℝ≥0 ℂ ‖f x‖₊ := by
    simpa [IsScalarTower.algebraMap_apply ℝ≥0 ℝ ℂ] using CFC.abs_algebraMap (A := ℂ) (f x)
  rw [evalNonUnitalStarAlgHom_apply, evalNonUnitalStarAlgHom_apply, abs_apply, habs,
    CFC.nnrpow_eq_rpow hp, CFC.rpow_algebraMap] at h
  simpa [IsScalarTower.algebraMap_apply ℝ≥0 ℝ ℂ] using h

/-- The gauge `τ_μ(|f|^p)^(1/p)` of the trace of a measure is the `L^p` norm. -/
theorem traceGauge_integralTrace {p : ℝ≥0} (hp : 0 < p) (f : C₀(X, ℂ)) :
    traceGauge μ.integralTrace p f = eLpNorm f p μ := by
  rw [traceGauge_def, integralTrace_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by simpa using hp.ne') ENNReal.coe_ne_top (map_continuous f).aestronglyMeasurable]
  simp only [abs_nnrpow_apply hp, ENNReal.coe_toReal, one_div]
  congr 2 with x
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.coe_nonneg]

/-- `τ_μ(|f|^p)` is finite iff `f ∈ L^p(μ)`. -/
theorem mem_powIntegrable_integralTrace_iff {p : ℝ≥0} (hp : 0 < p) :
    f ∈ powIntegrable μ.integralTrace p ↔ MemLp f p μ := by
  rw [← traceGauge_lt_top_iff hp, traceGauge_integralTrace hp,
    memLp_iff_eLpNorm_of_ne_zero (by simpa using hp.ne')]

/-- The square-integrable elements of the trace of a measure are the functions in `L²(μ)`. -/
theorem mem_sqIntegrable_integralTrace_iff :
    f ∈ sqIntegrable μ.integralTrace ↔ MemLp f 2 μ := by
  rw [← powIntegrable_two, mem_powIntegrable_integralTrace_iff two_pos, ENNReal.coe_ofNat]

/-- A self-adjoint integrable function lies in the domain of the trace of the measure. -/
private theorem mem_domain_of_isSelfAdjoint (hf : IsSelfAdjoint f) (hi : Integrable f μ) :
    f ∈ domain μ.integralTrace := by
  rw [← CFC.posPart_sub_negPart f]
  refine Submodule.sub_mem _ (finitePart_subset_domain <| mem_finitePart.2
    ⟨CFC.posPart_nonneg f, integralTrace_lt_top_iff.2 ?_⟩) (finitePart_subset_domain <|
      mem_finitePart.2 ⟨CFC.negPart_nonneg f, integralTrace_lt_top_iff.2 ?_⟩)
  · refine hi.mono (map_continuous _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [posPart_apply hf]
    exact CStarAlgebra.norm_posPart_le _
  · refine hi.mono (map_continuous _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [negPart_apply hf]
    exact CStarAlgebra.norm_negPart_le _

/-- The domain of the trace of a measure consists of the integrable functions. -/
theorem mem_domain_integralTrace_iff :
    f ∈ domain μ.integralTrace ↔ Integrable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [domain_def] at h
    induction h using Submodule.span_induction with
    | mem g hg => exact integralTrace_lt_top_iff.1 (mem_finitePart.1 hg).2
    | zero => simp
    | add g k _ _ hg hk => simpa using hg.add hk
    | smul c g _ hg => simpa using hg.smul c
  · have hs : Integrable (star f : C₀(X, ℂ)) μ :=
      h.congr' (map_continuous _).aestronglyMeasurable (.of_forall fun x ↦ by simp)
    rw [← realPart_add_I_smul_imaginaryPart f]
    refine Submodule.add_mem _ (mem_domain_of_isSelfAdjoint (ℜ f).property ?_)
      (Submodule.smul_mem _ _ (mem_domain_of_isSelfAdjoint (ℑ f).property ?_))
    · rw [realPart_apply_coe]
      exact (h.add hs).smul (2⁻¹ : ℝ)
    · rw [imaginaryPart_apply_coe]
      exact ((h.sub hs).smul (2⁻¹ : ℝ)).smul (-Complex.I)

/-- The integral as a linear functional on the domain of the trace of `μ`. -/
private noncomputable def integralLinearMap (μ : Measure X) : domain μ.integralTrace →ₗ[ℂ] ℂ where
  toFun f := ∫ x, (f : C₀(X, ℂ)) x ∂μ
  map_add' f g := integral_add (mem_domain_integralTrace_iff.1 f.property)
    (mem_domain_integralTrace_iff.1 g.property)
  map_smul' c _ := integral_smul c _

/-- The linear extension of the trace of a measure to its domain is the integral. -/
theorem linearMap_integralTrace (f : domain μ.integralTrace) :
    μ.isTrace_integralTrace.linearMap f = ∫ x, (f : C₀(X, ℂ)) x ∂μ := by
  rw [← μ.isTrace_integralTrace.eq_linearMap (f := integralLinearMap μ) fun g hg ↦ ?_]
  · -- `integralLinearMap μ` is the integral by definition.
    rfl
  rw [mem_finitePart] at hg
  have h (x : X) : g x = (‖g x‖ : ℝ) := (RCLike.norm_of_nonneg' (nonneg_iff.1 hg.1 x)).symm
  calc ∫ x, g x ∂μ = ∫ x, ((‖g x‖ : ℝ) : ℂ) ∂μ := integral_congr_ae (.of_forall h)
    _ = ((∫ x, ‖g x‖ ∂μ : ℝ) : ℂ) := integral_ofReal
    _ = ((μ.integralTrace g).toReal : ℂ) := by
      rw [integral_norm_eq_lintegral_eNorm (map_continuous g).aestronglyMeasurable,
        integralTrace_apply]

/-- The trace of a measure that is finite on compact sets is densely defined. -/
theorem isDenselyDefined_integralTrace [IsFiniteMeasureOnCompacts μ] :
    IsDenselyDefined μ.integralTrace :=
  μ.isTrace_integralTrace.isDenselyDefined_iff_dense_domain.2 <|
    dense_compactlySupportedIdeal.mono fun f hf ↦ mem_domain_integralTrace_iff.2 <|
      (map_continuous f).integrable_of_hasCompactSupport (mem_compactlySupportedIdeal.1 hf)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Urysohn functions with compact support, as positive elements of `C₀(X, ℂ)`. -/
private theorem exists_nonneg_eqOn [LocallyCompactSpace X] [RegularSpace X] {K t : Set X}
    (hK : IsCompact K) (ht : IsClosed t) (hd : Disjoint K t) :
    ∃ u : C₀(X, ℂ), 0 ≤ u ∧ HasCompactSupport u ∧ Set.EqOn u 1 K ∧ Set.EqOn u 0 t := by
  obtain ⟨φ, hφK, hφt, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK ht hd
  let ψ : C₀(X, ℝ) := ⟨⟨φ, φ.continuous⟩, hφc.is_zero_at_infty⟩
  refine ⟨ψ.smulConst 1, nonneg_iff.2 fun x ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [ψ] using (hφ01 x).1
  · exact hφc.mono fun x hx ↦ by simpa [ψ] using hx
  · simp [ψ, hφK hx]
  · simp [ψ, hφt hx]

/-- On a locally compact regular space, the trace of a measure is densely defined iff the measure is
finite on compact sets. -/
theorem isDenselyDefined_integralTrace_iff [LocallyCompactSpace X] [RegularSpace X] :
    IsDenselyDefined μ.integralTrace ↔ IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun h ↦ ⟨fun K hK ↦ ?_⟩, fun _ ↦ isDenselyDefined_integralTrace⟩
  obtain ⟨u, -, huc, huK, -⟩ := exists_nonneg_eqOn hK isClosed_empty (Set.disjoint_empty K)
  have hle := pedersenIdeal_le_of_dense (I := μ.isTrace_integralTrace.domainIdeal) <| by
    simpa using h.dense_domain
  have hu := mem_domain_integralTrace_iff.1 <|
    μ.isTrace_integralTrace.mem_domainIdeal.1 (hle (mem_pedersenIdeal_zeroAtInfty_iff.2 huc))
  calc μ K = ∫⁻ _ in K, 1 ∂μ := by simp
    _ ≤ ∫⁻ x in K, ‖u x‖ₑ ∂μ :=
      setLIntegral_mono (map_continuous u).eNorm.measurable fun _ hx ↦ by simp [huK hx]
    _ ≤ ∫⁻ x, ‖u x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    _ < ∞ := hu.2

omit [StarOrderedRing C₀(X, ℂ)] in
/-- The trace of a measure that is positive on nonempty open sets is faithful. -/
theorem isFaithful_integralTrace [IsOpenPosMeasure μ] : IsFaithful μ.integralTrace := by
  refine isFaithful_iff.2 fun f _ h ↦ ?_
  rw [integralTrace_apply, lintegral_eq_zero_iff (map_continuous f).eNorm.measurable] at h
  have := ((map_continuous f).ae_eq_iff_eq μ continuous_const).1
    (h.mono fun _ hx ↦ by simpa using hx)
  exact DFunLike.coe_injective this

/-- On a locally compact regular space `X`, the trace of a measure is faithful iff the support of
the measure is `X`. -/
theorem isFaithful_integralTrace_iff [LocallyCompactSpace X] [RegularSpace X] :
    IsFaithful μ.integralTrace ↔ μ.support = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    obtain ⟨U, hUx, hU⟩ : ∃ U ∈ 𝓝 x, μ U = 0 := by
      simpa [mem_support_iff_forall] using hx
    -- A positive function supported in `U` with value `1` at `x` has trace zero.
    obtain ⟨u, hu₀, -, hu₁, hu⟩ := exists_nonneg_eqOn isCompact_singleton
      isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 <|
        Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hUx))
    have hz : u = 0 := h.eq_zero hu₀ <| by
      rw [integralTrace_apply, lintegral_eq_zero_iff (map_continuous u).eNorm.measurable]
      refine measure_mono_null (fun y hy ↦ ?_) hU
      by_contra hyU
      exact hy (by simp [hu fun h ↦ hyU (interior_subset h)])
    simpa [hz] using hu₁ (Set.mem_singleton x)
  · have := support_eq_univ_iff.1 h
    exact isFaithful_integralTrace

end MeasureTheory.Measure
