/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Fourier.Haar.Grid.Convergence
import TauCeti.Analysis.Fourier.Haar.Grid.LogarithmicAverage
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.Geometric
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Almost-everywhere Hilbert principal values on UMD spaces

For `1 < p < ∞` and a UMD target, the annular Hilbert integrals of every Bochner
`Lᵖ` input converge almost everywhere and in norm to the same function. The inner radius
tends to zero through positive values and the outer radius tends to infinity independently.
The bound is twice the product of the two one-sided real-sign randomized martingale
bounds, including for the underlying real space of a complex target.

The theorem `tendsto_eLpNorm_ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation`
applies to Petermichl's shift with normalized logarithmic dilation. Restoring the mass
`log 2` gives the `dr/r` average, which equals
`-π/8` times the dyadic annular Hilbert integral up to an error vanishing almost
everywhere. The geometric cutoff criterion then yields convergence
for arbitrary radii. Any limit in measure identifies the principal value, so the
norm limit from `exists_real_hilbertTransform_tendsto_annularIntegralLp` applies
to every representative of the input.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, Theorem 5.1.13.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {f : ℝ → X}
  (hp : 1 < p) (hp_top : p ≠ ∞)
  (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
  (hf : MemLp f p volume)

include hp hp_top hA hB hf

/-- For a UMD-valued `Lᵖ` input with `1 < p < ∞`, the annular Hilbert integrals have
a principal value almost everywhere as the two real cutoffs vary independently. -/
theorem ae_exists_tendsto_integral_hilbertKernel :
    ∀ᵐ x, ∃ y : X, Tendsto (fun u : ℝ × ℝ ↦
      ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2}, (Real.pi * t)⁻¹ • f (x - t))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 y) := by
  -- Normalize the logarithmic measure to apply joint dilation-grid convergence.
  have hi : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 1 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_inv_iff.mpr (by norm_num [uIcc]))
  let μ := (volume.restrict (Ioc (1 : ℝ) 2)).withDensity (fun r ↦ ENNReal.ofReal r⁻¹)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  let ν : FiniteMeasure (Ioi (0 : ℝ)) := ⟨μ.comap Subtype.val, inferInstance⟩
  let ρ := ν.normalize.toMeasure.prod randomDyadicGridLaw
  have hc : ∀ i < 2 ^ 1, |(-1 : ℝ) ^ (i : ℕ)| ≤ 1 := by simp
  obtain ⟨g, -, -, -, hg⟩ :=
    exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration_dilation
      (ρ := ρ) petermichlGenerator_eq_sum hc hA hB hp hp_top hf
  obtain ⟨-, -, -, havg⟩ :=
    tendsto_eLpNorm_ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation
      petermichlGenerator_eq_sum hc hA hB hp hp_top hf hg
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hint := ae_all_iff.2 fun q : ℤ × ℤ ↦
    ae_integrable_sum_randomHaarShiftGeneration_dilation (ρ := ρ)
      petermichlGenerator_eq_sum hc hA hB hp_top hf q.1 q.2
  filter_upwards [havg, hint,
    ae_tendsto_integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
      hp.le hp_top hf, ae_tendsto_integral_hilbertKernel_iff_geometric_cutoffs hp.le hp_top hf]
    with x hx hI herr hgeom
  -- Fubini holds simultaneously for all integer windows. Restore the dilation mass.
  let y := ν.mass • ∫ z, g (z, x) ∂ρ
  have hgrid : Tendsto (fun q : ℤ × ℤ ↦
      ∫ r in (1 : ℝ)..2, r⁻¹ • ∫ ω, ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration petermichlGenerator f r j ω x ∂randomDyadicGridLaw)
      (atBot ×ˢ atTop) (𝓝 y) := by
    refine (hx.const_smul ν.mass).congr fun q ↦ ?_
    have hν : μ.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) = ν.mass • ν.normalize.toMeasure := by
      simpa only [ν, FiniteMeasure.toMeasure_mk, FiniteMeasure.toMeasure_smul,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
        congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
    have hs : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hr ↦ zero_lt_one.trans hr.1
    rw [integral_prod _ (hI q), ← integral_smul_nnreal_measure, ← hν,
      integral_subtype_comap measurableSet_Ioi (fun r ↦ ∫ ω, ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration petermichlGenerator f r j ω x ∂randomDyadicGridLaw)]
    dsimp only [μ]
    rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_right.mpr hs, intervalIntegral.integral_of_le (by norm_num)]
    refine MeasureTheory.integral_withDensity_ofReal measurable_inv.aemeasurable ?_ _
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦
      inv_nonneg.mpr (zero_lt_one.trans hr.1).le
  refine ⟨(Real.pi / 8)⁻¹ • (0 - y), (hgeom 2 (by norm_num) _).2 ?_⟩
  apply ((herr.sub hgrid).const_smul (Real.pi / 8)⁻¹).congr
  intro q
  rw [add_sub_cancel_left, inv_smul_smul₀ (by positivity : Real.pi / 8 ≠ 0)]

/-- On a UMD target any limit in measure of the strict annular integrals is also their
almost-everywhere limit along the full two-cutoff filter. -/
theorem ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure {g : ℝ → X}
    (hg : TendstoInMeasure volume (fun u : ℝ × ℝ ↦ fun x ↦
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
      (𝓝[>] 0 ×ˢ atTop) g) :
    ∀ᵐ x, Tendsto (fun u : ℝ × ℝ ↦
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x)) := by
  obtain ⟨s, hs, hsg⟩ := hg.exists_seq_tendsto_ae'
  filter_upwards [ae_exists_tendsto_integral_hilbertKernel hp hp_top hA hB hf, hsg]
    with x hx hsub
  obtain ⟨y, hy⟩ := hx
  have ht : Tendsto (fun u : ℝ × ℝ ↦
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 y) := by
    refine hy.congr fun u ↦ setIntegral_congr_set ?_
    simpa only [sub_zero, Real.norm_eq_abs] using
      volume.addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt (0 : ℝ) u.1 u.2
  rwa [← tendsto_nhds_unique (ht.comp hs) hsub]

/-- Let `X` be a real UMD Banach space and `1 < p < ∞`. Suppose the strict annular Hilbert
integrals of every `g` in `Lᵖ(ℝ, X)` converge in norm to `H g`. Then for every representative
`f` they converge in norm and almost everywhere to a common limit whose `Lᵖ` norm is at most
`‖H‖` times that of `f`. -/
theorem exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel_of_tendsto_eLpNorm :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∀ H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ),
    (∀ g : Lp X p (volume : Measure ℝ), Tendsto (fun u : ℝ × ℝ ↦ eLpNorm
      ((fun x ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
        (Real.pi * t)⁻¹ • g (x - t)) - (H g : ℝ → X)) p volume)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0)) →
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ ‖H‖ₑ * eLpNorm f p volume ∧
      Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) - g) p volume)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun u : ℝ × ℝ ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  intro H hlim
  have heq (u : ℝ × ℝ) (x : ℝ) :
      (∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • (hf.toLp f) (x - t)) =
      ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf.coeFn_toLp)]
      with t ht
    rw [ht]
  have ht := hlim (hf.toLp f)
  simp_rw [heq] at ht
  refine ⟨_, Lp.memLp (H (hf.toLp f)), ?_, ht,
    ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure hp hp_top hA hB hf
      (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp).ne' ht)⟩
  have hb := H.le_opENorm (hf.toLp f)
  rw [Lp.eNorm_def, Lp.eNorm_toLp] at hb
  exact hb

/-- **Hilbert principal values on UMD spaces.** Every representative of a Bochner `Lᵖ`
input has a common norm and almost-everywhere limit of its strict annular integrals.
Its `Lᵖ` norm is at most `2 A B` times the input norm, where `A` and `B` are lower and
upper real-sign randomized martingale bounds, respectively. -/
theorem exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel :
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ (2 * (A * B) : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) - g) p volume)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x, Tendsto (fun u : ℝ × ℝ ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : Fact (p ≠ ∞) := ⟨hp_top⟩
  obtain ⟨H, hH, -, -, hlim⟩ := exists_real_hilbertTransform_tendsto_annularIntegralLp hp hA hB
  obtain ⟨g, hg, hb, ht⟩ :=
    exists_memLp_tendsto_eLpNorm_ae_tendsto_integral_hilbertKernel_of_tendsto_eLpNorm
      hp hp_top hA hB hf H hlim
  refine ⟨g, hg, hb.trans (mul_le_mul_left ?_ _), ht⟩
  simpa only [ofReal_norm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hH

end TauCeti
