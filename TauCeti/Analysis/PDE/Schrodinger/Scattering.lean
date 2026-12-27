/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.DualForcing
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative

/-!
# Scattering for the forced Schrödinger equation

Write `S(t) = exp(itΔ)`. For a forcing `Φ` in the dual of a Strichartz space on a measurable
time set `I`, the profile integral `∫_I S(-s) Φ(s) ds` makes sense in `L²` even when `Φ` has
no integrable `L²`-valued representative. The bounded linear map
`TauCeti.schrodingerProfileIntegralL` gives this interpretation. Its value on the forcing
cut off at time `t` is the profile of the retarded integral at `t`. These profiles converge
strongly to the full integral as `t → ∞`.

The uniform bound comes from `TauCeti.schrodingerRetardedL` and unitarity. We pass from
Bochner integrals to the whole dual space by
`ContinuousLinearMap.exists_tendsto_apply_of_dense`, using the density of
`MeasureTheory.Lp.integrableRepSubmodule` as in the construction of the retarded integral.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, AMS, 2003, §7.1.
* T. Tao, *Nonlinear Dispersive Equations*, AMS, 2006, §3.6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module Filter
open scoped ENNReal Topology FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Profile

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The distance to a free orbit is exactly the distance from the profile to the
initial state of that orbit. -/
theorem norm_schrodingerPropagator_neg_sub (t : ℝ) (g f : Lp F 2 (volume : Measure E)) :
    ‖schrodingerPropagator F (-t) g - f‖ = ‖g - schrodingerPropagator F t f‖ := by
  rw [← norm_phasePropagator_apply laplacianSymbol t (schrodingerPropagator F (-t) g - f),
    map_sub, schrodingerPropagator_def, phasePropagator_apply_phasePropagator_neg_apply]

/-- Scattering in `L²` to a state `f` is equivalent to approaching the free orbit of `f`.
The filter can in particular be `atTop` or `atBot`. -/
theorem tendsto_schrodingerPropagator_neg_iff_tendsto_sub
    {l : Filter ℝ} {u : ℝ → Lp F 2 (volume : Measure E)} {f : Lp F 2 (volume : Measure E)} :
    Tendsto (fun t ↦ schrodingerPropagator F (-t) (u t)) l (𝓝 f) ↔
      Tendsto (fun t ↦ u t - schrodingerPropagator F t f) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_schrodingerPropagator_neg_sub]

/-- Fourier characterization of `L²` scattering. The phase multiplying `𝓕 (u t)` here
is `exp(4π²it‖ξ‖²)` in the Fourier convention with kernel `exp(-2πi⟪x,ξ⟫)`. -/
theorem tendsto_schrodingerPropagator_neg_iff_tendsto_lintegral
    {l : Filter ℝ} {u : ℝ → Lp F 2 (volume : Measure E)} {f : Lp F 2 (volume : Measure E)} :
    Tendsto (fun t ↦ schrodingerPropagator F (-t) (u t)) l (𝓝 f) ↔
      Tendsto (fun t ↦ ∫⁻ ξ, ‖phaseSymbol laplacianSymbol (-t) ξ • 𝓕 (u t) ξ -
        𝓕 f ξ‖ₑ ^ 2) l (𝓝 0) := by
  have heq (t : ℝ) : (∫⁻ ξ, ‖phaseSymbol laplacianSymbol (-t) ξ • 𝓕 (u t) ξ -
      𝓕 f ξ‖ₑ ^ 2) = ‖schrodingerPropagator F (-t) (u t) - f‖ₑ ^ 2 := by
    rw [← Lp.eLpNorm_fourier_eq, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
      FourierTransform.fourier_sub]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 (schrodingerPropagator F (-t) (u t))) (𝓕 f),
      coeFn_fourier_phasePropagator laplacianSymbol (-t) (u t)] with ξ hsub hphase
    rw [hsub, Pi.sub_apply, schrodingerPropagator_def, hphase]
  simp_rw [heq]
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  constructor
  · intro h
    simpa only [zero_pow two_ne_zero] using ENNReal.Tendsto.pow (n := 2) h
  · intro h
    simpa only [Function.comp_def, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero,
      ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2⁻¹)] using
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0).comp h

end Profile

variable {p q r' r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r')] [p.HolderConjugate q]
  [r'.HolderConjugate r] {I : Set ℝ}

local notation "Forcing" => Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)

variable (hE : 0 < finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < finrank ℝ E)
  (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2)
  (hI : MeasurableSet I)

include hE hq hn hqr hI in
private theorem profile_retarded_eq_setIntegral {Φ : Forcing}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : IntegrableOn G I)
    (hΦ : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] G s) (t : ℝ) :
    schrodingerPropagator ℂ (-t) (schrodingerRetardedL p r' I Φ t) =
      ∫ s in Iio t, schrodingerPropagator ℂ (-s) (G s) ∂volume.restrict I := by
  rw [schrodingerRetardedL_apply_of_ae_eq hE hq hn hqr hI hG hΦ]
  have heq (s : ℝ) : schrodingerPropagator ℂ (t - s) (I.indicator G s) =
      schrodingerPropagator ℂ t (I.indicator (fun a ↦ schrodingerPropagator ℂ (-a) (G a)) s) := by
    by_cases hs : s ∈ I <;>
      simp [hs, schrodingerPropagator_def, sub_eq_add_neg, phasePropagator_add_apply]
  have hint : Integrable (I.indicator (fun s ↦ schrodingerPropagator ℂ (-s) (G s))) :=
    (integrable_indicator_iff hI).2 (integrable_phasePropagator_apply laplacianSymbol
      continuous_neg.aestronglyMeasurable hG)
  simp_rw [heq]
  rw [ContinuousLinearMap.integral_comp_comm _ hint.integrableOn, schrodingerPropagator_def,
    schrodingerPropagator_def, phasePropagator_neg_apply_phasePropagator_apply,
    setIntegral_indicator hI, Measure.restrict_restrict measurableSet_Iio]

include hE hq hn hqr hI in
private theorem tendsto_profile_retarded_of_ae_eq {Φ : Forcing}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : IntegrableOn G I)
    (hΦ : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] G s) :
    Tendsto (fun t ↦ schrodingerPropagator ℂ (-t) (schrodingerRetardedL p r' I Φ t))
      atTop (𝓝 (∫ s in I, schrodingerPropagator ℂ (-s) (G s))) := by
  simp_rw [profile_retarded_eq_setIntegral hE hq hn hqr hI hG hΦ]
  have hK := integrable_phasePropagator_apply laplacianSymbol
    continuous_neg.aestronglyMeasurable hG
  simpa only [iUnion_Iio, setIntegral_univ] using
    tendsto_setIntegral_of_monotone (s := Iio) (fun _ ↦ measurableSet_Iio)
      (fun _ _ h ↦ Iio_subset_Iio h) hK.integrableOn

include hE hq hn hqr hI in
private theorem exists_tendsto_profile_retarded :
    ∃ A : Forcing →L[ℂ] Lp ℂ 2 (volume : Measure E), ∀ Φ,
      Tendsto (fun t ↦ schrodingerPropagator ℂ (-t) (schrodingerRetardedL p r' I Φ t))
        atTop (𝓝 (A Φ)) := by
  let W := schrodingerRetardedL (E := E) p r' I
  let B (t : ℝ) := (schrodingerPropagator ℂ (-t)).comp
    ((BoundedContinuousFunction.evalCLM ℂ t).comp W)
  have hB (t : ℝ) : ‖B t‖ ≤ ‖W‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Φ ↦ ?_
    simp only [B, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
      schrodingerPropagator_def, norm_phasePropagator_apply]
    exact ((W Φ).norm_coe_le_norm t).trans (W.le_opNorm Φ)
  have hp : p ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2
    (ne_of_gt ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hq))
  refine ContinuousLinearMap.exists_tendsto_apply_of_dense
    (Lp.dense_integrableRepSubmodule (𝕜 := ℂ) (s := 2) hp
      (ne_top_of_admissible_of_finrank_pos hE hqr)) (f := B) (.of_forall hB) ?_
  intro Φ hΦ
  obtain ⟨G, hG, hΦG⟩ := Lp.mem_integrableRepSubmodule_iff.1 hΦ
  exact ⟨_, tendsto_profile_retarded_of_ae_eq hE hq hn hqr hI hG hΦG⟩

variable (p r') in
/-- The profile integral `∫_I S(-s) Φ(s) ds` as a bounded operator on the dual Strichartz
space `L^p(I; L^{r'})` of the admissible pair `(q, r)`. -/
def schrodingerProfileIntegralL : Forcing →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (exists_tendsto_profile_retarded (p := p) (r' := r') hE hq hn hqr hI).choose

include hE hq hn hqr hI in
/-- The profiles of the retarded integral converge in `L²` to the full profile integral. -/
theorem tendsto_schrodingerPropagator_neg_schrodingerRetardedL (Φ : Forcing) :
    Tendsto (fun t ↦ schrodingerPropagator ℂ (-t) (schrodingerRetardedL p r' I Φ t))
      atTop (𝓝 (schrodingerProfileIntegralL p r' hE hq hn hqr hI Φ)) :=
  (exists_tendsto_profile_retarded hE hq hn hqr hI).choose_spec Φ

include hE hq hn hqr hI in
/-- On forcings with an integrable `L²` representative, the profile integral agrees with
the Bochner integral. -/
theorem schrodingerProfileIntegralL_apply_of_ae_eq {Φ : Forcing}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : IntegrableOn G I)
    (hΦ : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] G s) :
    schrodingerProfileIntegralL p r' hE hq hn hqr hI Φ =
      ∫ s in I, schrodingerPropagator ℂ (-s) (G s) :=
  tendsto_nhds_unique (tendsto_schrodingerPropagator_neg_schrodingerRetardedL hE hq hn hqr hI Φ)
    (tendsto_profile_retarded_of_ae_eq hE hq hn hqr hI hG hΦ)

include hE hq hn hqr hI in
/-- The profile of the retarded integral at time `t` is the integral of the forcing
pulled back by the free group over the part of `I` before `t`. -/
theorem schrodingerPropagator_neg_schrodingerRetardedL (Φ : Forcing) (t : ℝ) :
    schrodingerPropagator ℂ (-t) (schrodingerRetardedL p r' I Φ t) =
      schrodingerProfileIntegralL p r' hE hq hn hqr hI
        (Lp.indicatorMultiplication ℂ p (measurableSet_Iio (a := t)) Φ) := by
  have hp : p ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2
    (ne_of_gt ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hq))
  have hd := Lp.dense_integrableRepSubmodule (𝕜 := ℂ) (F := ℂ) (μ := (volume : Measure E))
    (ρ := volume.restrict I) (s := 2) hp (ne_top_of_admissible_of_finrank_pos (r' := r') hE hqr)
  refine hd.denseRange_subtypeVal.induction_on Φ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨Ψ, hΨ⟩
  dsimp only
  obtain ⟨G, hG, hΨG⟩ := Lp.mem_integrableRepSubmodule_iff.1 hΨ
  have hcut : ∀ᵐ s ∂volume.restrict I,
      (Lp.indicatorMultiplication ℂ p (measurableSet_Iio (a := t)) Ψ s : E → ℂ) =ᵐ[volume]
        ((Iio t).indicator G s : Lp ℂ 2 (volume : Measure E)) := by
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℂ) (measurableSet_Iio (a := t)) Ψ,
      hΨG] with s hs hsG
    rw [hs]
    by_cases hst : s ∈ Iio t
    · simpa only [indicator_of_mem hst] using hsG
    · simp only [indicator_of_notMem hst]
      exact (Lp.coeFn_zero ℂ r' volume).trans (Lp.coeFn_zero ℂ 2 volume).symm
  rw [profile_retarded_eq_setIntegral hE hq hn hqr hI hG hΨG,
    schrodingerProfileIntegralL_apply_of_ae_eq hE hq hn hqr hI
      (hG.indicator measurableSet_Iio) hcut, ← integral_indicator measurableSet_Iio]
  exact integral_congr_ae (.of_forall fun s ↦ by
    by_cases hs : s ∈ Iio t <;> simp [hs])

include hE hq hn hqr hI in
/-- The same uniform energy estimate that bounds the retarded integral bounds the full
profile integral. -/
theorem norm_schrodingerProfileIntegralL_le (Φ : Forcing) :
    ‖schrodingerProfileIntegralL p r' hE hq hn hqr hI Φ‖ ≤ ‖schrodingerRetardedL p r' I Φ‖ := by
  refine le_of_tendsto
    (tendsto_schrodingerPropagator_neg_schrodingerRetardedL hE hq hn hqr hI Φ).norm
    (.of_forall fun t ↦ ?_)
  rw [schrodingerPropagator_def, norm_phasePropagator_apply]
  exact (schrodingerRetardedL p r' I Φ).norm_coe_le_norm t

end TauCeti
