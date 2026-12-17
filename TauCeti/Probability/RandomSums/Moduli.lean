/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.Distributions.Polar
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Comparison by the moduli of symmetric coefficients

Independent symmetric scalar coefficients can be replaced by independent Haar units, at the
cost of weighting the vectors by their mean moduli for a lower bound, or by almost sure upper
bounds for an upper bound. The comparisons hold for every `1 ≤ p ≤ ∞`, over both the real and
complex fields. In the real case the Haar units are fair signs, and the target may also be a
complex space regarded as real.

The polar factorization keeps the full modulus vector independent of the Haar units.
Averaging the moduli gives the lower estimate; conditioning on them gives the upper estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 10–12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 ι Ω E : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure (Metric.sphere (0 : 𝕜) 1)} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Coordinatewise domination of coefficient moduli decreases the norm of a finite Haar-unit
sum, for every `1 ≤ p ≤ ∞`. This includes zero weights and empty families. -/
theorem eLpNorm_sum_unitSphere_smul_mono (x : ι → E) {c d : ι → 𝕜}
    (hcd : ∀ i, ‖c i‖ ≤ ‖d i‖) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦ ∑ i, (z i : 𝕜) • c i • x i) p
      (Measure.pi fun _ : ι ↦ ν) ≤
    eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦ ∑ i, (z i : 𝕜) • d i • x i) p
      (Measure.pi fun _ : ι ↦ ν) := by
  classical
  let P := Measure.pi fun _ : ι ↦ ν
  let f (i : ι) (z : ι → Metric.sphere (0 : 𝕜) 1) := (z i : 𝕜) • d i • x i
  have hf (i : ι) : MemLp (f i) p P := by
    apply MemLp.of_bound (by fun_prop) ‖d i • x i‖
    exact .of_forall fun z ↦ by
      simp only [f, norm_smul, mem_sphere_zero_iff_norm.mp (z i).property, one_mul]
      exact le_rfl
  have hrot (u : ι → 𝕜) (hu : ∀ i, ‖u i‖ = 1) :
      eLpNorm (∑ i, u i • f i) p P = eLpNorm (∑ i, f i) p P := by
    let v (i : ι) : Metric.sphere (0 : 𝕜) 1 :=
      ⟨u i, mem_sphere_zero_iff_norm.mpr (hu i)⟩
    simpa only [Function.comp_def, Finset.sum_fn, Pi.smul_apply, f,
      Metric.unitSphere.coe_mul, mul_smul] using
      eLpNorm_comp_measurePreserving
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).aestronglyMeasurable)
        (measurePreserving_pi (fun _ : ι ↦ ν) (fun _ : ι ↦ ν)
          (fun i ↦ measurePreserving_mul_left ν (v i))) (p := p)
  have hratio (i : ι) : ‖c i / d i‖ ≤ 1 := by
    by_cases hd : d i = 0
    · simp [hd]
    · rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hd)).2 (hcd i)
  have hid : (∑ i, (c i / d i) • f i) =
      (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦ ∑ i, (z i : 𝕜) • c i • x i) := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, f]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hd : d i = 0
    · have hc : c i = 0 := norm_le_zero_iff.mp (by simpa [hd] using hcd i)
      simp [hd, hc]
    · simp only [smul_smul]
      congr 1
      field_simp
  simpa only [hid, Finset.sum_fn, f, ENNReal.coe_one, one_mul] using
    eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp (fun i _ ↦ hf i)
      (fun u hu ↦ (hrot u hu).le) (t := 1) (fun i _ ↦ hratio i)

/-- Almost sure coordinatewise bounds on independent symmetric scalar coefficients bound
all moments of their vector sum by the corresponding weighted Haar-unit sum. No moment
assumption is needed; the result includes the essential supremum. -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_unitSphere
    {μ : Measure Ω} {a : ι → Ω → 𝕜} (hind : iIndepFun a μ)
    (ha : ∀ i, AEMeasurable (a i) μ)
    (hs : ∀ i (u : Metric.sphere (0 : 𝕜) 1),
      μ.map (fun ω ↦ (u : 𝕜) * a i ω) = μ.map (a i))
    (x : ι → E) {M : ι → ℝ} (hM : ∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ M i)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ ≤
      eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
        ∑ i, (z i : 𝕜) • (M i : 𝕜) • x i) p (Measure.pi fun _ : ι ↦ ν) := by
  have := hind.isProbabilityMeasure
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hS : Continuous (fun v : ι → 𝕜 ↦ ∑ i, v i • x i) := by fun_prop
  have hlaw := ((hind.polar_law ha ν hs).comp hS.measurable).eLpNorm_eq p
  simp only [Function.comp_def, mul_smul] at hlaw
  rw [hlaw]
  have hF : AEStronglyMeasurable
      (fun q : Ω × (ι → Metric.sphere (0 : 𝕜) 1) ↦
        ∑ i, (‖a i q.1‖ : 𝕜) • (q.2 i : 𝕜) • x i)
      (μ.prod (Measure.pi fun _ : ι ↦ ν)) := by
    exact aestronglyMeasurable_sum_smul_prod (fun i ω ↦ (‖a i ω‖ : 𝕜))
      (fun i (z : ι → Metric.sphere (0 : 𝕜) 1) ↦ (z i : 𝕜) • x i)
      (fun i ↦ (RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable
        (ha i).aestronglyMeasurable.norm)
      (fun i ↦ ((continuous_subtypeVal.comp (continuous_apply i)).smul
        continuous_const).aestronglyMeasurable)
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hF]
  suffices h : ∀ᵐ ω ∂μ,
      eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
        ∑ i, (‖a i ω‖ : 𝕜) • (z i : 𝕜) • x i) p (Measure.pi fun _ : ι ↦ ν) ≤
      eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
        ∑ i, (z i : 𝕜) • (M i : 𝕜) • x i) p (Measure.pi fun _ : ι ↦ ν) by
    simpa only [eNorm_eq_self, measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
      eLpNorm_le_of_ae_eNorm_bound (p := p) (hF.eLpNorm_prod_right (p := p)) h
  filter_upwards [ae_all_iff.2 hM] with ω hω
  simpa only [eNorm_eq_self, smul_comm (‖a _ _‖ : 𝕜)] using
    eLpNorm_sum_unitSphere_smul_mono (ν := ν) x (c := fun i ↦ (‖a i ω‖ : 𝕜))
      (d := fun i ↦ (M i : 𝕜)) (fun i ↦ by
        simpa only [RCLike.norm_ofReal, abs_norm] using (hω i).trans (le_abs_self (M i))) hp

/-- Mean moduli give a lower comparison for independent symmetric integrable scalar
coefficients. The weights may be any nonnegative numbers below the corresponding mean
moduli. The target need not be complete, and `p = ∞` is allowed. -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_unitSphere_le_sum_smul
    {μ : Measure Ω} {a : ι → Ω → 𝕜} (hind : iIndepFun a μ)
    (ha : ∀ i, Integrable (a i) μ)
    (hs : ∀ i (u : Metric.sphere (0 : 𝕜) 1),
      μ.map (fun ω ↦ (u : 𝕜) * a i ω) = μ.map (a i))
    (x : ι → E) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hma : ∀ i, m i ≤ ∫ ω, ‖a i ω‖ ∂μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
      ∑ i, (z i : 𝕜) • (m i : 𝕜) • x i) p (Measure.pi fun _ : ι ↦ ν) ≤
      eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ := by
  have := hind.isProbabilityMeasure
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let L : E →ₗᵢ[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  let y (i : ι) := L (x i)
  suffices h : eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
      ∑ i, (z i : 𝕜) • (m i : 𝕜) • y i) p (Measure.pi fun _ : ι ↦ ν) ≤
      eLpNorm (fun ω ↦ ∑ i, a i ω • y i) p μ by
    simpa only [y, ← map_smul, ← map_sum, LinearIsometry.eLpNorm_comp] using h
  let : MeasurableSpace (UniformSpace.Completion E) := borel _
  let : BorelSpace (UniformSpace.Completion E) := ⟨rfl⟩
  have hν : ν.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := ν)
    Set.univ isCompact_univ (by simp)
  have : (Measure.pi fun _ : ι ↦ ν).IsOpenPosMeasure :=
    @Measure.pi.isOpenPosMeasure ι (fun _ ↦ Metric.sphere (0 : 𝕜) 1) _ _
      (fun _ ↦ ν) _ _ (fun _ ↦ hν)
  let F (z : ι → Metric.sphere (0 : 𝕜) 1) (ω : Ω) :=
    ∑ i, (‖a i ω‖ : 𝕜) • (z i : 𝕜) • y i
  have hF : AEStronglyMeasurable (fun q ↦ F q.1 q.2)
      ((Measure.pi fun _ : ι ↦ ν).prod μ) := by
    simpa only [F, smul_comm (‖a _ _‖ : 𝕜)] using
      aestronglyMeasurable_sum_smul_prod (fun i (z : ι → Metric.sphere (0 : 𝕜) 1) ↦ (z i : 𝕜))
        (fun i ω ↦ (‖a i ω‖ : 𝕜) • y i)
        (fun i ↦ (continuous_subtypeVal.comp (continuous_apply i)).aestronglyMeasurable)
        (fun i ↦ ((RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable
          (ha i).aestronglyMeasurable.norm).smul_const _)
  have hmean (z : ι → Metric.sphere (0 : 𝕜) 1) :
      (∫ ω, F z ω ∂μ) = ∑ i, (z i : 𝕜) • ((∫ ω, ‖a i ω‖ ∂μ : ℝ) : 𝕜) • y i := by
    rw [integral_finsetSum _ (fun i _ ↦ ((ha i).norm.ofReal (𝕜 := 𝕜)).smul_const _)]
    simp_rw [integral_smul_const, integral_ofReal, smul_comm _ (z _ : 𝕜)]
  have hS : Continuous (fun v : ι → 𝕜 ↦ ∑ i, v i • y i) := by fun_prop
  have hlaw := ((hind.polar_law (fun i ↦ (ha i).aemeasurable) ν hs).comp
    hS.measurable).eLpNorm_eq p
  simp only [Function.comp_def, mul_smul] at hlaw
  calc
    _ ≤ eLpNorm (fun z : ι → Metric.sphere (0 : 𝕜) 1 ↦
        ∑ i, (z i : 𝕜) • ((∫ ω, ‖a i ω‖ ∂μ : ℝ) : 𝕜) • y i) p
        (Measure.pi fun _ : ι ↦ ν) :=
      eLpNorm_sum_unitSphere_smul_mono (ν := ν) y (fun i ↦ by
        simpa only [RCLike.norm_ofReal, abs_of_nonneg (hm i),
          abs_of_nonneg ((hm i).trans (hma i))] using hma i) hp
    _ = eLpNorm (fun z ↦ ∫ ω, F z ω ∂μ) p (Measure.pi fun _ : ι ↦ ν) := by simp_rw [hmean]
    _ ≤ ∫⁻ ω, eLpNorm (fun z ↦ F z ω) p (Measure.pi fun _ : ι ↦ ν) ∂μ :=
      eLpNorm_integral_le_lintegral_eLpNorm hF (fun ω ↦ by fun_prop) hp
    _ ≤ eLpNorm (fun ω ↦ eLpNorm (fun z ↦ F z ω) p (Measure.pi fun _ : ι ↦ ν)) p μ := by
      simpa only [eLpNorm_one_eq_lintegral_eNorm (hF.eLpNorm_prod_left (p := p)),
        eNorm_eq_self] using eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := fun ω ↦
          eLpNorm (fun z ↦ F z ω) p (Measure.pi fun _ : ι ↦ ν)) hp
    _ = _ := by
      simpa only [F, Function.comp_def, Prod.swap_prod_mk] using
        (eLpNorm_prod_eq_eLpNorm_eLpNorm (p := p) hF.prod_swap).symm.trans hlaw.symm

end TauCeti
