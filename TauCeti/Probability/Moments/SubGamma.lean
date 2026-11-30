/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Sub-gamma random variables

A real random variable `X` is sub-gamma on the right with variance factor `v : ℝ≥0` and scale
parameter `c : ℝ≥0` under a measure `μ` (`TauCeti.HasSubgammaMGF X v c μ`) when for every
`0 ≤ t` with `c * t < 1`, `exp (t * X)` is integrable and
`mgf X μ t ≤ exp (v * t ^ 2 / (2 * (1 - c * t)))`.

## Main results

* `TauCeti.HasSubgammaMGF`: right-tail sub-gamma condition on the moment-generating function;
* `TauCeti.HasSubgammaMGF.measureReal_gt_sqrt_le`, `TauCeti.HasSubgammaMGF.measureReal_ge_le`,
  and `TauCeti.HasSubgammaMGF.measureReal_gt_le`: sub-gamma tail bounds;
* `TauCeti.HasSubgammaMGF.sum_of_iIndepFun`: stability under finite independent sums;
* `TauCeti.HasSubgammaMGF.integral_sup'_le`: expected maximum of finitely many sub-gamma
  variables, without independence;
* `TauCeti.hasSubgammaMGF_gammaMeasure` and `TauCeti.not_hasSubgammaMGF_gammaMeasure_of_lt`:
  centred gamma laws are sub-gamma with optimal scale parameter `1 / r`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.4.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped ENNReal NNReal Topology

namespace TauCeti

section SubGamma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `X` is sub-gamma on the right with variance factor `v` and scale parameter `c`: for every
`t ≥ 0` with `c * t < 1`, `exp (t * X)` is integrable and
`E exp (t * X) ≤ exp (v * t ^ 2 / (2 * (1 - c * t)))`. -/
@[expose] def HasSubgammaMGF (X : Ω → ℝ) (v c : ℝ≥0) (μ : Measure Ω) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 →
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t)))

namespace HasSubgammaMGF

/-- Exponential integrability for a sub-gamma variable at any admissible nonnegative rate. -/
theorem integrable_exp_mul {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) {t : ℝ}
    (ht : 0 ≤ t) (hct : (c : ℝ) * t < 1) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
  (h t ht hct).1

/-- Moment-generating function bound for a sub-gamma variable at any admissible nonnegative
rate. -/
theorem mgf_le {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) {t : ℝ}
    (ht : 0 ≤ t) (hct : (c : ℝ) * t < 1) :
    mgf X μ t ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t))) :=
  (h t ht hct).2

/-- Monotonicity of `HasSubgammaMGF` in both the variance factor and the scale parameter. -/
theorem mono {X : Ω → ℝ} {v₁ v₂ c₁ c₂ : ℝ≥0} (h : HasSubgammaMGF X v₁ c₁ μ)
    (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) : HasSubgammaMGF X v₂ c₂ μ := by
  intro t ht hct
  have hc1t : (c₁ : ℝ) * t < 1 :=
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) ht).trans_lt hct
  refine ⟨h.integrable_exp_mul ht hc1t, (h.mgf_le ht hc1t).trans (Real.exp_le_exp.2 ?_)⟩
  have _h1 : 0 < 1 - (c₂ : ℝ) * t := sub_pos.2 hct
  have : 1 - (c₂ : ℝ) * t ≤ 1 - (c₁ : ℝ) * t := by
    have : (c₁ : ℝ) * t ≤ (c₂ : ℝ) * t := by gcongr
    linarith
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

/-- A sub-gamma variable lives on a finite measure space (taking `t = 0`). -/
theorem isFiniteMeasure {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) :
    IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 <| by
    simpa using h.integrable_exp_mul le_rfl (by simp)

/-- The total mass of a measure carrying a sub-gamma variable is at most `1`. -/
theorem measureReal_univ_le_one {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) :
    μ.real Set.univ ≤ 1 := by
  simpa using h.mgf_le le_rfl (by simp)

/-- A sub-gamma random variable is almost everywhere measurable. -/
theorem aemeasurable {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) :
    AEMeasurable X μ := by
  set t : ℝ := (2 * (1 + (c : ℝ)))⁻¹
  have ht : 0 < t := by positivity
  have hct : (c : ℝ) * t < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [c.coe_nonneg]
  exact Real.aemeasurable_of_aemeasurable_exp_mul ht.ne'
    (h.integrable_exp_mul ht.le hct).aemeasurable

private theorem measureReal_gt_sqrt_le_zero_zero {X : Ω → ℝ} (h : HasSubgammaMGF X 0 0 μ) :
    μ.real {ω | (0 : ℝ) < X ω} = 0 := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have hnull (δ : ℝ) (hδ : 0 < δ) : μ.real {ω | δ ≤ X ω} = 0 := by
    refine le_antisymm (ge_of_tendsto (f := fun s : ℝ ↦ Real.exp (-(s * δ))) ?_
        (eventually_atTop.2 ⟨(0 : ℝ), fun s hs ↦ ?_⟩)) measureReal_nonneg
    · exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)
    · have hmgf : mgf X μ s ≤ 1 := by simpa using h.mgf_le hs (by simp)
      have hmarkov := measure_ge_le_exp_mul_mgf δ hs (h.integrable_exp_mul hs (by simp))
      rw [neg_mul] at hmarkov
      exact hmarkov.trans (mul_le_of_le_one_right (exp_pos _).le hmgf)
  have hEq : {ω | (0 : ℝ) < X ω} = ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hω ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hω; ⟨n, hn.le⟩,
      fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
  have hm0 : μ {ω | (0 : ℝ) < X ω} = 0 := by
    rw [hEq, measure_iUnion_null_iff]
    intro n
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (hnull _ (by positivity))
  simp [Measure.real, hm0]

private theorem measureReal_gt_sqrt_le_zero {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgammaMGF X 0 c μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (c : ℝ) * t < X ω} ≤ Real.exp (-t) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  by_cases hc : c = 0
  · subst hc
    simpa [measureReal_gt_sqrt_le_zero_zero h] using (exp_pos (-t)).le
  have hbd (n : ℕ) : μ.real {ω | (c : ℝ) * t + 1 / ((n : ℝ) + 1) ≤ X ω} ≤ Real.exp (-t) := by
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    set s : ℝ := t / ((c : ℝ) * t + δ)
    have hδ : 0 < δ := by positivity
    have hs : 0 ≤ s := by positivity
    have hcs : (c : ℝ) * s < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
    have hmgf : mgf X μ s ≤ 1 := by simpa using h.mgf_le hs hcs
    calc μ.real {ω | (c : ℝ) * t + δ ≤ X ω}
        ≤ Real.exp (-s * ((c : ℝ) * t + δ)) * mgf X μ s :=
          measure_ge_le_exp_mul_mgf _ hs (h.integrable_exp_mul hs hcs)
      _ ≤ Real.exp (-s * ((c : ℝ) * t + δ)) * 1 := mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
      _ = Real.exp (-t) := by rw [mul_one]; congr 1; simp only [s]; field_simp
  have hEq : {ω | (c : ℝ) * t < X ω} =
      ⋃ n : ℕ, {ω | (c : ℝ) * t + 1 / ((n : ℝ) + 1) ≤ X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hω ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ ↦ {ω | (c : ℝ) * t + 1 / ((n : ℝ) + 1) ≤ X ω} := by
    intro m n hmn ω hω
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    exact (by linarith :
      (c : ℝ) * t + 1 / ((n : ℝ) + 1) ≤ (c : ℝ) * t + 1 / ((m : ℝ) + 1)).trans hω
  have htend : Tendsto (fun n : ℕ ↦ μ.real {ω | (c : ℝ) * t + 1 / ((n : ℝ) + 1) ≤ X ω})
      atTop (𝓝 (μ.real {ω | (c : ℝ) * t < X ω})) := by
    rw [hEq]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  simpa using le_of_tendsto htend (Eventually.of_forall hbd)

/-- Strict tail bound of a sub-gamma variable at level `√(2 * v * t) + c * t`. -/
theorem measureReal_gt_sqrt_le {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) (t : ℝ) :
    μ.real {ω | Real.sqrt (2 * v * t) + c * t < X ω} ≤ Real.exp (-t) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  rcases lt_or_ge t 0 with ht | ht
  · exact (measureReal_mono (Set.subset_univ _)).trans
      (h.measureReal_univ_le_one.trans (Real.one_le_exp (by linarith)))
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using measureReal_gt_sqrt_le_zero h ht
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set u : ℝ := Real.sqrt (2 * v * t)
  set s : ℝ := u / (v + c * u)
  have hD : 0 < (v : ℝ) + c * u := by positivity
  have hs : 0 ≤ s := by positivity
  have hcs : (c : ℝ) * s < 1 := by rw [mul_div_assoc', div_lt_one hD]; linarith
  have hu2 : u ^ 2 = 2 * v * t := Real.sq_sqrt (by positivity)
  calc μ.real {ω | u + c * t < X ω}
      ≤ μ.real {ω | u + c * t ≤ X ω} := measureReal_mono fun _ (hω : _ < _) ↦ hω.le
    _ ≤ Real.exp (-s * (u + c * t)) * mgf X μ s :=
        measure_ge_le_exp_mul_mgf _ hs (h.integrable_exp_mul hs hcs)
    _ ≤ Real.exp (-s * (u + c * t)) * Real.exp (v * s ^ 2 / (2 * (1 - c * s))) :=
        mul_le_mul_of_nonneg_left (h.mgf_le hs hcs) (exp_pos _).le
    _ = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1
        have h1cs : 1 - (c : ℝ) * s = v / (v + c * u) := by simp only [s]; field_simp; ring
        have hvc : (v : ℝ) + u * c ≠ 0 := by positivity
        rw [h1cs]
        simp only [s]
        field_simp
        nlinarith [hu2]

/-- Bernstein-type tail bound of a sub-gamma variable at level `ε ≥ 0`. -/
theorem measureReal_ge_le {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-(ε ^ 2 / (2 * (v + c * ε)))) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  rcases hε.eq_or_lt with rfl | hεpos
  · simpa using (measureReal_mono (Set.subset_univ _)).trans h.measureReal_univ_le_one
  rcases eq_or_ne v 0 with rfl | hv
  · by_cases hc : c = 0
    · subst hc
      simpa using (measureReal_mono (Set.subset_univ _)).trans h.measureReal_univ_le_one
    · have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
      set s : ℝ := (2 * (c : ℝ))⁻¹
      have hs : 0 ≤ s := by positivity
      have hcs : (c : ℝ) * s < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
      calc μ.real {ω | ε ≤ X ω}
          ≤ Real.exp (-s * ε) * mgf X μ s :=
            measure_ge_le_exp_mul_mgf ε hs (h.integrable_exp_mul hs hcs)
        _ ≤ Real.exp (-s * ε) * 1 := by
            gcongr; simpa using h.mgf_le hs hcs
        _ = Real.exp (-(ε ^ 2 / (2 * ((0 : ℝ≥0) + c * ε)))) := by
            rw [mul_one]; congr 1
            simp only [s, NNReal.coe_zero, zero_add]
            field_simp
  · have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hD : 0 < (v : ℝ) + c * ε := by positivity
    set s : ℝ := ε / (v + c * ε)
    have hs : 0 ≤ s := by positivity
    have hcs : (c : ℝ) * s < 1 := by
      rw [mul_div_assoc', div_lt_one hD]; linarith
    calc μ.real {ω | ε ≤ X ω}
        ≤ Real.exp (-s * ε) * mgf X μ s :=
          measure_ge_le_exp_mul_mgf ε hs (h.integrable_exp_mul hs hcs)
      _ ≤ Real.exp (-s * ε) * Real.exp (v * s ^ 2 / (2 * (1 - c * s))) :=
          mul_le_mul_of_nonneg_left (h.mgf_le hs hcs) (exp_pos _).le
      _ = Real.exp (-(ε ^ 2 / (2 * (v + c * ε)))) := by
          rw [← Real.exp_add]; congr 1
          have h1cs : 1 - (c : ℝ) * s = v / (v + c * ε) := by
            simp only [s]; field_simp; ring
          rw [h1cs]
          simp only [s]
          field_simp
          ring

/-- The two tail bounds of a sub-gamma variable. -/
theorem measureReal_gt_le {X : Ω → ℝ} {v c : ℝ≥0} (h : HasSubgammaMGF X v c μ) (t : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | Real.sqrt (2 * v * t) + c * t < X ω} ≤ Real.exp (-t) ∧
      μ.real {ω | ε ≤ X ω} ≤ Real.exp (-(ε ^ 2 / (2 * (v + c * ε)))) :=
  ⟨h.measureReal_gt_sqrt_le t, h.measureReal_ge_le hε⟩

/-- A finite sum of independent sub-gamma variables is sub-gamma, with the sum of the variance
factors and any common upper bound of the scale parameters. -/
theorem sum_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {v c : ι → ℝ≥0} {c₀ : ℝ≥0} (h : ∀ i ∈ s, HasSubgammaMGF (X i) (v i) (c i) μ)
    (hc : ∀ i ∈ s, c i ≤ c₀) :
    HasSubgammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) c₀ μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  intro t ht hct
  have hcit (i : ι) (hi : i ∈ s) : (c i : ℝ) * t < 1 :=
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hc i hi)) ht).trans_lt hct
  have hmeas : ∀ i ∈ s, AEMeasurable (X i) μ := fun i hi ↦ (h i hi).aemeasurable
  refine ⟨h_indep.integrable_exp_mul_sum_of_aemeasurable hmeas
      fun i hi ↦ (h i hi).integrable_exp_mul ht (hcit i hi), ?_⟩
  have hbound : ∀ i ∈ s, mgf (X i) μ t ≤ Real.exp ((v i : ℝ) * t ^ 2 / (2 * (1 - c₀ * t))) :=
    fun i hi ↦ ((h i hi).mono le_rfl (hc i hi)).mgf_le ht hct
  simpa only [← Finset.sum_div, ← Finset.sum_mul, NNReal.coe_sum] using
    h_indep.mgf_sum_le_exp_sum hmeas hbound

private theorem integral_sup'_le_div_add [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    [Nonempty ι] {Z : ι → Ω → ℝ} {v c : ℝ≥0} (h : ∀ i, HasSubgammaMGF (Z i) v c μ)
    (hM : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)) μ)
    {t : ℝ} (ht : 0 < t) (hct : (c : ℝ) * t < 1) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω) ∂μ ≤
      Real.log (Fintype.card ι) / t + v * t / (2 * (1 - c * t)) := by
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)
  have hpt (ω : Ω) : Real.exp (t * M ω) ≤ ∑ i : ι, Real.exp (t * Z i ω) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ Z i ω)
    rw [show M ω = Z i₀ ω from hi₀]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * Z i ω))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, Real.exp (t * Z i ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ (h i).integrable_exp_mul ht.le hct
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * M ω)) μ :=
    hsum_int.mono' (Real.measurable_exp.comp_aemeasurable
      (hM.aemeasurable.const_mul t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt ω)
  have hjensen : Real.exp (t * ∫ ω, M ω ∂μ) ≤ ∫ ω, Real.exp (t * M ω) ∂μ := by
    simpa [integral_const_mul] using convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (hM.const_mul t) hexp_int
  have hint_le : ∫ ω, Real.exp (t * M ω) ∂μ ≤
      (Fintype.card ι : ℝ) * Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
    calc ∫ ω, Real.exp (t * M ω) ∂μ
        ≤ ∫ ω, ∑ i : ι, Real.exp (t * Z i ω) ∂μ := integral_mono hexp_int hsum_int hpt
      _ = ∑ i : ι, mgf (Z i) μ t :=
          integral_finsetSum _ fun i _ ↦ (h i).integrable_exp_mul ht.le hct
      _ ≤ ∑ _i : ι, Real.exp (v * t ^ 2 / (2 * (1 - c * t))) :=
          Finset.sum_le_sum fun i _ ↦ (h i).mgf_le ht.le hct
      _ = (Fintype.card ι : ℝ) * Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by simp
  have hlog : t * ∫ ω, M ω ∂μ ≤ Real.log (Fintype.card ι) + v * t ^ 2 / (2 * (1 - c * t)) := by
    have : 0 < (Fintype.card ι : ℝ) * Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
      positivity
    simpa [Real.log_mul (by positivity : (Fintype.card ι : ℝ) ≠ 0) (exp_pos _).ne'] using
      Real.log_le_log (exp_pos _) (hjensen.trans hint_le)
  rw [← le_div_iff₀' ht] at hlog
  refine hlog.trans_eq ?_
  field_simp

private theorem integral_sup'_le_of_log_eq_zero [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    [Nonempty ι] {Z : ι → Ω → ℝ} {v c : ℝ≥0} (h : ∀ i, HasSubgammaMGF (Z i) v c μ)
    (hM : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)) μ)
    (hlog : Real.log (Fintype.card ι) = 0) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω) ∂μ ≤ 0 := by
  have hlim : Tendsto (fun t : ℝ ↦ (v : ℝ) * t / (2 * (1 - c * t))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (v : ℝ) * t / (2 * (1 - c * t))) 0 := by
      apply ContinuousAt.div <;> [fun_prop; fun_prop; norm_num]
    simpa using hc.continuousWithinAt.tendsto
  refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 ?_)
  have hc1 : 0 < (1 + (c : ℝ))⁻¹ := inv_pos.2 (by linarith [c.coe_nonneg])
  filter_upwards [eventually_lt_nhds hc1] with t ht1 ht0
  have hct : (c : ℝ) * t < 1 := by
    have h1 : (c : ℝ) * t ≤ c * (1 + (c : ℝ))⁻¹ := by gcongr
    have h2 : (c : ℝ) * (1 + (c : ℝ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith [c.coe_nonneg])]; linarith
    exact h1.trans_lt h2
  simpa [hlog] using integral_sup'_le_div_add h hM ht0 hct

private theorem integral_sup'_le_v_zero [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    [Nonempty ι] {Z : ι → Ω → ℝ} {c : ℝ≥0} (h : ∀ i, HasSubgammaMGF (Z i) 0 c μ)
    (hM : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)) μ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω) ∂μ ≤
      c * Real.log (Fintype.card ι) := by
  by_cases hc : c = 0
  · subst hc
    simp only [NNReal.coe_zero, zero_mul]
    have hlim : Tendsto (fun t : ℝ ↦ Real.log (Fintype.card ι) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun t ht ↦ ?_⟩)
    simpa using integral_sup'_le_div_add h hM (by linarith) (by simp)
  · have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hlim : Tendsto (fun t : ℝ ↦ Real.log (Fintype.card ι) / t)
        (𝓝[<] (c : ℝ)⁻¹) (𝓝 (c * Real.log (Fintype.card ι))) := by
      have hc' : ContinuousAt (fun t : ℝ ↦ Real.log (Fintype.card ι) / t) (c : ℝ)⁻¹ :=
        continuousAt_const.div continuousAt_id (inv_ne_zero hcpos.ne')
      simpa [div_inv_eq_mul, mul_comm] using hc'.continuousWithinAt.tendsto
    refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < (c : ℝ)⁻¹)] with t ht0 ht1
    have hct : (c : ℝ) * t < 1 := by rwa [← lt_div_iff₀' hcpos, one_div]
    simpa using integral_sup'_le_div_add h hM ht0 hct

/-- The expected maximum of finitely many sub-gamma variables, with no independence assumed. -/
theorem integral_sup'_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {Z : ι → Ω → ℝ} {v c : ℝ≥0} (h : ∀ i, HasSubgammaMGF (Z i) v c μ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω) ∂μ ≤
      Real.sqrt (2 * v * Real.log (Fintype.card ι)) + c * Real.log (Fintype.card ι) := by
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog0 : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hcard
  by_cases hM : Integrable M μ
  swap
  · rw [integral_undef hM]; positivity
  rcases hlog0.eq_or_lt with hlog | hlog
  · simpa [← hlog] using integral_sup'_le_of_log_eq_zero h hM hlog.symm
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using integral_sup'_le_v_zero h hM
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set u : ℝ := Real.sqrt (2 * Real.log (Fintype.card ι) / v)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  set t : ℝ := u / (1 + c * u)
  have ht : 0 < t := by positivity
  have hct : (c : ℝ) * t < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
  have hu2 : u ^ 2 = 2 * Real.log (Fintype.card ι) / v := Real.sq_sqrt (by positivity)
  refine (integral_sup'_le_div_add h hM ht hct).trans_eq ?_
  have h1ct : 1 - (c : ℝ) * t = 1 / (1 + c * u) := by simp only [t]; field_simp; ring
  have hsq : Real.sqrt (2 * v * Real.log (Fintype.card ι)) = v * u := by
    calc Real.sqrt (2 * v * Real.log (Fintype.card ι))
        = Real.sqrt ((v : ℝ) ^ 2 * u ^ 2) := by rw [hu2]; congr 1; field_simp
      _ = v * u := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvpos.le, Real.sqrt_sq hu.le]
  have hlog_eq : Real.log (Fintype.card ι) = v * u ^ 2 / 2 := by rw [hu2]; field_simp
  rw [h1ct, hsq, hlog_eq]
  simp only [t]
  field_simp
  ring

end HasSubgammaMGF

/-- Pointwise logarithmic bound for a gamma MGF: `-log (1 - u) - u ≤ u^2 / (2 * (1 - u))` for
`0 ≤ u < 1`. -/
private theorem neg_log_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) - u ≤ u ^ 2 / (2 * (1 - u)) := by
  have hs : HasSum (fun n : ℕ ↦ u ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - u)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hu1⟩)
  have hs2 : HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n : ℝ) + 2)) (-Real.log (1 - u) - u) := by
    have := (hasSum_nat_add_iff' 1).2 hs
    simpa [Finset.sum_range_one, add_assoc, Nat.cast_add, add_comm (1 : ℝ),
      one_add_one_eq_two] using this
  have hg : HasSum (fun n : ℕ ↦ u ^ 2 / 2 * u ^ n) (u ^ 2 / 2 * (1 - u)⁻¹) :=
    (hasSum_geometric_of_lt_one hu0 hu1).mul_left _
  have hterm (n : ℕ) : u ^ (n + 2) / ((n : ℝ) + 2) ≤ u ^ 2 / 2 * u ^ n := by
    calc u ^ (n + 2) / ((n : ℝ) + 2)
        = u ^ 2 * (u ^ n / ((n : ℝ) + 2)) := by rw [pow_add]; ring
      _ ≤ u ^ 2 * (u ^ n / 2) := by
          gcongr
          linarith
      _ = u ^ 2 / 2 * u ^ n := by ring
  simpa [div_eq_mul_inv, mul_assoc, mul_comm (2 : ℝ)] using hasSum_le hterm hs2 hg

/-- A centred gamma variable with shape `a > 0` and rate `r > 0` is sub-gamma on the right with
variance factor `a / r ^ 2` and scale parameter `1 / r`. -/
theorem hasSubgammaMGF_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasSubgammaMGF (fun x ↦ x - a / r) (a / r ^ 2).toNNReal r⁻¹.toNNReal (gammaMeasure a r) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  intro t ht hct
  have htr : t < r := by
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one] at hct
  have hint_id : Integrable (fun x ↦ Real.exp (t * x)) (gammaMeasure a r) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr htr
  have hint : Integrable (fun x ↦ Real.exp (t * (x - a / r))) (gammaMeasure a r) := by
    simpa only [mul_sub, Real.exp_sub, div_eq_mul_inv] using hint_id.mul_const _
  refine ⟨hint, ?_⟩
  have h1tr : 0 < 1 - t / r := sub_pos.2 ((div_lt_one hr).2 htr)
  have hmgf : mgf (fun x ↦ x - a / r) (gammaMeasure a r) t =
      Real.exp (-a * Real.log (1 - t / r) - t * (a / r)) := by
    have hsub : (fun x : ℝ ↦ x - a / r) = fun x ↦ id x + -(a / r) :=
      funext fun x ↦ sub_eq_add_neg _ _
    rw [hsub, mgf_add_const (-(a / r)), TauCeti.Probability.mgf_id_gammaMeasure ha hr htr,
      Real.rpow_def_of_pos h1tr, ← Real.exp_add]
    congr 1
    ring
  rw [hmgf, Real.exp_le_exp, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (inv_nonneg.2 hr.le)]
  have hlog := neg_log_one_sub_sub_le (div_nonneg ht hr.le) ((div_lt_one hr).2 htr)
  calc -a * Real.log (1 - t / r) - t * (a / r)
      = a * (-Real.log (1 - t / r) - t / r) := by ring
    _ ≤ a * ((t / r) ^ 2 / (2 * (1 - t / r))) := by gcongr
    _ = a / r ^ 2 * t ^ 2 / (2 * (1 - r⁻¹ * t)) := by field_simp

/-- Sanity check of `HasSubgammaMGF`: the scale parameter of a gamma law cannot be lowered below
`1 / r`, whatever the variance factor, because `exp (r * X)` is not integrable. -/
theorem not_hasSubgammaMGF_gammaMeasure_of_lt {a r : ℝ} (ha : 0 < a) (v : ℝ≥0)
    {c : ℝ≥0} (hc : (c : ℝ) < r⁻¹) :
    ¬ HasSubgammaMGF (fun x ↦ x - a / r) v c (gammaMeasure a r) := by
  have hr_inv : 0 < r⁻¹ := lt_of_le_of_lt c.coe_nonneg hc
  have hr : 0 < r := inv_pos.1 hr_inv
  intro h
  have hcr : (c : ℝ) * r < 1 := by
    simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_right hc hr
  have hint := h.integrable_exp_mul hr.le hcr
  have hint_id : Integrable (fun x ↦ Real.exp (r * x)) (gammaMeasure a r) := by
    have heq : (fun x ↦ Real.exp (r * x)) =
        fun x ↦ Real.exp (r * (x - a / r)) * Real.exp (r * (a / r)) := by
      ext x; rw [← Real.exp_add]; ring_nf
    rw [heq]
    exact hint.mul_const _
  exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure ha hr le_rfl hint_id

end SubGamma

end TauCeti
