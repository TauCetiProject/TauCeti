/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Smoothing
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.SincSq
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Topology.Algebra.Order.Field

/-!
# Examples for the smoothing condition

For independent identically distributed summands,
`TauCeti.Probability.exists_integrable_norm_charFun_pow_iff` relates integrable powers of the
characteristic function to bounded densities of partial sums. See Bobkov and Marsiglietti,
*Asymptotic behavior of Rényi entropy in the central limit theorem*, §2, following (2.1).

* The uniform law on `[-1, 1]` has a bounded density, but its characteristic function only
  becomes integrable on squaring.
* For Rademacher signs both sides fail. Even without independence the sums are integer valued.
* Repeating a single variable with density `|x|^(-1/3) / 3` on `[-1, 1]` separates the two
  conditions. Plancherel gives a square-integrable characteristic function, but dilation
  preserves the singularity in every positive-time sum. This gives
  `TauCeti.Examples.Smoothing.exists_identDistrib_integrable_norm_charFun_sq_no_bounded_density_sum`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.Smoothing

/-! ## A bounded density need not give an integrable characteristic function -/

/-- The uniform density has height `1/2`. The choice of endpoints does not affect the law. -/
example : uniformMeasure (-1) 1 =
    volume.withDensity (fun x ↦ ENNReal.ofReal ((Ioc (-1) 1).indicator (fun _ ↦ 1 / 2) x)) := by
  rw [uniformMeasure_eq_withDensity]
  congr 1
  funext x
  rw [uniformPDF_eq_ofReal_uniformPDFReal]
  by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> norm_num [hx]

/-- The first power fails absolute integrability, whereas the second has integral `π`. -/
example :
    (∀ t, charFun (uniformMeasure (-1) 1) t = (sinc t : ℂ)) ∧
    ¬ Integrable (fun t ↦ ‖charFun (uniformMeasure (-1) 1) t‖) ∧
    Integrable (fun t ↦ ‖charFun (uniformMeasure (-1) 1) t‖ ^ 2) ∧
    (∫ t, ‖charFun (uniformMeasure (-1) 1) t‖ ^ 2) = π := by
  have hφ (t : ℝ) : charFun (uniformMeasure (-1) 1) t = (sinc t : ℂ) := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [charFun_uniformMeasure_zero (by norm_num), sinc_zero, Complex.ofReal_one]
    rw [charFun_uniformMeasure (by norm_num) ht, sinc_of_ne_zero ht]
    push_cast
    simp only [mul_one, mul_neg_one, neg_mul, mul_comm Complex.I (t : ℂ)]
    rw [← Complex.two_sinh, Complex.sinh_mul_I]
    field_simp
    ring
  refine ⟨hφ, ?_⟩
  simp only [hφ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨fun h ↦ not_integrableOn_Ioi_sin_sq_div (a := 0) ?_,
    integrable_sinc_sq, integral_sinc_sq⟩
  -- Multiplication by the bounded sine would make sin²(t) / t integrable as well.
  refine Integrable.mono' h.integrableOn (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [sinc_of_ne_zero (ne_of_gt ht), sq, mul_div_assoc, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

/-! ## A discrete law for which neither condition holds -/

/-- Every partial sum of Rademacher variables is carried by a Lebesgue null set. -/
private theorem not_absolutelyContinuous_map_sum_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) (n : ℕ) :
    ¬ P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) ≪ volume := by
  have := (hX 0).isProbabilityMeasure
  let S := (Int.castRingHom ℝ).range
  have hc : (S : Set ℝ).Countable := countable_range (Int.castRingHom ℝ)
  have hm : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable
  intro hac
  have hnull := hac (hc.measure_zero volume)
  rw [Measure.map_apply_of_aemeasurable hm hc.measurableSet] at hnull
  obtain ⟨ω, hω, hsign⟩ := ((measure_eq_zero_iff_ae_notMem.1 hnull).and
    (ae_all_iff.2 fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hX i).map_eq)).exists
  apply hω
  exact S.sum_mem fun i _ ↦ by
    rcases hsign i with h | h
    · rw [h]; exact S.one_mem
    · rw [h]; exact S.neg_mem S.one_mem

/-- No power of the modulus of the Rademacher characteristic function is integrable. -/
example (ν : ℕ) : ¬ Integrable (fun t ↦ ‖charFun rademacherMeasure t‖ ^ ν) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX (i : ℕ) : HasLaw (X i) rademacherMeasure P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) i).hasLaw
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hX i).identDistrib (hX 0)
  intro h
  rw [← (hX 0).map_eq] at h
  obtain ⟨n, f, -, -, heq⟩ := (exists_integrable_norm_charFun_pow_iff X hi hid).1 ⟨ν, h⟩
  apply not_absolutelyContinuous_map_sum_rademacher hX n
  rw [heq]
  exact withDensity_absolutelyContinuous _ _

/-! ## Identical summands without independence -/

/-- A square-integrable density with a singularity at the origin. -/
private noncomputable def singularPDF : ℝ → ℝ :=
  (Icc (-1) 1).indicator (fun x : ℝ ↦ |x| ^ (-1 / 3 : ℝ) / 3)

private theorem measurable_singularPDF : Measurable singularPDF :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

private theorem singularPDF_nonneg (x : ℝ) : 0 ≤ singularPDF x :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

private theorem integral_singularPDF : ∫ x, singularPDF x = 1 := by
  have h := integral_abs_sub_rpow_of_le (r := -1 / 3) (c := 0) (a := -1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [singularPDF, integral_indicator measurableSet_Icc, integral_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), neg_div, h]
  norm_num

private theorem memLp_singularPDF : MemLp singularPDF 2 := by
  rw [singularPDF, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have h : MemLp (fun x : ℝ ↦ ‖x‖ ^ (-1 / 3 : ℝ)) 2 (volume.restrict (Icc (-1) 1)) :=
    isCompact_Icc.isBounded.memLp_norm_rpow_restrict (by norm_num) (by norm_num)
  simpa only [Real.norm_eq_abs, div_eq_mul_inv] using h.mul_const 3⁻¹

private theorem tendsto_singularPDF : Tendsto singularPDF (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_neg_nhdsGT_zero (y := -1 / 3) (by norm_num)).atTop_div_const
    (by norm_num : (0 : ℝ) < 3)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
    (by norm_num : (-1 : ℝ) < 0) zero_lt_one)] with x hx hx'
  rw [singularPDF, indicator_of_mem hx', abs_of_pos hx]

/-- No change on a null set can make the dilated density bounded. -/
private theorem not_bounded_singularPDF_div {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (singularPDF x)).map (c * ·) ≠
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  intro heq
  -- The law of the sum has density y ↦ singularPDF (y / c) / c.
  have hmap := map_affine_withDensity_volume (a := 0)
    (fun x ↦ ENNReal.ofReal (singularPDF x)) hc.ne'
  simp only [zero_add, heq] at hmap
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (measurable_affineDensity measurable_singularPDF.ennreal_ofReal 0 c).aemeasurable
    hf.ennreal_ofReal.aemeasurable).1 hmap.symm
  have hd : Tendsto (fun x ↦ x / c) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 hc)).congr fun x ↦ inv_mul_eq_div c x
  have ht : Tendsto (fun x ↦ singularPDF (x / c) / c) (𝓝[>] 0) atTop :=
    (tendsto_singularPDF.comp hd).atTop_div_const hc
  obtain ⟨C, hC⟩ := hb
  -- Every right neighbourhood of zero meets the set where the densities agree.
  have hne : (𝓝[>] (0 : ℝ) ⊓ ae volume).NeBot :=
    isOpen_Ioi.neBot_nhdsWithin_inf_ae (by rw [closure_Ioi]; exact self_mem_Ici)
  obtain ⟨x, hx, he⟩ := ((ht.eventually (eventually_gt_atTop C)).filter_mono
    inf_le_left |>.and (hae.filter_mono inf_le_right)).exists
  rw [affineDensity_apply, sub_zero, abs_of_pos hc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_eq_div] at he
  have hle := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x))
  have hC₀ := (abs_nonneg _).trans (hC 0)
  exact hx.not_ge ((ENNReal.ofReal_le_ofReal_iff hC₀).1 (he.trans_le hle))

/-- The forward implication of the smoothing condition fails for identically distributed
summands without independence, even with exponent two. -/
theorem exists_identDistrib_integrable_norm_charFun_sq_no_bounded_density_sum :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ∃ X : ℕ → ℝ → ℝ,
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      Integrable (fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ 2) ∧
      ¬ ∃ n : ℕ, ∃ f : ℝ → ℝ, Measurable f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧
        P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  let P := volume.withDensity fun x ↦ ENNReal.ofReal (singularPDF x)
  have hP : IsProbabilityMeasure P :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
      (ae_of_all _ singularPDF_nonneg) integral_singularPDF
  refine ⟨P, hP, fun _ ↦ id, fun _ ↦ IdentDistrib.refl measurable_id.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_id]
    have hφ : MemLp (charFun P) 2 := memLp_charFun_withDensity_two
      measurable_singularPDF.ennreal_ofReal.aemeasurable (by
        simpa only [ENNReal.toReal_ofReal (singularPDF_nonneg _)] using memLp_singularPDF)
    exact (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).1 hφ
  · rintro ⟨n, f, hf, hb, heq⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hac := withDensity_absolutelyContinuous volume (fun x ↦ ENNReal.ofReal (f x))
      rw [← heq] at hac
      have hzero := hac (measure_singleton (0 : ℝ))
      simp [Measure.map_const] at hzero
    · apply not_bounded_singularPDF_div (c := n) (by positivity) hf hb
      simpa only [id_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using heq

end TauCeti.Examples.Smoothing
