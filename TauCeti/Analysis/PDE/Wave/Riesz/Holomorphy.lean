/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Holomorphic dependence of Minkowski Riesz pairings

For a continuous compactly supported test function, the future and past Riesz integrals
are holomorphic on the half-plane `Re α > n - 1`. This is the starting domain for analytic
continuation by the wave equation. We use `TauCeti.analyticOnNhd_integral_of_dominated`:
on either side of `t² - ‖x‖² = 1` a different endpoint of a real interval controls the power.

When the support misses the future light cone, the future integral itself is entire.
Any entire continuation then vanishes at every zero of the Riesz constant. In odd space
dimension at least three this includes the value at two, the support calculation
behind the flat Huygens principle.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  EMS, 2007, Definition 1.2.1, Lemma 1.2.2 and Proposition 1.2.4.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81** (1949).
-/

public section

open Complex Filter MeasureTheory Module Set
open scoped ComplexOrder Topology

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At each fixed spacetime point `(t, x)` the Riesz function is entire in its parameter.
When `t ≤ ‖x‖`, the pointwise family is identically zero. -/
theorem differentiable_rieszFunction (p : ℝ × E) :
    Differentiable ℂ (fun α ↦ rieszFunction α p) := by
  rcases lt_or_ge ‖p.2‖ p.1 with h | h
  · simp_rw [rieszFunction_of_norm_lt h]
    have hγ := sq_sub_sq_norm_pos h
    exact (differentiable_rieszConst _).mul
      ((((differentiable_id.sub_const _).sub_const _).div_const _).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hγ.ne')))
  · simp_rw [rieszFunction_of_le h]
    exact differentiable_const _

/-- On a vertical strip, the two real endpoint kernels with their constants divided out
control the growth of the kernel at every point. -/
private theorem norm_rieszFunction_le {a b C : ℝ} {α : ℂ}
    (ha : rieszConst (finrank ℝ E) a ≠ 0) (hb : rieszConst (finrank ℝ E) b ≠ 0)
    (hl : a ≤ α.re) (hu : α.re ≤ b) (hC : ‖rieszConst (finrank ℝ E) α‖ ≤ C)
    (p : ℝ × E) :
    ‖rieszFunction α p‖ ≤ C * (‖rieszFunction a p‖ / ‖rieszConst (finrank ℝ E) a‖ +
      ‖rieszFunction b p‖ / ‖rieszConst (finrank ℝ E) b‖) := by
  rcases lt_or_ge ‖p.2‖ p.1 with h | h
  · have hγ := sq_sub_sq_norm_pos h
    simp only [norm_rieszFunction_of_norm_lt h, ofReal_re,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr ha),
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hb)]
    refine mul_le_mul hC ?_ (Real.rpow_nonneg hγ.le _) ((norm_nonneg _).trans hC)
    exact Real.rpow_le_rpow_add_rpow_of_mem_Icc hγ ⟨by linarith, by linarith⟩
  · simp [rieszFunction_of_le h]

/-- Joint continuity in the parameter and the spacetime point off the future light cone. -/
theorem continuousAt_rieszFunction {q : ℂ × ℝ × E} (h : ‖q.2.2‖ ≠ q.2.1) :
    ContinuousAt (fun z : ℂ × ℝ × E ↦ rieszFunction z.1 z.2) q := by
  have hx : Continuous (fun z : ℂ × ℝ × E ↦ ‖z.2.2‖) := by fun_prop
  have ht : Continuous (fun z : ℂ × ℝ × E ↦ z.2.1) := by fun_prop
  rcases h.lt_or_gt with hp | hp
  · have hγ : Continuous (fun z : ℂ × ℝ × E ↦ ((z.2.1 ^ 2 - ‖z.2.2‖ ^ 2 : ℝ) : ℂ)) := by
      fun_prop
    have hw : Continuous (fun z : ℂ × ℝ × E ↦ (z.1 - finrank ℝ E - 1) / 2) := by fun_prop
    have hC := (differentiable_rieszConst (finrank ℝ E)).continuous
    refine ((hC.comp continuous_fst).continuousAt.mul
      (hγ.continuousAt.cpow hw.continuousAt
        (ofReal_mem_slitPlane.mpr (sq_sub_sq_norm_pos hp)))).congr ?_
    filter_upwards [(isOpen_lt hx ht).mem_nhds hp] with z hz
    exact (rieszFunction_of_norm_lt hz).symm
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt ht hx).mem_nhds hp] with z hz
    exact (rieszFunction_of_le (le_of_lt hz)).symm

variable [MeasurableSpace E] {φ : ℝ × E → ℂ}

private theorem analyticOnNhd_pairing_of_dominated [OpensMeasurableSpace E] {ν : Measure (ℝ × E)}
    (hφ : Continuous φ) {s : Set ℂ} (hs : IsOpen s)
    (hdom : ∀ α ∈ s, ∃ t ∈ 𝓝 α, ∃ g : ℝ × E → ℝ, Integrable g ν ∧
      ∀ p, ∀ z ∈ t, ‖rieszFunction z p * φ p‖ ≤ g p) :
    AnalyticOnNhd ℂ (fun α ↦ ∫ p, rieszFunction α p * φ p ∂ν) s := by
  refine analyticOnNhd_integral_of_dominated hs
    (fun z _ ↦ ((measurable_rieszFunction z).mul hφ.measurable).aestronglyMeasurable) ?_
    (Eventually.of_forall fun p ↦ ((differentiable_rieszFunction p).mul_const _).differentiableOn)
  intro α hα
  obtain ⟨t, ht, g, hg, h⟩ := hdom α hα
  exact ⟨t, ht, g, hg, Eventually.of_forall h⟩

/-- Reversing time moves the reflection `(t, x) ↦ (-t, x)` from the Riesz function to the test
function: `∫ R(α)(-t, x) φ(t, x) = ∫ R(α)(t, x) φ(-t, x)` for the product of Lebesgue measure in
`t` and any measure in `x`. -/
theorem integral_rieszFunction_neg_fst_mul (α : ℂ) (φ : ℝ × E → ℂ) (μ : Measure E) :
    ∫ p : ℝ × E, rieszFunction α (-p.1, p.2) * φ p ∂(volume.prod μ) =
      ∫ p : ℝ × E, rieszFunction α p * φ (-p.1, p.2) ∂(volume.prod μ) := by
  have he := LinearIsometryEquiv.measurePreserving_negFst (R := ℝ) (volume : Measure ℝ) μ
  have hemb : MeasurableEmbedding (LinearIsometryEquiv.negFst ℝ ℝ E) := by
    rw [LinearIsometryEquiv.coe_negFst]
    exact (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ)
      (MeasurableEquiv.refl E)).measurableEmbedding
  simpa [LinearIsometryEquiv.negFst_apply] using
    he.integral_comp hemb fun p ↦ rieszFunction α p * φ (-p.1, p.2)

section HalfPlane

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The future Riesz pairing with a continuous compactly supported function is holomorphic
throughout the half-plane of local integrability, for any spatial Haar measure. -/
theorem analyticOnNhd_integral_rieszFunction_mul (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    AnalyticOnNhd ℂ (fun α ↦ ∫ p, rieszFunction α p * φ p ∂(volume.prod μ))
      {α | (finrank ℝ E : ℝ) - 1 < α.re} := by
  refine analyticOnNhd_pairing_of_dominated hφ (isOpen_lt continuous_const continuous_re) ?_
  intro α hα
  let n := finrank ℝ E
  obtain ⟨a, ha, haα⟩ := exists_between (α := ℝ) hα
  obtain ⟨b, hαb⟩ := exists_gt α.re
  have hb := ha.trans (haα.trans hαb)
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr finrank_pos
  have hpos (x : ℝ) (hx : (n : ℝ) - 1 < x) : rieszConst n x ≠ 0 :=
    (rieszConst_pos (by linarith) hx).ne'
  let g := fun (x : ℝ) (p : ℝ × E) ↦ ‖rieszFunction x p * φ p‖ / ‖rieszConst n x‖
  have hg (x : ℝ) (hx : (n : ℝ) - 1 < x) : Integrable (g x) (volume.prod μ) := by
    have hloc := locallyIntegrable_rieszFunction (E := E) (μ := μ) (α := x) (by simpa using hx)
    have hi : Integrable (fun p ↦ rieszFunction x p * φ p) (volume.prod μ) :=
      hloc.integrable_smul_right_of_hasCompactSupport hφ hc
    exact hi.norm.div_const _
  let C := ‖rieszConst n α‖ + 1
  refine ⟨{z : ℂ | a < z.re ∧ z.re < b ∧ ‖rieszConst n z‖ < C}, ?_, _,
    ((hg a ha).add (hg b hb)).const_mul C, ?_⟩
  · exact ((isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt (differentiable_rieszConst n).continuous.norm continuous_const))).mem_nhds
          ⟨haα, hαb, lt_add_one _⟩
  · rintro p z ⟨hl, hu, hz⟩
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (norm_rieszFunction_le (hpos a ha) (hpos b hb) hl.le hu.le hz.le p)
      (norm_nonneg _)).trans_eq ?_
    simp only [Pi.add_apply, g, norm_mul, n]
    ring

/-- The past Riesz pairing, obtained by reversing time, is holomorphic on the same half-plane. -/
theorem analyticOnNhd_integral_rieszFunction_neg_fst_mul (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    AnalyticOnNhd ℂ (fun α ↦ ∫ p : ℝ × E, rieszFunction α (-p.1, p.2) * φ p ∂(volume.prod μ))
      {α | (finrank ℝ E : ℝ) - 1 < α.re} := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  simp_rw [integral_rieszFunction_neg_fst_mul _ φ μ]
  simpa [e, Function.comp_def, LinearIsometryEquiv.negFst_apply] using
    analyticOnNhd_integral_rieszFunction_mul (μ := μ) (hφ.comp e.continuous)
      (hc.comp_homeomorph e.toHomeomorph)

end HalfPlane

variable [OpensMeasurableSpace E] {ν : Measure (ℝ × E)} [IsFiniteMeasureOnCompacts ν]

/-- If the support of the test function misses the future light cone, the ordinary integral
gives an entire function, even outside the half-plane of local integrability. -/
theorem differentiable_integral_rieszFunction_mul_of_disjoint (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hcone : ∀ p : ℝ × E, ‖p.2‖ = p.1 → p ∉ tsupport φ) :
    Differentiable ℂ (fun α ↦ ∫ p, rieszFunction α p * φ p ∂ν) := by
  refine analyticOnNhd_univ_iff_differentiable.mp
    (analyticOnNhd_pairing_of_dominated hφ isOpen_univ ?_)
  intro α _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall α 1).prod hc.isCompact).exists_bound_of_continuousOn
    (f := fun z ↦ rieszFunction z.1 z.2)
    (fun z hz ↦ (continuousAt_rieszFunction (fun h ↦ hcone z.2 h hz.2)).continuousWithinAt)
  refine ⟨Metric.closedBall α 1, Metric.closedBall_mem_nhds _ one_pos, _,
    (hφ.integrable_of_hasCompactSupport hc).norm.const_mul C, ?_⟩
  intro p z hz
  by_cases hp : p ∈ tsupport φ
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (z, p) ⟨hz, hp⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- At every zero of the Riesz constant, any entire continuation of the future Riesz
pairing annihilates test functions supported away from the future light cone. -/
theorem eq_zero_of_rieszConst_eq_zero_of_disjoint (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hcone : ∀ p : ℝ × E, ‖p.2‖ = p.1 → p ∉ tsupport φ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heq : ∀ z : ℂ, (finrank ℝ E : ℝ) - 1 < z.re → F z = ∫ p, rieszFunction z p * φ p ∂ν)
    {α : ℂ} (hα : rieszConst (finrank ℝ E) α = 0) : F α = 0 := by
  have hd := differentiable_integral_rieszFunction_mul_of_disjoint (ν := ν) hφ hc hcone
  have he : F = fun z ↦ ∫ p, rieszFunction z p * φ p ∂ν := by
    refine (analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_eventuallyEq
      (analyticOnNhd_univ_iff_differentiable.mpr hd) (z₀ := (finrank ℝ E : ℂ)) ?_
    have hn : (finrank ℝ E : ℝ) - 1 < (finrank ℝ E : ℂ).re := by simp
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hn] with z hz
    exact heq z hz
  rw [he]
  simp [rieszFunction_def, hα]

/-- In odd space dimension at least three, a test function supported away from the future
light cone admits an entire Riesz pairing vanishing at two. -/
theorem exists_entire_rieszPairing_two_eq_zero (hodd : Odd (finrank ℝ E))
    (h3 : 3 ≤ finrank ℝ E) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hcone : ∀ p : ℝ × E, ‖p.2‖ = p.1 → p ∉ tsupport φ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ α : ℂ, (finrank ℝ E : ℝ) - 1 < α.re → F α = ∫ p, rieszFunction α p * φ p ∂ν) ∧
      F 2 = 0 := by
  have hd := differentiable_integral_rieszFunction_mul_of_disjoint (ν := ν) hφ hc hcone
  refine ⟨_, hd, fun _ _ ↦ rfl, ?_⟩
  have hzero : rieszConst (finrank ℝ E) 2 = 0 := by
    obtain ⟨k, hk⟩ := hodd
    refine (rieszConst_eq_zero_iff _ _).mpr (.inr ⟨k - 1, ?_⟩)
    have he : finrank ℝ E = 3 + 2 * (k - 1) := by omega
    rw [he]
    push_cast
    ring
  exact eq_zero_of_rieszConst_eq_zero_of_disjoint (ν := ν) hφ hc hcone hd (fun _ _ ↦ rfl) hzero

end TauCeti.Minkowski
