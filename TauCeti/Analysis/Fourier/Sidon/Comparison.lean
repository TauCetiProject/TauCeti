/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Sidon.Interpolation
public import TauCeti.Probability.Distributions.Steinhaus.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Steinhaus.Product

/-!
# Pisier's comparison of Sidon sums with independent phase sums

Let `φ` be a family of continuous characters of a compact group `G`, and suppose `φ` has Sidon
bound `C` on a set of indices. For vectors `x₁, …, xₙ` of a complex normed space, distinct
indices `k₁, …, kₙ` in that set and `1 ≤ p ≤ ∞`, the `Lᵖ` norm over `G` of the character sum
`t ↦ ∑ φ_{kᵢ}(t) xᵢ` and the `Lᵖ` norm of the sum `∑ rᵢ xᵢ` with independent uniform phases `rᵢ`
are comparable, with the factor `C` in both directions. The comparison rests on a multiplier
theorem: multiplying the coefficients of a character sum by complex numbers of modulus at most
one costs at most the factor `C` in every `Lᵖ(G)` norm.

## Main declarations

* `TauCeti.FamilySidonBound.norm_apply_eq_one`: a continuous character in a Sidon family takes
  values in the unit circle.
* `TauCeti.FamilySidonBound.eLpNorm_sum_mul_smul_le`: the multiplier theorem for Sidon
  character sums.
* `TauCeti.FamilySidonBound.eLpNorm_sum_phase_smul_le`,
  `TauCeti.FamilySidonBound.eLpNorm_sum_character_smul_le`: Pisier's two-sided comparison
  between character sums and independent phase sums.
* `TauCeti.SidonBound.eLpNorm_sum_phase_smul_le`,
  `TauCeti.SidonBound.eLpNorm_sum_fourier_smul_le`: the comparison for trigonometric
  polynomials with frequencies in a Sidon set of integers.

## Implementation notes

The multiplier theorem holds for any right-invariant measure on `G`. By the interpolation
characterization of Sidon bounds, the multiplied sum is the convolution of the original one with
a complex measure of total variation at most `C`. We test the convolution against a norming
functional at each point, so only scalar integrals against the complex measure occur and no
completeness of the target space is needed. The pointwise bound is then integrated by
Minkowski's integral inequality and translation invariance.

For the comparison, apply the multiplier theorem to each fixed tuple of phases. For each fixed
point of `G`, multiplying independent phases by the character values does not change their joint
law. Integrating over the product of `G` with the probability space then exchanges the two
sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Section 6.5, results 6.5.1 and 6.5.5 and the interpolation argument in the
  proof of 6.5.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {G ι κ X : Type*} [AddGroup G] [TopologicalSpace G] [CompactSpace G]

/-- A continuous multiplicative function belonging to a Sidon family on a compact group takes
values in the unit circle. -/
theorem FamilySidonBound.norm_apply_eq_one {φ : ι → C(G, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) {i : ι} (hi : i ∈ Λ)
    (hφ : ∀ s t, φ i (s + t) = φ i s * φ i t) (t : G) : ‖φ i t‖ = 1 := by
  -- A Sidon family has no zero member, so `φ i` does not vanish identically.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, φ i t₀ ≠ 0 := by
    by_contra! h0
    have h1 := h.sum_norm_le (κ := Unit) (fun _ ↦ i) (fun _ _ _ ↦ rfl) (fun _ ↦ hi) fun _ ↦ 1
    have hφ0 : φ i = 0 := ContinuousMap.ext h0
    norm_num [hφ0] at h1
  have h0 : φ i 0 = 1 := (mul_eq_right₀ ht₀).1 (by rw [← hφ, zero_add])
  -- Boundedness of the powers `φ i (n • s) = φ i s ^ n` gives `‖φ i s‖ ≤ 1`.
  have hle (s : G) : ‖φ i s‖ ≤ 1 := by
    have hpow (n : ℕ) : ‖φ i (n • s)‖ = ‖φ i s‖ ^ n := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [succ_nsmul, hφ, norm_mul, ih, pow_succ]
    by_contra! hs
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖φ i‖ hs
    exact (hn.trans_le ((hpow n).symm.le.trans (ContinuousMap.norm_coe_le_norm _ _))).false
  refine (hle t).antisymm ?_
  have hneg := congrArg norm (hφ t (-t))
  rw [add_neg_cancel, h0, norm_one, norm_mul] at hneg
  calc (1 : ℝ) = ‖φ i t‖ * ‖φ i (-t)‖ := hneg
    _ ≤ ‖φ i t‖ * 1 := by gcongr; exact hle _
    _ = ‖φ i t‖ := mul_one _

variable [MeasurableSpace G] [BorelSpace G] [Fintype κ]

/-- Pointwise convolution bound: if the moments of a complex measure `μ` at the characters
`φᵢ` are `cᵢ`, the character sum with coefficients multiplied by the `cᵢ` is dominated at each
point by the variation average of the translates of the original sum. Each value is tested
against a norming functional, so only scalar integrals against `μ` occur. -/
private theorem enorm_sum_mul_smul_le_lintegral [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : κ → C(G, ℂ)} (hφ : ∀ i s t, φ i (s + t) = φ i s * φ i t) {μ : VectorMeasure G ℂ}
    {c : κ → ℂ} (hc : ∀ i, μ.integralContinuousMap (φ i) = c i) (x : κ → X) (t : G) :
    ‖∑ i, (c i * φ i t) • x i‖ₑ ≤ ∫⁻ s, ‖∑ i, φ i (t + s) • x i‖ₑ ∂μ.variation := by
  set y := ∑ i, (c i * φ i t) • x i
  by_cases hy : ‖y‖ = 0
  · simp [← ofReal_norm, hy]
  obtain ⟨f, hf, hfy⟩ := exists_dual_vector ℂ y hy
  let g : C(G, ℂ) := ∑ i, (φ i t * f (x i)) • φ i
  have hg : μ.integralContinuousMap g = f y := by
    simp only [g, y, map_sum, map_smul, hc, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgs (s : G) : ‖g s‖ₑ ≤ ‖∑ i, φ i (t + s) • x i‖ₑ := by
    have hgP : g s = f (∑ i, φ i (t + s) • x i) := by
      simp only [g, hφ, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hgP, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((f.le_opNorm _).trans ?_)
    rw [hf, one_mul]
  calc ‖y‖ₑ = ‖f y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, hfy, RCLike.norm_ofReal, abs_norm]
    _ = ‖∫ᵛ s, g s ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ := by
        rw [← hg, VectorMeasure.integralContinuousMap_apply]
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * ∫⁻ s, ‖g s‖ₑ ∂μ.variation :=
        VectorMeasure.eNorm_integral_le_lintegral_eNorm
    _ ≤ 1 * ∫⁻ s, ‖∑ i, φ i (t + s) • x i‖ₑ ∂μ.variation := by
        gcongr with s
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
        · exact hgs s
    _ = _ := one_mul _

/-- **Multiplier theorem for Sidon character sums.** If the characters `φ_{kᵢ}` belong to a
family with Sidon bound `C`, multiplying the coefficients of a character sum by complex numbers
of modulus at most one increases its `Lᵖ` norm, `1 ≤ p ≤ ∞`, at most by the factor `C`. The
measure on `G` may be any s-finite right-invariant measure and the target any complex
seminormed space. -/
theorem FamilySidonBound.eLpNorm_sum_mul_smul_le [T2Space G] [MeasurableAdd G]
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : ι → C(G, ℂ)} {Λ : Set ι} {C : ℝ≥0} (h : FamilySidonBound φ Λ C) {k : κ → ι}
    (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ)
    (hφ : ∀ i s t, φ (k i) (s + t) = φ (k i) s * φ (k i) t)
    {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant] {c : κ → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (x : κ → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ∑ i, (c i * φ (k i) t) • x i) p ν ≤
      C * eLpNorm (fun t ↦ ∑ i, φ (k i) t • x i) p ν := by
  classical
  -- Interpolate the multipliers, extended by zero off the tuple, by a complex measure.
  obtain ⟨μ, -, hμC, hμ⟩ := h.exists_interpolating_measure
    (fun l ↦ Function.extend k c 0 l) fun l ↦ by
      by_cases hl : ∃ i, k i = l
      · obtain ⟨i, hi⟩ := hl
        simpa [← hi, hk.extend_apply] using hc i
      · simp [Function.extend_apply' _ _ _ hl]
  have hmom (i : κ) : μ.integralContinuousMap (φ (k i)) = c i := by
    simpa [VectorMeasure.integralContinuousMap_apply, hk.extend_apply] using hμ ⟨k i, hΛ i⟩
  have : IsFiniteMeasure μ.variation := ⟨hμC.trans_lt ENNReal.coe_lt_top⟩
  set P : G → X := fun t ↦ ∑ i, φ (k i) t • x i with hP
  -- Minkowski's integral inequality and translation invariance of `ν`. The translates of `P`
  -- separate the variables, which gives joint measurability without a countable base of `G`.
  have hK : AEMeasurable (Function.uncurry fun t s ↦ ‖P (t + s)‖ₑ) (ν.prod μ.variation) := by
    have hsep : (Function.uncurry fun t s ↦ ‖P (t + s)‖ₑ) =
        fun z : G × G ↦ ‖∑ i, (φ (k i) z.1 * φ (k i) z.2) • x i‖ₑ := by
      funext ⟨t, s⟩
      simp [hP, hφ]
    rw [hsep]
    exact (by fun_prop : AEStronglyMeasurable
      (fun z : G × G ↦ ∑ i, (φ (k i) z.1 * φ (k i) z.2) • x i) (ν.prod μ.variation)).eNorm
  have hPm : StronglyMeasurable P := by
    rw [hP]
    fun_prop
  have htrans : ∀ᵐ s ∂μ.variation, eLpNorm (fun t ↦ ‖P (t + s)‖ₑ) p ν ≤ eLpNorm P p ν :=
    .of_forall fun s ↦ le_of_eq <| by
      rw [eLpNorm_eNorm (fun t ↦ P (t + s))
          (hPm.comp_measurable (measurable_add_const s)).aestronglyMeasurable,
        ← eLpNorm_comp_measurePreserving hPm.aestronglyMeasurable
          (measurePreserving_add_right ν s), Function.comp_def]
  calc eLpNorm (fun t ↦ ∑ i, (c i * φ (k i) t) • x i) p ν
      ≤ eLpNorm (fun t ↦ ∫⁻ s, 1 * ‖P (t + s)‖ₑ ∂μ.variation) p ν :=
        eLpNorm_mono_eNorm (by fun_prop) fun t ↦ by
          simpa only [eNorm_eq_self, one_mul] using
            enorm_sum_mul_smul_le_lintegral (φ := fun i ↦ φ (k i)) (hφ ·) hmom x t
    _ ≤ (∫⁻ _, 1 ∂μ.variation) * eLpNorm P p ν :=
        eLpNorm_lintegral_mul_le_of_eLpNorm_le aemeasurable_const hK hp htrans
    _ ≤ C * eLpNorm P p ν := by
        rw [lintegral_one]
        gcongr

section Phases

variable [NormedAddCommGroup X] [NormedSpace ℂ X] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {r : κ → Ω → Circle}

/-- For a right-invariant probability measure, the `Lᵖ` norm of a phase sum is the iterated
`Lᵖ` norm of the corresponding character-phase sum, first over the group and then over the
phases. -/
private theorem eLpNorm_sum_phase_smul_eq {φ : ι → C(G, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) {k : κ → ι} (hΛ : ∀ i, k i ∈ Λ)
    (hφ : ∀ i s t, φ (k i) (s + t) = φ (k i) s * φ (k i) t) (hr : IndependentPhases μ r)
    (ν : Measure G) [IsProbabilityMeasure ν] (x : κ → X) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ =
      eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, (φ (k i) t * r i ω) • x i) p ν) p μ := by
  have := hr.independent.isProbabilityMeasure
  have hrm := hr.measurable
  rw [← hr.eLpNorm_prod_sum_mul_smul_eq (σ := ν) (fun i ↦ (φ (k i)).continuous.measurable)
      (fun i ↦ h.norm_apply_eq_one (hΛ i) (hφ i)) x p,
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      (f := fun z : G × Ω ↦ ∑ i, (φ (k i) z.1 * r i z.2) • x i) (by fun_prop)]

omit [AddGroup G] [CompactSpace G] in
/-- The iterated norm in `TauCeti.eLpNorm_sum_phase_smul_eq` is measurable in the phases. -/
private theorem aestronglyMeasurable_eLpNorm_sum_mul_smul (φ : κ → C(G, ℂ))
    (hr : IndependentPhases μ r) (ν : Measure G) [SFinite ν] (x : κ → X) (p : ℝ≥0∞) :
    AEStronglyMeasurable (fun ω ↦ eLpNorm (fun t ↦ ∑ i, (φ i t * r i ω) • x i) p ν) μ := by
  have := hr.independent.isProbabilityMeasure
  have hrm := hr.measurable
  exact AEStronglyMeasurable.eLpNorm_prod_left
    (f := fun z : G × Ω ↦ ∑ i, (φ i z.1 * r i z.2) • x i) (μ := ν) (by fun_prop)

/-- **Pisier's comparison, phase side.** If the continuous characters `φ_{kᵢ}` of a compact
group are distinct members of a family with Sidon bound `C`, the `Lᵖ` norm, `1 ≤ p ≤ ∞`, of a
sum with independent phases `rᵢ` is at most `C` times the `Lᵖ` norm over the group of the
character sum with the same coefficients, for any right-invariant probability measure. -/
theorem FamilySidonBound.eLpNorm_sum_phase_smul_le [T2Space G] [MeasurableAdd G]
    {φ : ι → C(G, ℂ)} {Λ : Set ι} {C : ℝ≥0} (h : FamilySidonBound φ Λ C) {k : κ → ι}
    (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ)
    (hφ : ∀ i s t, φ (k i) (s + t) = φ (k i) s * φ (k i) t) (hr : IndependentPhases μ r)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] (x : κ → X) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ ≤
      C * eLpNorm (fun t ↦ ∑ i, φ (k i) t • x i) p ν := by
  have := hr.independent.isProbabilityMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_sum_phase_smul_eq h hΛ hφ hr ν x p]
  -- For each fixed tuple of phases, apply the multiplier theorem.
  calc _ ≤ eLpNorm (fun _ : Ω ↦ C * eLpNorm (fun t ↦ ∑ i, φ (k i) t • x i) p ν) p μ := by
        refine eLpNorm_mono_eNorm
          (aestronglyMeasurable_eLpNorm_sum_mul_smul (fun i ↦ φ (k i)) hr ν x p) fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self]
        have hω := h.eLpNorm_sum_mul_smul_le hk hΛ hφ (ν := ν) (c := fun i ↦ (r i ω : ℂ))
          (by simp) x hp
        convert hω using 3 with t
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    _ = _ := by
        simp only [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
          ENNReal.one_rpow, mul_one, eNorm_eq_self]

/-- **Pisier's comparison, character side.** If the continuous characters `φ_{kᵢ}` of a compact
group are distinct members of a family with Sidon bound `C`, the `Lᵖ` norm, `1 ≤ p ≤ ∞`, over
the group of a character sum is at most `C` times the `Lᵖ` norm of the sum with independent
phases `rᵢ` and the same coefficients, for any right-invariant probability measure. -/
theorem FamilySidonBound.eLpNorm_sum_character_smul_le [T2Space G] [MeasurableAdd G]
    {φ : ι → C(G, ℂ)} {Λ : Set ι} {C : ℝ≥0} (h : FamilySidonBound φ Λ C) {k : κ → ι}
    (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ)
    (hφ : ∀ i s t, φ (k i) (s + t) = φ (k i) s * φ (k i) t) (hr : IndependentPhases μ r)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] (x : κ → X) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ∑ i, φ (k i) t • x i) p ν ≤
      C * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  have := hr.independent.isProbabilityMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_sum_phase_smul_eq h hΛ hφ hr ν x p, ← eLpNorm_const_mul_ennreal
    (aestronglyMeasurable_eLpNorm_sum_mul_smul (fun i ↦ φ (k i)) hr ν x p)]
  -- For each fixed tuple of phases, apply the multiplier theorem to the conjugate phases.
  calc _ = eLpNorm (fun _ : Ω ↦ eLpNorm (fun t ↦ ∑ i, φ (k i) t • x i) p ν) p μ := by
        simp only [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
          ENNReal.one_rpow, mul_one, eNorm_eq_self]
    _ ≤ _ := by
        refine eLpNorm_mono_eNorm aestronglyMeasurable_const fun ω ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self]
        have hω := h.eLpNorm_sum_mul_smul_le hk hΛ hφ (ν := ν)
          (c := fun i ↦ (starRingEnd ℂ) (r i ω))
          (by simp) (fun i ↦ (r i ω : ℂ) • x i) hp
        have hconj (i : κ) : (starRingEnd ℂ) (r i ω) * r i ω = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        have hl : (fun t ↦ ∑ i, φ (k i) t • x i) =
            fun t ↦ ∑ i, ((starRingEnd ℂ) (r i ω) * φ (k i) t) • (r i ω : ℂ) • x i :=
          funext fun t ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_smul, mul_right_comm, hconj, one_mul]
        have hr' : (fun t ↦ ∑ i, (φ (k i) t * r i ω) • x i) =
            fun t ↦ ∑ i, φ (k i) t • (r i ω : ℂ) • x i :=
          funext fun t ↦ Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
        rw [hl, hr']
        exact hω

/-- **Pisier's comparison on the circle, phase side.** If `Λ` is a set of integer frequencies
with Sidon bound `C`, then for distinct frequencies `kᵢ ∈ Λ`, vectors `xᵢ` and `1 ≤ p ≤ ∞`, the
`Lᵖ` norm of the sum with independent phases is at most `C` times the `Lᵖ` norm on the circle of
the trigonometric polynomial `t ↦ ∑ e_{kᵢ}(t) xᵢ`, for any right-invariant probability measure
on the period-one circle. -/
theorem SidonBound.eLpNorm_sum_phase_smul_le {Λ : Set ℤ} {C : ℝ≥0} (h : SidonBound Λ C)
    {k : κ → ℤ} (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ) (hr : IndependentPhases μ r)
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (x : κ → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ ≤
      C * eLpNorm (fun t ↦ ∑ i, AddCircle.fourier (k i) t • x i) p ν :=
  FamilySidonBound.eLpNorm_sum_phase_smul_le h hk hΛ
    (fun i ↦ fourier_apply_add (k i)) hr x hp

/-- **Pisier's comparison on the circle, polynomial side.** If `Λ` is a set of integer
frequencies with Sidon bound `C`, then for distinct frequencies `kᵢ ∈ Λ`, vectors `xᵢ` and
`1 ≤ p ≤ ∞`, the `Lᵖ` norm on the circle of the trigonometric polynomial `t ↦ ∑ e_{kᵢ}(t) xᵢ` is
at most `C` times the `Lᵖ` norm of the sum with independent phases, for any right-invariant
probability measure on the period-one circle. -/
theorem SidonBound.eLpNorm_sum_fourier_smul_le {Λ : Set ℤ} {C : ℝ≥0} (h : SidonBound Λ C)
    {k : κ → ℤ} (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ) (hr : IndependentPhases μ r)
    {ν : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (x : κ → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ∑ i, AddCircle.fourier (k i) t • x i) p ν ≤
      C * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ :=
  FamilySidonBound.eLpNorm_sum_character_smul_le h hk hΛ
    (fun i ↦ fourier_apply_add (k i)) hr x hp

end Phases

end TauCeti
