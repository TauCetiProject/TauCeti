/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Lp
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.Normed.Group.Basic

/-!
# The John–Nirenberg inequality on spaces of homogeneous type

Let `(X, μ)` be a pseudometric space equipped with a locally finite, open-positive doubling measure
`μ` with doubling constant `D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a locally
integrable function into a real normed space `F` with bounded mean oscillation `‖f‖_{BMO} ≤ M`.

This file generalizes the John–Nirenberg inequality and the equivalence of `BMOᵖ` seminorms from
Euclidean space to arbitrary spaces of homogeneous type, without requiring a dyadic cube system:

* **Best-constant oscillation equivalence**: on any pseudometric measure space,
  `sup_B inf_a ⨍_B ‖f - a‖ ≤ ‖f‖_{BMO} ≤ 2 sup_B inf_a ⨍_B ‖f - a‖`
  (`TauCeti.iSup_iInf_setLAverage_enorm_sub_le_bmoSeminorm`,
  `TauCeti.bmoSeminorm_le_two_mul_iSup_iInf_setLAverage_enorm_sub`, the latter for complete `F`).
* **Ball-average drift and integrability**: an a.e. strongly measurable function with finite BMO
  seminorm is integrable on every finite-measure ball
  (`TauCeti.integrableOn_ball_of_bmoSeminorm_lt_top`), its averages over nested balls of
  comparable measure differ by a multiple of `‖f‖_{BMO}`
  (`TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le`), and on a doubling space
  `‖f‖_{BMO} = 0` characterizes a.e. constant functions without requiring `ProperSpace X`
  (`TauCeti.bmoSeminorm_eq_zero_iff_of_isDoubling`, for complete `F`).
* **John–Nirenberg inequality on doubling spaces**: with step size
  `α = 2 D³ (1 + D²) M`, for every ball `B = B(x₀, r₀)` and every `N : ℕ`,
  `μ({y ∈ B : N α < ‖f y - f_B‖}) ≤ 2⁻ᴺ μ(B)`
  (`TauCeti.measure_ball_inter_lt_enorm_sub_setAverage_le_inv_two_pow_of_isDoubling`), yielding
  exponential tail decay (`TauCeti.measure_ball_inter_lt_norm_sub_setAverage_le_of_isDoubling`)
  and exponential integrability
  (`TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_isDoubling`).
* **`BMOᵖ` equivalence on doubling spaces**: for every `0 < p`,
  `⨍_B ‖f - f_B‖ ^ p ≤ C(D, p) ‖f‖_{BMO} ^ p`
  (`TauCeti.setLAverage_enorm_sub_setAverage_rpow_le_of_isDoubling`) and
  `‖f‖_{BMOᵖ} ≤ C'(D, p) ‖f‖_{BMO}`
  (`TauCeti.bmoSeminormLp_le_mul_bmoSeminorm_of_isDoubling`). In particular, every `MemBMO`
  function lies in `Lᵖ(B)` on every ball for every `p < ∞`
  (`TauCeti.MemBMO.memLp_restrict_ball_of_isDoubling`).

The proof of the geometric decay estimate iterates a Vitali `4B` covering on balls: for almost
every point `y ∈ B` where `‖f y - f_B‖ > (N + 1) α`, Lebesgue differentiation on doubling spaces
yields a maximal scale `r_y < r₀ / 3` at which `⨍_{B(y, r_y)} ‖f - f_B‖ > α` while
`⨍_{B(y, 4 r_y)} ‖f - f_B‖ ≤ α`. Selecting pairwise disjoint balls `B(yᵢ, rᵢ)` whose quadruples
cover the superlevel set reduces level `N + 1` to level `N` on each `B(yᵢ, 4 rᵢ)` while halving
the measure.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section BestConstant

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X}

/-- The supremum over balls of the best-constant mean deviation is at most the BMO seminorm. -/
theorem iSup_iInf_setLAverage_enorm_sub_le_bmoSeminorm (f : X → F) (μ : Measure X) :
    (⨆ (c : X) (r : ℝ), ⨅ a : F, ⨍⁻ x in ball c r, ‖f x - a‖ₑ ∂μ) ≤ bmoSeminorm f μ :=
  iSup₂_le fun c r ↦ (iInf_le _ (⨍ y in ball c r, f y ∂μ)).trans
    (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r)

/-- For a function integrable on every ball, the BMO seminorm is at most twice the supremum over
balls of the best-constant mean deviation. -/
theorem bmoSeminorm_le_two_mul_iSup_iInf_setLAverage_enorm_sub [CompleteSpace F] {f : X → F}
    (hf : ∀ (c : X) (r : ℝ), IntegrableOn f (ball c r) μ) :
    bmoSeminorm f μ ≤ 2 * ⨆ (c : X) (r : ℝ), ⨅ a : F, ⨍⁻ x in ball c r, ‖f x - a‖ₑ ∂μ := by
  refine bmoSeminorm_le fun c r ↦ ?_
  calc ⨍⁻ x in ball c r, ‖f x - ⨍ y in ball c r, f y ∂μ‖ₑ ∂μ
      ≤ ⨅ a : F, 2 * ⨍⁻ x in ball c r, ‖f x - a‖ₑ ∂μ :=
        le_iInf fun a ↦ setLAverage_enorm_sub_setAverage_le (hf c r) a
    _ = 2 * ⨅ a : F, ⨍⁻ x in ball c r, ‖f x - a‖ₑ ∂μ :=
        (ENNReal.mul_iInf (by norm_num)).symm
    _ ≤ 2 * ⨆ (c : X) (r : ℝ), ⨅ a : F, ⨍⁻ x in ball c r, ‖f x - a‖ₑ ∂μ := by
        gcongr
        exact le_iSup₂_of_le c r le_rfl

/-- An a.e. strongly measurable function with finite BMO seminorm is integrable on every
finite-measure ball. -/
theorem integrableOn_ball_of_bmoSeminorm_lt_top {f : X → F}
    (hf : AEStronglyMeasurable f μ) (hM : bmoSeminorm f μ < ∞) {c : X} {r : ℝ}
    (hB : μ (ball c r) ≠ ∞) : IntegrableOn f (ball c r) μ := by
  set a := ⨍ y in ball c r, f y ∂μ
  have hosc : ∫⁻ x in ball c r, ‖f x - a‖ₑ ∂μ < ∞ := by
    rw [← measure_mul_setLAverage _ hB]
    exact ENNReal.mul_lt_top hB.lt_top
      ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r).trans_lt hM)
  have hsub : IntegrableOn (fun x ↦ f x - a) (ball c r) μ :=
    ⟨hf.restrict.sub aestronglyMeasurable_const, hosc⟩
  have hconst : IntegrableOn (fun _ ↦ a) (ball c r) μ := integrableOn_const hB
  convert hsub.add hconst using 1
  ext x
  simp

omit [PseudoMetricSpace X] in
/-- The deviation of the average `⨍_s f` from a constant `a` is bounded by the mean deviation
`⨍⁻_s ‖f - a‖ₑ`. -/
theorem enorm_setAverage_sub_le_setLAverage_enorm_sub [CompleteSpace F] {f : X → F} {s : Set X}
    (hf : IntegrableOn f s μ) (h0 : μ s ≠ 0) (hfin : μ s ≠ ∞) (a : F) :
    ‖(⨍ z in s, f z ∂μ) - a‖ₑ ≤ ⨍⁻ z in s, ‖f z - a‖ₑ ∂μ := by
  have havg : (⨍ z in s, f z ∂μ) - a = ⨍ z in s, (f z - a) ∂μ := by
    rw [setAverage_eq, setAverage_eq, integral_sub hf (integrableOn_const hfin),
      setIntegral_const, smul_sub, smul_smul, Measure.real,
      inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩), one_smul]
  rw [havg, setAverage_eq, setLAverage_eq, eNorm_smul, ENNReal.div_eq_inv_mul]
  have hreal : ‖(μ.real s)⁻¹‖ₑ = (μ s)⁻¹ := by
    rw [Measure.real, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hfin), ENNReal.ofReal_toReal hfin]
  rw [hreal]
  exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _

omit [PseudoMetricSpace X] [NormedSpace ℝ F] in
/-- Triangle inequality for mean deviations on a finite-measure set: changing the reference
constant from `a` to `b` adds at most `‖b - a‖ₑ`. -/
theorem setLAverage_enorm_sub_le_add_enorm_sub {f : X → F} {s : Set X} (hfin : μ s ≠ ∞)
    (a b : F) :
    ⨍⁻ z in s, ‖f z - a‖ₑ ∂μ ≤ (⨍⁻ z in s, ‖f z - b‖ₑ ∂μ) + ‖b - a‖ₑ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · have hnull : μ.restrict s = 0 := Measure.restrict_eq_zero.2 h0
    simp [hnull]
  calc ⨍⁻ z in s, ‖f z - a‖ₑ ∂μ
      ≤ ⨍⁻ z in s, (‖f z - b‖ₑ + ‖b - a‖ₑ) ∂μ := by
        rw [setLAverage_eq, setLAverage_eq]
        gcongr with z
        exact eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ = (⨍⁻ z in s, ‖f z - b‖ₑ ∂μ) + ‖b - a‖ₑ := by
        rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
          setLIntegral_const, ENNReal.add_div, ENNReal.mul_div_cancel_right h0 hfin]

/-- If `B(x, s) ⊆ B(y, r)` with `μ(B(y, r)) ≤ C μ(B(x, s))` and `μ(B(y, r)) < ∞`, then the
averages of `f` over the two balls differ by at most `C ‖f‖_{BMO}`. -/
theorem enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le [CompleteSpace F]
    {f : X → F} {x y : X} {s r : ℝ} {C : ℝ≥0∞} (hf : IntegrableOn f (ball x s) μ)
    (hsub : ball x s ⊆ ball y r) (hμr : μ (ball y r) ≠ ∞)
    (hC : μ (ball y r) ≤ C * μ (ball x s)) :
    ‖(⨍ z in ball x s, f z ∂μ) - ⨍ z in ball y r, f z ∂μ‖ₑ ≤ C * bmoSeminorm f μ := by
  rcases eq_or_ne (μ (ball x s)) 0 with h0 | h0
  · have hr0 : μ (ball y r) = 0 := nonpos_iff_eq_zero.1 (hC.trans (by simp [h0]))
    simp [setAverage_eq, h0, hr0]
  have hμs : μ (ball x s) ≠ ∞ := ne_top_of_le_ne_top hμr (measure_mono hsub)
  set a := ⨍ z in ball y r, f z ∂μ
  calc ‖(⨍ z in ball x s, f z ∂μ) - a‖ₑ
      ≤ ⨍⁻ z in ball x s, ‖f z - a‖ₑ ∂μ :=
        enorm_setAverage_sub_le_setLAverage_enorm_sub hf h0 hμs a
    _ ≤ C * ⨍⁻ z in ball y r, ‖f z - a‖ₑ ∂μ := by
        simpa only [ENNReal.rpow_one] using
          rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun z ↦ ‖f z - a‖ₑ)
            zero_le_one hsub hμr hC
    _ ≤ C * bmoSeminorm f μ :=
        mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y r) C

end BestConstant

section Doubling

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X} {D : ℝ≥0}

/-- On a locally finite doubling space, the averages of `f` over concentric balls
`B(c, 2ᵏ r)` and `B(c, r)` differ by at most `k D ‖f‖_{BMO}`. -/
theorem enorm_setAverage_ball_two_pow_mul_sub_le [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) (c : X) {r : ℝ}
    (hr : 0 < r) : ∀ k : ℕ,
    ‖(⨍ z in ball c (2 ^ k * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ ≤
      k * D * bmoSeminorm f μ
  | 0 => by simp
  | k + 1 => by
      rcases eq_or_ne (bmoSeminorm f μ) ∞ with htop | htop
      · rcases eq_or_ne D 0 with rfl | hD0
        · have h0 : ∀ s, μ (ball c s) = 0 := fun s ↦ by
            have := hD.measure_ball_two_mul_le c (s / 2)
            rw [mul_div_cancel₀ s two_ne_zero, ENNReal.coe_zero, zero_mul,
              nonpos_iff_eq_zero] at this
            exact this
          simp [setAverage_eq, h0]
        · rw [htop, ENNReal.mul_top (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
            (ENNReal.coe_ne_zero.2 hD0))]
          exact le_top
      have hstep : ‖(⨍ z in ball c (2 ^ (k + 1) * r), f z ∂μ) -
          ⨍ z in ball c (2 ^ k * r), f z ∂μ‖ₑ ≤ D * bmoSeminorm f μ := by
        rw [eNorm_sub_rev]
        have hsub : ball c (2 ^ k * r) ⊆ ball c (2 ^ (k + 1) * r) :=
          ball_subset_ball (by rw [pow_succ', mul_assoc]; linarith [mul_pos (pow_pos two_pos k) hr])
        have hμ : μ (ball c (2 ^ (k + 1) * r)) ≤ D * μ (ball c (2 ^ k * r)) := by
          rw [pow_succ', mul_assoc]
          exact hD.measure_ball_two_mul_le c (2 ^ k * r)
        exact enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le
          (integrableOn_ball_of_bmoSeminorm_lt_top hf htop.lt_top (hD.measure_ball_ne_top _ _))
          hsub (hD.measure_ball_ne_top _ _) hμ
      calc ‖(⨍ z in ball c (2 ^ (k + 1) * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ
          ≤ ‖(⨍ z in ball c (2 ^ (k + 1) * r), f z ∂μ) - ⨍ z in ball c (2 ^ k * r), f z ∂μ‖ₑ +
              ‖(⨍ z in ball c (2 ^ k * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ :=
            eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
        _ ≤ D * bmoSeminorm f μ + k * D * bmoSeminorm f μ :=
            add_le_add hstep (enorm_setAverage_ball_two_pow_mul_sub_le hD hf c hr k)
        _ = (k + 1 : ℕ) * D * bmoSeminorm f μ := by push_cast; ring

/-- On a locally finite, open-positive doubling space, an a.e. strongly measurable function has
zero BMO seminorm if and only if it is almost everywhere constant. -/
theorem bmoSeminorm_eq_zero_iff_of_isDoubling [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F}
    (hf : AEStronglyMeasurable f μ) :
    bmoSeminorm f μ = 0 ↔ ∃ c : F, f =ᵐ[μ] fun _ ↦ c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [bmoSeminorm_congr_ae hc, bmoSeminorm_const]⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, Eventually.of_forall fun x ↦ (IsEmpty.false x).elim⟩
  set c := ⨍ y in ball x₀ 1, f y ∂μ
  refine ⟨c, ?_⟩
  have hball (k : ℕ) : ∀ᵐ x ∂μ.restrict (ball x₀ (2 ^ k * 1)), f x = c := by
    have havg : ⨍ y in ball x₀ (2 ^ k * 1), f y ∂μ = c := by
      have h := enorm_setAverage_ball_two_pow_mul_sub_le hD hf x₀ one_pos k
      rw [h0, mul_zero, nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at h
      simpa using h
    rw [← havg]
    exact ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero hf.restrict
      (hD.measure_ball_ne_top _ _)
      (nonpos_iff_eq_zero.1 ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ _).trans
        h0.le))
  have huniv : (⋃ k : ℕ, ball x₀ (2 ^ k * 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball, mem_univ, iff_true, mul_one]
    exact pow_unbounded_of_one_lt (dist x x₀) one_lt_two
  rw [← Measure.restrict_univ (μ := μ), ← huniv]
  exact (ae_restrict_iUnion_iff _ _).2 hball

/-! ### John–Nirenberg geometric decay on doubling spaces -/

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Lebesgue differentiation on open balls of a doubling space: for a.e. `y`,
`⨍⁻_{B(y, r)} ‖f - f y‖ₑ → 0` as `r → 0⁺`. -/
theorem ae_tendsto_setLAverage_ball_enorm_sub [BorelSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ y ∂μ, Tendsto (fun r : ℝ ↦ ⨍⁻ z in ball y r, ‖f z - f y‖ₑ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_isDoubling hD
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf 1] with y hy
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ z in closedBall y r, ‖f z - f y‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
    hy (fun _ ↦ y) id tendsto_id (eventually_nhdsWithin_of_forall fun r hr ↦ by
      simp [mem_closedBall, hr.le])
  obtain ⟨s, hs, hfs⟩ := hf y
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  have hDlim : Tendsto (fun r : ℝ ↦ (D : ℝ≥0∞) *
      ENNReal.ofReal (⨍ z in closedBall y r, ‖f z - f y‖ ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 0).comp hlim) (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε] with r (hr : 0 < r) hrε
  have hμc : μ (closedBall y r) ≠ ∞ :=
    ne_top_of_le_ne_top (hD.measure_ball_ne_top y (2 * r))
      (measure_mono (closedBall_subset_ball (by linarith)))
  have hμle : μ (closedBall y r) ≤ D * μ (ball y r) :=
    (measure_mono (closedBall_subset_ball (by linarith))).trans (hD.measure_ball_two_mul_le y r)
  -- Compare the open-ball average to the closed-ball average via doubling.
  have h1 : ⨍⁻ z in ball y r, ‖f z - f y‖ₑ ∂μ ≤
      D * ⨍⁻ z in closedBall y r, ‖f z - f y‖ₑ ∂μ := by
    simpa only [ENNReal.rpow_one] using
      rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun z ↦ ‖f z - f y‖ₑ)
        zero_le_one ball_subset_closedBall hμc hμle
  refine h1.trans (mul_le_mul_right ?_ _)
  have hint : IntegrableOn (fun z ↦ ‖f z - f y‖) (closedBall y r) μ :=
    ((hfs.mono_set ((closedBall_subset_ball hrε.2).trans hεs)).sub
      (integrableOn_const hμc)).norm
  have hpos : μ (closedBall y r) ≠ 0 :=
    ((isOpen_ball.measure_pos μ ⟨y, mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  rw [setAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, smul_eq_mul, Measure.real,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos hμc), ENNReal.ofReal_toReal hμc]
  gcongr
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simp_rw [ofReal_norm]
  exact le_rfl

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- For a locally integrable function on a doubling space, for almost every `y`, any strict lower
bound on `‖f y - a‖ₑ` is exceeded by `⨍⁻_{B(y, r)} ‖f - a‖ₑ` on some ball of radius in
`(0, 2 r₀]`. -/
theorem ae_forall_lt_exists_ball_lt_setLAverage [BorelSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ)
    (a : F) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ᵐ y ∂μ, ∀ t : ℝ≥0∞, t < ‖f y - a‖ₑ →
      ∃ r ∈ Ioc 0 (2 * r₀), t < ⨍⁻ z in ball y r, ‖f z - a‖ₑ ∂μ := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  filter_upwards [ae_tendsto_setLAverage_ball_enorm_sub hD hf] with y hlim_ball t ht
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 2 * r₀ :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * r₀)) fun _ hr ↦ hr.2.le
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍⁻ z in ball y r, ‖f z - f y‖ₑ ∂μ < ‖f y - a‖ₑ - t :=
    hlim_ball.eventually (gt_mem_nhds (tsub_pos_of_lt ht))
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 2 * r₀ ∧ t < ⨍⁻ z in ball y r, ‖f z - a‖ₑ ∂μ := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with r hr1 hr2 (hr0 : 0 < r)
    refine ⟨hr1, ?_⟩
    by_contra! hle
    have hpos : μ (ball y r) ≠ 0 := (isOpen_ball.measure_pos μ ⟨y, mem_ball_self hr0⟩).ne'
    have hfin : μ (ball y r) ≠ ∞ := hD.measure_ball_ne_top y r
    have htri : ‖f y - a‖ₑ ≤ (⨍⁻ z in ball y r, ‖f z - a‖ₑ ∂μ) +
        ⨍⁻ z in ball y r, ‖f z - f y‖ₑ ∂μ := by
      calc ‖f y - a‖ₑ = ⨍⁻ _ in ball y r, ‖f y - a‖ₑ ∂μ := (setLAverage_const hpos hfin _).symm
        _ ≤ ⨍⁻ z in ball y r, (‖f z - a‖ₑ + ‖f z - f y‖ₑ) ∂μ := by
            rw [setLAverage_eq, setLAverage_eq]
            gcongr with z
            rw [eNorm_sub_rev (f z) (f y), add_comm]
            exact eNorm_sub_le_eNorm_sub_add_eNorm_sub (f y) (f z) a
        _ = (⨍⁻ z in ball y r, ‖f z - a‖ₑ ∂μ) + ⨍⁻ z in ball y r, ‖f z - f y‖ₑ ∂μ := by
            have hma : AEMeasurable (fun z ↦ ‖f z - a‖ₑ) (μ.restrict (ball y r)) :=
              (hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).eNorm
            rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hma,
              ENNReal.add_div]
    have hlt : ‖f y - a‖ₑ < ‖f y - a‖ₑ :=
      (htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (lt_top_of_lt ht).ne hle)
        hle hr2)).trans_eq (add_tsub_cancel_of_le ht.le)
    exact lt_irrefl _ hlt
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r, ⟨hr0, hr1⟩, hr2⟩

/-- On a doubling space, for `y ∈ B(x₀, r₀)` and `r₀ / 3 ≤ r ≤ 2 r₀`, the mean deviation of `f`
from `f_{B(x₀, r₀)}` on `B(y, r)` is at most `D³ (1 + D²) M`. -/
theorem setLAverage_enorm_sub_setAverage_le_of_radius_ge [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) {x₀ y : X} {r₀ r : ℝ} (hy : y ∈ ball x₀ r₀)
    (hr1 : r₀ / 3 ≤ r) (hr2 : r ≤ 2 * r₀) :
    ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by
  set B₀ := ball x₀ r₀
  set B₂ := ball y (2 * r₀)
  set c₀ := ⨍ w in B₀, f w ∂μ
  set c₂ := ⨍ w in B₂, f w ∂μ
  -- First compare `B₀` with `B₂ = B(y, 2 r₀)` using `B₀ ⊆ B₂ ⊆ B(x₀, 4 r₀)`.
  have hsub₀₂ : B₀ ⊆ B₂ := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z x₀ y, dist_comm x₀ y]
  have hsub₂₄ : B₂ ⊆ ball x₀ (2 ^ 2 * r₀) := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x₀]
  have hμ₀₂ : μ B₂ ≤ (D : ℝ≥0∞) ^ 2 * μ B₀ :=
    (measure_mono hsub₂₄).trans (hD.measure_ball_two_pow_mul_le x₀ r₀ 2)
  have hdrift : ‖c₂ - c₀‖ₑ ≤ (D : ℝ≥0∞) ^ 2 * M := by
    rw [eNorm_sub_rev]
    exact (enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le
      (integrableOn_ball_of_bmoSeminorm_lt_top hf (hfM.trans_lt ENNReal.coe_lt_top)
        (hD.measure_ball_ne_top _ _)) hsub₀₂ (hD.measure_ball_ne_top _ _) hμ₀₂).trans
      (mul_le_mul_right hfM _)
  have hB₂ : ⨍⁻ z in B₂, ‖f z - c₀‖ₑ ∂μ ≤ (1 + (D : ℝ≥0∞) ^ 2) * M := by
    calc ⨍⁻ z in B₂, ‖f z - c₀‖ₑ ∂μ
        ≤ (⨍⁻ z in B₂, ‖f z - c₂‖ₑ ∂μ) + ‖c₂ - c₀‖ₑ :=
          setLAverage_enorm_sub_le_add_enorm_sub (hD.measure_ball_ne_top _ _) c₀ c₂
      _ ≤ M + (D : ℝ≥0∞) ^ 2 * M :=
          add_le_add ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y _).trans hfM) hdrift
      _ = (1 + (D : ℝ≥0∞) ^ 2) * M := by ring
  -- Pass from `B₂` down to `B(y, r)` since `2 r₀ ≤ 8 r`.
  have hμr : μ B₂ ≤ (D : ℝ≥0∞) ^ 3 * μ (ball y r) :=
    (measure_mono (ball_subset_ball (by linarith))).trans (hD.measure_ball_two_pow_mul_le y r 3)
  calc ⨍⁻ z in ball y r, ‖f z - c₀‖ₑ ∂μ
      ≤ (D : ℝ≥0∞) ^ 3 * ⨍⁻ z in B₂, ‖f z - c₀‖ₑ ∂μ := by
        simpa only [ENNReal.rpow_one] using
          rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun z ↦ ‖f z - c₀‖ₑ)
            zero_le_one (ball_subset_ball hr2) (hD.measure_ball_ne_top _ _) hμr
    _ ≤ (D : ℝ≥0∞) ^ 3 * ((1 + (D : ℝ≥0∞) ^ 2) * M) := mul_le_mul_right hB₂ _
    _ = (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by ring

/-- At a point `y ∈ B(x₀, r₀)` where `⨍⁻_{B(y, r)} ‖f - c₀‖ₑ > β` for some `r ∈ (0, 2 r₀]`,
there is a maximal scale `r ∈ (0, r₀ / 3)` where the average exceeds `β` while on `B(y, 4 r)`
it is at most `β`. -/
private theorem exists_maximal_radius_of_isDoubling [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) (hD1 : (1 : ℝ≥0) ≤ D) (hM0 : M ≠ 0) {x₀ y : X} {r₀ : ℝ}
    (hy : y ∈ ball x₀ r₀)
    (hSne : {r ∈ Ioc 0 (2 * r₀) |
      (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M) <
        ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ / 3 ∧
      2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M <
        ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ∧
      ⨍⁻ z in ball y (4 * r), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
        2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by
  set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
  set β : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M
  set S := {r ∈ Ioc 0 (2 * r₀) | β < ⨍⁻ z in ball y r, ‖f z - c₀‖ₑ ∂μ}
  have hSub : ∀ r ∈ S, r < r₀ / 3 := fun r hr ↦ by
    by_contra! hge
    have hle := setLAverage_enorm_sub_setAverage_le_of_radius_ge hD hf hfM hy hge hr.1.2
    have hDpos : (0 : ℝ≥0∞) < D := ENNReal.coe_pos.2 (zero_lt_one.trans_le hD1)
    have hMpos : (0 : ℝ≥0∞) < M := ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0)
    have hpos : (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hDpos.ne')
        (by simp)) hMpos.ne'
    have hlt : (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M < β := by
      calc (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M
          = ((D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M) * 1 := (mul_one _).symm
        _ < ((D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M) * 2 :=
            ENNReal.mul_lt_mul_right hpos (by finiteness) (by norm_num)
        _ = β := by simp [β]; ring
    exact (hr.2.trans_le hle).not_ge hlt.le
  have hSbdd : BddAbove S := ⟨r₀ / 3, fun r hr ↦ (hSub r hr).le⟩
  have hρpos : 0 < sSup S := by
    obtain ⟨r, hr⟩ := hSne
    exact hr.1.1.trans_le (le_csSup hSbdd hr)
  obtain ⟨r, hrS, hrr⟩ := exists_lt_of_lt_csSup hSne (half_lt_self hρpos)
  refine ⟨r, hrS.1.1, hSub r hrS, hrS.2, ?_⟩
  by_contra! hgt
  have h4le : 4 * r ≤ sSup S :=
    le_csSup hSbdd ⟨⟨by linarith [hrS.1.1], by linarith [hSub r hrS]⟩, hgt⟩
  linarith

/-- On `B(x₀, 2 r₀)`, the mean deviation of `f` from `f_{B(x₀, r₀)}` is at most `(1 + D) M`. -/
private theorem setLAverage_enorm_sub_setAverage_ball_two_mul_le_of_isDoubling
    [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) (x₀ : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (1 + (D : ℝ≥0∞)) * M := by
  set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
  set c₁ := ⨍ w in ball x₀ (2 * r₀), f w ∂μ
  have hdrift : ‖c₁ - c₀‖ₑ ≤ (D : ℝ≥0∞) * M := by
    rw [eNorm_sub_rev]
    exact (enorm_setAverage_ball_sub_setAverage_ball_le_of_measure_le
      (integrableOn_ball_of_bmoSeminorm_lt_top hf (hfM.trans_lt ENNReal.coe_lt_top)
        (hD.measure_ball_ne_top _ _)) (ball_subset_ball (by linarith))
      (hD.measure_ball_ne_top _ _) (hD.measure_ball_two_mul_le x₀ r₀)).trans
      (mul_le_mul_right hfM _)
  calc ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ
      ≤ (⨍⁻ z in ball x₀ (2 * r₀), ‖f z - c₁‖ₑ ∂μ) + ‖c₁ - c₀‖ₑ :=
        setLAverage_enorm_sub_le_add_enorm_sub (hD.measure_ball_ne_top _ _) c₀ c₁
    _ ≤ M + (D : ℝ≥0∞) * M :=
        add_le_add ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ _).trans hfM) hdrift
    _ = (1 + (D : ℝ≥0∞)) * M := by ring

/-- Vitali `4B` covering of a set `E' ⊆ B(x₀, r₀)` with assigned radii `rfun : X → ℝ` in
`(0, r₀ / 3)`, together with the total measure bound on the selected pairwise disjoint balls. -/
private theorem exists_vitali_balls_sum_le [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0} (hfM : bmoSeminorm f μ ≤ M) {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀) {E' : Set X}
    (hE'B : E' ⊆ ball x₀ r₀) {rfun : X → ℝ} {β : ℝ≥0∞} (hβ0 : β ≠ 0)
    (hpos : ∀ y ∈ E', 0 < rfun y) (hlt : ∀ y ∈ E', rfun y < r₀ / 3)
    (hgt : ∀ y ∈ E', β < ⨍⁻ z in ball y (rfun y), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ) :
    ∃ u ⊆ E', u.Countable ∧ E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) ∧
      β * ∑' y : u, μ (ball (y : X) (rfun y)) ≤
        (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by
  set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
  have hne : ∀ y ∈ E', (ball y (rfun y)).Nonempty := fun y hy ↦ ⟨y, mem_ball_self (hpos y hy)⟩
  obtain ⟨u, huE', hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun y ↦ ball y (rfun y)) E' rfun (3 / 2) (by norm_num)
    (fun y hy ↦ (hpos y hy).le) (r₀ / 3) (fun y hy ↦ (hlt y hy).le) hne
  have hE'sub : E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) := fun x hx ↦ by
    obtain ⟨y, hy, ⟨w, hw1, hw2⟩, hδ⟩ := hcov x hx
    refine mem_biUnion hy (mem_ball.2 ?_)
    simp only [mem_ball] at hw1 hw2
    have hry : 0 < rfun y := hpos y (huE' hy)
    linarith [dist_triangle x w y, dist_comm x w]
  -- Bound `β * ∑' y : u, μ (ball y (rfun y))` by the integral of `‖f - c₀‖ₑ` over `B(x₀, 2 r₀)`.
  have hsum : β * ∑' y : u, μ (ball (y : X) (rfun y)) ≤
      (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun s ↦ ?_
    rw [Finset.mul_sum]
    have hsub2 (y : u) : ball (y : X) (rfun y) ⊆ ball x₀ (2 * r₀) := fun z hz ↦ by
      have hyB : (y : X) ∈ ball x₀ r₀ := hE'B (huE' y.property)
      have hylt : rfun y < r₀ / 3 := hlt y (huE' y.property)
      rw [mem_ball] at hyB hz ⊢
      linarith [dist_triangle z y x₀]
    calc ∑ y ∈ s, β * μ (ball (y : X) (rfun y))
        ≤ ∑ y ∈ s, ∫⁻ z in ball (y : X) (rfun y), ‖f z - c₀‖ₑ ∂μ :=
          Finset.sum_le_sum fun y _ ↦
            mul_measure_le_setLIntegral_of_le_setLAverage (hgt y (huE' y.property)).le
      _ = ∫⁻ z in ⋃ y ∈ s, ball (y : X) (rfun y), ‖f z - c₀‖ₑ ∂μ :=
          (lintegral_biUnion_finset (t := fun y : u ↦ ball (y : X) (rfun y))
            (fun a _ b _ hab ↦ hdisj a.property b.property (Subtype.coe_injective.ne hab))
            (fun _ _ ↦ measurableSet_ball) _).symm
      _ ≤ ∫⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ :=
          lintegral_mono_set (iUnion₂_subset fun y _ ↦ hsub2 y)
      _ = μ (ball x₀ (2 * r₀)) * ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ :=
          (measure_mul_setLAverage _ (hD.measure_ball_ne_top _ _)).symm
      _ ≤ (D * μ (ball x₀ r₀)) * ((1 + (D : ℝ≥0∞)) * M) :=
          mul_le_mul' (hD.measure_ball_two_mul_le x₀ r₀)
            (setLAverage_enorm_sub_setAverage_ball_two_mul_le_of_isDoubling hD hf hfM x₀ hr₀)
      _ = (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by ring
  have hu_cnt : u.Countable := by
    have hfin : ∑' y : u, μ (ball (y : X) (rfun y)) ≠ ∞ := fun htop ↦ by
      have hle := hsum; rw [htop, ENNReal.mul_top hβ0] at hle
      exact (ENNReal.mul_ne_top (by finiteness) (hD.measure_ball_ne_top x₀ r₀)) (top_unique hle)
    have hc := Summable.countable_support_ennreal hfin
    rw [Function.support_eq_univ fun y : u ↦
      (isOpen_ball.measure_pos μ (hne y (huE' y.property))).ne'] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  exact ⟨u, huE', hu_cnt, hE'sub, hsum⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- A doubling measure that is positive on some ball has doubling constant `D ≥ 1`. -/
private theorem one_le_of_isDoubling_of_measure_ball_ne_zero [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {x₀ : X} {r₀ : ℝ} (hB0 : μ (ball x₀ r₀) ≠ 0) : (1 : ℝ≥0) ≤ D := by
  have hr₀ : 0 < r₀ := by
    by_contra! hle
    exact hB0 (by simp [ball_eq_empty.2 hle])
  by_contra! hlt
  have h1 : μ (ball x₀ r₀) ≤ μ (ball x₀ r₀) * D :=
    (measure_mono (ball_subset_ball (by linarith))).trans
      ((hD.measure_ball_two_mul_le x₀ r₀).trans_eq (mul_comm _ _))
  have h2 : μ (ball x₀ r₀) * (D : ℝ≥0∞) < μ (ball x₀ r₀) * 1 :=
    ENNReal.mul_lt_mul_right hB0 (hD.measure_ball_ne_top x₀ r₀) (ENNReal.coe_lt_one_iff.2 hlt)
  rw [mul_one] at h2
  exact (h1.trans_lt h2).false

/-- Single-ball step in the John–Nirenberg induction: on `B4 = B(y, 4 r)` where
`⨍⁻_{B4} ‖f - c₀‖ₑ ≤ β`, level `(N + 1) β` relative to `c₀` reduces to level `N β` relative to
`f_{B4}`. -/
private theorem measure_inter_ball_four_mul_le_of_ih [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ)
    {M : ℝ≥0} (hfM : bmoSeminorm f μ ≤ M) {N : ℕ} {x₀ y : X} {r₀ r : ℝ} (hr : 0 < r)
    {E' : Set X}
    (hE' : ∀ z ∈ E', (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * ((N + 1 : ℕ) : ℝ≥0∞) * M <
      ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ)
    (h4le : ⨍⁻ z in ball y (4 * r), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M)
    (hIH : μ {z ∈ ball y (4 * r) |
      (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M <
        ‖f z - ⨍ w in ball y (4 * r), f w ∂μ‖ₑ} ≤ 2⁻¹ ^ N * μ (ball y (4 * r))) :
    μ (E' ∩ ball y (4 * r)) ≤ 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * μ (ball y r) := by
  set K : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)
  set β : ℝ≥0∞ := K * M
  set B4 := ball y (4 * r)
  set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
  set c4 := ⨍ w in B4, f w ∂μ
  have hβtop : β ≠ ∞ := ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top
  have hpos4 : μ B4 ≠ 0 := (isOpen_ball.measure_pos μ ⟨y, mem_ball_self (by linarith)⟩).ne'
  have hdrift4 : ‖c4 - c₀‖ₑ ≤ β :=
    (enorm_setAverage_sub_le_setLAverage_enorm_sub
      (integrableOn_ball_of_bmoSeminorm_lt_top hf (hfM.trans_lt ENNReal.coe_lt_top)
        (hD.measure_ball_ne_top _ _)) hpos4 (hD.measure_ball_ne_top _ _) c₀).trans h4le
  have hsubE' : E' ∩ B4 ⊆ {z ∈ B4 | K * (N : ℝ≥0∞) * M < ‖f z - c4‖ₑ} := by
    rintro z ⟨hzE', hzB4⟩
    refine ⟨hzB4, (ENNReal.add_lt_add_iff_right hβtop).1 (lt_of_lt_of_le (b := ‖f z - c₀‖ₑ) ?_ ?_)⟩
    · convert hE' z hzE' using 1; simp [β]; ring
    · exact (eNorm_sub_le_eNorm_sub_add_eNorm_sub (f z) c4 c₀).trans (add_le_add_right hdrift4 _)
  calc μ (E' ∩ B4) ≤ μ {z ∈ B4 | K * (N : ℝ≥0∞) * M < ‖f z - c4‖ₑ} := measure_mono hsubE'
    _ ≤ 2⁻¹ ^ N * μ B4 := hIH
    _ ≤ 2⁻¹ ^ N * ((D : ℝ≥0∞) ^ 2 * μ (ball y r)) := by
        gcongr
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        simpa [B4, h4eq] using hD.measure_ball_two_pow_mul_le y r 2
    _ = 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * μ (ball y r) := by ring

omit [CompleteSpace F] in
/-- When `bmoSeminorm f μ = 0`, the set of points in a finite-measure ball where `f` deviates
strictly from its ball average is null. -/
private theorem measure_ball_inter_lt_enorm_sub_eq_zero_of_bmoSeminorm_eq_zero
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F}
    (hf : AEStronglyMeasurable f μ) (h0 : bmoSeminorm f μ = 0) (x₀ : X) (r₀ : ℝ) {t : ℝ≥0∞} :
    μ {y ∈ ball x₀ r₀ | t < ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖ₑ} = 0 := by
  have hae := ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero hf.restrict
    (hD.measure_ball_ne_top _ _)
    (nonpos_iff_eq_zero.1 ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ r₀).trans h0.le))
  rw [← Set.inter_eq_left.2 (sep_subset (ball x₀ r₀) _),
    ← Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae)
  intro heq
  simp only [mem_ofPred_eq, heq, sub_self, eNorm_zero] at hy
  exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ t)) hy.2

/-- Algebraic cancellation for the John–Nirenberg induction step. -/
private theorem johnNirenberg_inductive_cancel {D M : ℝ≥0} (hD1 : 1 ≤ D) (hM0 : M ≠ 0)
    (N : ℕ) {μE μB₀ S : ℝ≥0∞}
    (hμE : μE ≤ 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * S)
    (hsum : 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M * S ≤
      (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μB₀) :
    μE ≤ 2⁻¹ ^ (N + 1) * μB₀ := by
  set K : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)
  set β : ℝ≥0∞ := K * M
  have hβ0 : β ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 3 (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hD1).ne')))
    (by simp)) (ENNReal.coe_ne_zero.2 hM0)
  have hβtop : β ≠ ∞ := ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top
  have hDsq : (1 : ℝ≥0∞) + D ≤ 1 + (D : ℝ≥0∞) ^ 2 := by
    gcongr; rw [sq]; simpa using mul_le_mul_right (ENNReal.one_le_coe_iff.2 hD1) (D : ℝ≥0∞)
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero (by simp)
  refine (ENNReal.mul_le_mul_iff_right hβ0 hβtop).1 ?_
  calc β * μE
      ≤ β * (2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * S) := mul_le_mul_right hμE β
    _ = 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * (β * S) := by ring
    _ ≤ 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * ((D : ℝ≥0∞) * (1 + (D : ℝ≥0∞) ^ 2) * M * μB₀) :=
        (mul_le_mul_right hsum _).trans (by gcongr)
    _ = (2 * 2⁻¹) * ((D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M * (2⁻¹ ^ N * μB₀)) := by
        rw [h2, one_mul]; ring
    _ = β * (2⁻¹ ^ (N + 1) * μB₀) := by rw [pow_succ']; simp [β, K]; ring

/-- **Geometric decay of superlevel sets on doubling spaces.** With step size
`α = 2 D³ (1 + D²) M`, for every ball `B(x₀, r₀)` and every `N : ℕ`,
`μ({y ∈ B(x₀, r₀) : N α < ‖f y - f_{B(x₀, r₀)}‖}) ≤ 2⁻ᴺ μ(B(x₀, r₀))`. -/
theorem measure_ball_inter_lt_enorm_sub_setAverage_le_inv_two_pow_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) :
    ∀ (N : ℕ) (x₀ : X) (r₀ : ℝ),
      μ {y ∈ ball x₀ r₀ |
          (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M <
            ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖ₑ} ≤
        2⁻¹ ^ N * μ (ball x₀ r₀)
  | 0, x₀, r₀ => by
      simpa using measure_mono (sep_subset (ball x₀ r₀) _)
  | N + 1, x₀, r₀ => by
      classical
      have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
      set K : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)
      set β : ℝ≥0∞ := K * M
      set B₀ := ball x₀ r₀
      set c₀ := ⨍ z in B₀, f z ∂μ
      set E := {y ∈ B₀ | K * ((N + 1 : ℕ) : ℝ≥0∞) * M < ‖f y - c₀‖ₑ}
      rcases eq_or_ne (μ B₀) 0 with hB0 | hB0
      · exact (measure_mono (sep_subset B₀ _)).trans (by simp [hB0])
      have hr₀ : 0 < r₀ := by by_contra! hle; exact hB0 (by simp [B₀, ball_eq_empty.2 hle])
      have hD1 : (1 : ℝ≥0) ≤ D := one_le_of_isDoubling_of_measure_ball_ne_zero hD hB0
      rcases eq_or_ne M 0 with rfl | hM0
      · rw [measure_ball_inter_lt_enorm_sub_eq_zero_of_bmoSeminorm_eq_zero hD
          hf.aestronglyMeasurable (nonpos_iff_eq_zero.1 (by simpa using hfM)) x₀ r₀]
        exact zero_le
      have hβ0 : β ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (pow_ne_zero 3 (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hD1).ne'))) (by simp))
        (ENNReal.coe_ne_zero.2 hM0)
      -- Restrict to the a.e. subset `E'` where Lebesgue differentiation on open balls holds.
      have hae := ae_forall_lt_exists_ball_lt_setLAverage hD hf c₀ hr₀
      set E' := {y ∈ E | ∀ t : ℝ≥0∞, t < ‖f y - c₀‖ₑ →
        ∃ r ∈ Ioc 0 (2 * r₀), t < ⨍⁻ z in ball y r, ‖f z - c₀‖ₑ ∂μ}
      have hμEE' : μ E = μ E' := measure_congr (ae_eq_set.2
        ⟨measure_mono_null (by intro y hy h; exact hy.2 ⟨hy.1, h⟩) (ae_iff.1 hae),
          by rw [Set.sdiff_eq_empty.2 (sep_subset E _)]; simp⟩)
      -- Assign a maximal radius to each `y ∈ E'` and extract a Vitali `4B` covering `u`.
      have hex (y : E') := exists_maximal_radius_of_isDoubling hD hf.aestronglyMeasurable hfM
        hD1 hM0 y.property.1.1 (y.property.2 β (lt_of_le_of_lt (by
          have h1 : (1 : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos N
          simpa [β] using mul_le_mul_left (mul_le_mul_right h1 K) (M : ℝ≥0∞)) y.property.1.2))
      choose rad hrad_pos hrad_lt hrad_gt hrad_4le using hex
      set rfun : X → ℝ := fun y ↦ if h : y ∈ E' then rad ⟨y, h⟩ else 0
      have hrfun {y : X} (hy : y ∈ E') : rfun y = rad ⟨y, hy⟩ := by simp [rfun, hy]
      obtain ⟨u, huE', hu_cnt, hE'sub, hsum⟩ := exists_vitali_balls_sum_le hD
        hf.aestronglyMeasurable hfM hr₀ ((sep_subset E _).trans (sep_subset B₀ _)) hβ0
        (fun y hy ↦ hrfun hy ▸ hrad_pos ⟨y, hy⟩) (fun y hy ↦ hrfun hy ▸ hrad_lt ⟨y, hy⟩)
        (fun y hy ↦ hrfun hy ▸ hrad_gt ⟨y, hy⟩)
      -- Sum the induction hypothesis over `u`, multiply by `β`, apply `hsum`, and cancel `β`.
      have hE'step (y : u) : μ (E' ∩ ball (y : X) (4 * rfun y)) ≤
          2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * μ (ball (y : X) (rfun y)) :=
        measure_inter_ball_four_mul_le_of_ih hD hf.aestronglyMeasurable hfM
          (hrfun (huE' y.property) ▸ hrad_pos ⟨y, huE' y.property⟩) (fun z hz ↦ hz.1.2)
          (hrfun (huE' y.property) ▸ hrad_4le ⟨y, huE' y.property⟩)
          (measure_ball_inter_lt_enorm_sub_setAverage_le_inv_two_pow_of_isDoubling
            hD hf hfM N y (4 * rfun y))
      have hμE_le : μ E ≤ 2⁻¹ ^ N * (D : ℝ≥0∞) ^ 2 * ∑' y : u, μ (ball (y : X) (rfun y)) := by
        rw [hμEE', ← ENNReal.tsum_mul_left]
        refine (measure_mono fun x hx ↦ ?_).trans
          ((measure_biUnion_le μ hu_cnt (fun y ↦ E' ∩ ball y (4 * rfun y))).trans
            (tsum_le_tsum hE'step))
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hE'sub hx)
        exact mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩
      exact johnNirenberg_inductive_cancel hD1 hM0 N hμE_le hsum

/-! ### Exponential decay, exponential integrability, and `BMOᵖ` equivalence -/

/-- Helper converting `K * N * M` in `ℝ≥0∞` to `ENNReal.ofReal (N * a)`. -/
private theorem two_mul_pow_three_mul_natCast_mul_eq_ofReal (D M : ℝ≥0) (N : ℕ) :
    (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M =
      ENNReal.ofReal ((N : ℝ) * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M)) := by
  have h1 : (0 : ℝ) ≤ 2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (D : ℝ) ^ 3 := by positivity
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow D.coe_nonneg,
    ENNReal.ofReal_add zero_le_one (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 2),
    ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  ring

/-- Comparing `2⁻¹ ^ ⌊s / a⌋₊` with `2 * exp (-(log 2 * s / a))` for `s > 0` and `a > 0`. -/
private theorem inv_two_pow_floor_le_two_mul_exp (s a : ℝ) :
    (2⁻¹ : ℝ≥0∞) ^ ⌊s / a⌋₊ ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) := by
  set N : ℕ := ⌊s / a⌋₊
  have hpow : (2⁻¹ : ℝ≥0∞) ^ N = ENNReal.ofReal (Real.exp (-(N : ℝ) * Real.log 2)) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos,
      ENNReal.ofReal_inv_of_pos (pow_pos two_pos N), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  rw [hpow]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlt : s / a - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (s / a)]
  calc Real.exp (-(N : ℝ) * Real.log 2)
      ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_lt_mul_of_pos_left hlt (Real.log_pos one_lt_two)
        rw [mul_div_assoc]
        nlinarith
    _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]

/-- **The John–Nirenberg inequality on a space of homogeneous type.** For a locally finite,
open-positive doubling measure `μ` with doubling constant `D` and a locally integrable function
`f : X → F` with `bmoSeminorm f μ ≤ M`, on every ball `B = B(x₀, r₀)` and for every `s : ℝ`,

`μ({y ∈ B : s < ‖f y - f_B‖}) ≤ 2 exp (-(log 2) s / (2 D³ (1 + D²) M)) μ(B)`. -/
theorem measure_ball_inter_lt_norm_sub_setAverage_le_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) (x₀ : X) (r₀ s : ℝ) :
    μ {y ∈ ball x₀ r₀ | s < ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s /
        (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M)))) * μ (ball x₀ r₀) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  set a : ℝ := 2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M
  -- Handle `s ≤ 0`, `M = 0`, and null balls directly.
  rcases le_or_gt s 0 with hs | hs
  · refine (measure_mono (sep_subset (ball x₀ r₀) _)).trans ?_
    have hexp : 1 ≤ Real.exp (-(Real.log 2 * s / a)) :=
      Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg one_le_two) hs) (by positivity)))
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / a))) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa using mul_le_mul_left h1 (μ (ball x₀ r₀))
  rcases eq_or_ne M 0 with rfl | hM0
  · have hsub0 : {y ∈ ball x₀ r₀ | s < ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖} ⊆
        {y ∈ ball x₀ r₀ | ENNReal.ofReal s < ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖ₑ} :=
      fun y hy ↦ ⟨hy.1, by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hy.2)).2 hy.2⟩
    refine (measure_mono hsub0).trans ?_
    rw [measure_ball_inter_lt_enorm_sub_eq_zero_of_bmoSeminorm_eq_zero hD
      hf.aestronglyMeasurable (nonpos_iff_eq_zero.1 (by simpa using hfM)) x₀ r₀]
    exact zero_le
  rcases eq_or_ne (μ (ball x₀ r₀)) 0 with hB0 | hB0
  · exact (measure_mono (sep_subset (ball x₀ r₀) _)).trans (by simp [hB0])
  have hD1 : (1 : ℝ≥0) ≤ D := one_le_of_isDoubling_of_measure_ball_ne_zero hD hB0
  have hD0 : 0 < (D : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hD1)
  -- Apply geometric decay at `N = ⌊s / a⌋₊`.
  have ha : 0 < a :=
    mul_pos (mul_pos (mul_pos two_pos (pow_pos hD0 3)) (by positivity))
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0))
  set N : ℕ := ⌊s / a⌋₊
  have hNa : (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M ≤ ENNReal.ofReal s := by
    rw [two_mul_pow_three_mul_natCast_mul_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hs.le ha.le)))
  have hsub : {y ∈ ball x₀ r₀ | s < ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖} ⊆
      {y ∈ ball x₀ r₀ | (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M <
        ‖f y - ⨍ z in ball x₀ r₀, f z ∂μ‖ₑ} := fun y hy ↦
    ⟨hy.1, hNa.trans_lt (by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hy.2)).2 hy.2)⟩
  refine (measure_mono hsub).trans
    ((measure_ball_inter_lt_enorm_sub_setAverage_le_inv_two_pow_of_isDoubling
      hD hf hfM N x₀ r₀).trans ?_)
  exact mul_le_mul_left (inv_two_pow_floor_le_two_mul_exp s a) _

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Pointwise bound `exp (σ ‖v‖) ≤ 1 + ∑' N, 1_{K N M < ‖v‖ₑ} exp (σ a)^(N + 1)`. -/
private theorem ofReal_exp_mul_norm_le_one_add_tsum_doubling (σ : ℝ) (D M : ℝ≥0) (v : F) :
    ENNReal.ofReal (Real.exp (σ * ‖v‖)) ≤ 1 + ∑' N : ℕ,
      if (2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)) * (N : ℝ≥0∞) * M < ‖v‖ₑ
      then ENNReal.ofReal (Real.exp (σ * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M))) ^ (N + 1)
      else 0 := by
  set K : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)
  set a : ℝ := 2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M
  rcases le_or_gt (σ * ‖v‖) 0 with hσy | hσy
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 hσy)).trans le_self_add
  obtain ⟨hσ, hy⟩ := (pos_and_pos_or_neg_and_neg_of_mul_pos hσy).resolve_right
    fun h ↦ (norm_nonneg _).not_gt h.2
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hKM0 : K * M = 0 := by
      have h1 := two_mul_pow_three_mul_natCast_mul_eq_ofReal D M 1
      simp only [Nat.cast_one, mul_one, one_mul] at h1
      have h1' : K * M = ENNReal.ofReal a := h1
      rw [h1', ha0, ENNReal.ofReal_zero]
    have hv : 0 < ‖v‖ₑ := eNorm_pos.2 (norm_pos_iff.1 hy)
    have hif : ∀ N : ℕ, K * (N : ℝ≥0∞) * M < ‖v‖ₑ := fun N ↦ by
      rw [mul_right_comm, hKM0, zero_mul]; exact hv
    simp only [hif, ↓reduceIte, ha0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_pow,
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, add_top]
    exact le_top
  have ha : 0 < a := lt_of_le_of_ne (by positivity) (Ne.symm ha0)
  set N := ⌈‖v‖ / a⌉₊ - 1
  have hN1 : ((N + 1 : ℕ) : ℝ) = ⌈‖v‖ / a⌉₊ := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hy ha)).ne')]
  have hN : K * (N : ℝ≥0∞) * M < ‖v‖ₑ := by
    rw [two_mul_pow_three_mul_natCast_mul_eq_ofReal, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hy]
    have := Nat.ceil_lt_add_one (div_pos hy ha).le
    rw [← hN1, Nat.cast_add_one] at this
    exact (lt_div_iff₀ ha).1 (by linarith)
  refine le_add_left (le_trans ?_ (_root_.le_tsum _ N))
  simp only [hN, ↓reduceIte]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← mul_assoc, mul_comm _ σ, mul_assoc, hN1]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).1 (Nat.le_ceil _)) hσ.le).trans_eq (by ring)

/-- **Exponential integrability on a space of homogeneous type.** If `bmoSeminorm f μ ≤ M` and
`ρ = exp (σ * 2 D³ (1 + D²) M) < 2`, then on every ball `B = B(x₀, r₀)`,
`∫_B exp (σ ‖f - f_B‖) ≤ (1 + 2 ρ / (2 - ρ)) μ(B)`. -/
theorem setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {M : ℝ≥0}
    (hfM : bmoSeminorm f μ ≤ M) {σ : ℝ}
    (hρ : Real.exp (σ * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M)) < 2) (x₀ : X) (r₀ : ℝ) :
    ∫⁻ x in ball x₀ r₀,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M)) /
        (2 - Real.exp (σ * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M)))) * μ (ball x₀ r₀) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  set B := ball x₀ r₀
  set c := ⨍ y in B, f y ∂μ
  set K : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2)
  set ρ := Real.exp (σ * (2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2) * M))
  set r := ENNReal.ofReal ρ
  set T : ℕ → Set X := fun N ↦ {x | K * (N : ℝ≥0∞) * M < ‖f x - c‖ₑ}
  have hT (N : ℕ) : NullMeasurableSet (T N) (μ.restrict B) :=
    nullMeasurableSet_lt aemeasurable_const
      (hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).eNorm
  have hpt (x : X) : ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ≤
      1 + ∑' N : ℕ, (T N).indicator (fun _ ↦ r ^ (N + 1)) x := by
    simp only [indicator_apply, T, mem_ofPred_eq]
    exact ofReal_exp_mul_norm_le_one_add_tsum_doubling σ D M (f x - c)
  have hμT (N : ℕ) : μ.restrict B (T N) ≤ 2⁻¹ ^ N * μ B := by
    rw [Measure.restrict_apply' measurableSet_ball]
    have hsub : T N ∩ B ⊆ {y ∈ B | K * (N : ℝ≥0∞) * M < ‖f y - c‖ₑ} := fun x hx ↦ ⟨hx.2, hx.1⟩
    exact (measure_mono hsub).trans
      (measure_ball_inter_lt_enorm_sub_setAverage_le_inv_two_pow_of_isDoubling hD hf hfM N x₀ r₀)
  have hconst : 1 + r * (1 - r * 2⁻¹)⁻¹ = ENNReal.ofReal (1 + 2 * ρ / (2 - ρ)) := by
    have hρ0 : 0 < ρ := Real.exp_pos _
    have h2 : 0 < 1 - ρ / 2 := by linarith
    have hdiv : 2 * ρ / (2 - ρ) = ρ * (1 - ρ / 2)⁻¹ := by field_simp
    rw [hdiv, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hρ0.le, ENNReal.ofReal_inv_of_pos h2,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul, mul_comm (2⁻¹ : ℝ≥0∞)]
  -- Integrate the pointwise geometric bound and sum the resulting geometric series.
  calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ
      ≤ ∫⁻ x in B, (1 + ∑' N : ℕ, (T N).indicator (fun _ ↦ r ^ (N + 1)) x) ∂μ :=
        lintegral_mono hpt
    _ = μ B + ∑' N : ℕ, r ^ (N + 1) * μ.restrict B (T N) := by
        rw [lintegral_add_left measurable_const,
          lintegral_tsum fun N ↦ aemeasurable_const.indicator₀ (hT N), setLIntegral_one]
        congr 1
        exact tsum_congr fun N ↦ lintegral_indicator_const₀ (hT N) _
    _ ≤ μ B + ∑' N : ℕ, r ^ (N + 1) * (2⁻¹ ^ N * μ B) := by gcongr with N; exact hμT N
    _ = (1 + r * (1 - r * 2⁻¹)⁻¹) * μ B := by
        simp_rw [← mul_assoc, ENNReal.tsum_mul_right, pow_succ', mul_assoc, ← mul_pow,
          ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ring
    _ = _ := by rw [hconst]

/-- Fixed-bound `Lᵖ` John–Nirenberg estimate on a doubling space for `bmoSeminorm f μ ≤ M` with
`0 < M` and `0 < D`. -/
private theorem setLAverage_enorm_sub_setAverage_rpow_le_of_bmoSeminorm_le_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {M : ℝ≥0}
    (hDpos : 0 < (D : ℝ)) (hM0 : 0 < M) (hfM : bmoSeminorm f μ ≤ M) {p : ℝ} (hp : 0 < p)
    (x₀ : X) (r₀ : ℝ) :
    ⨍⁻ x in ball x₀ r₀, ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (7 * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p) *
        (M : ℝ≥0∞) ^ p := by
  set K0 : ℝ := 2 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)
  set σ : ℝ := Real.log 2 / (2 * (K0 * M))
  have hK0 : 0 < K0 := by positivity
  have hMpos : 0 < (M : ℝ) := NNReal.coe_pos.2 hM0
  have hσ : 0 < σ := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hσa : σ * (K0 * M) = Real.log 2 / 2 := by simp only [σ]; field_simp [hK0.ne', hMpos.ne']
  have hsq : Real.exp (σ * (K0 * M)) ^ 2 = 2 := by
    have h2log : (2 : ℕ) * (Real.log 2 / 2) = Real.log 2 := by push_cast; ring
    rw [hσa, ← Real.exp_natCast_mul, h2log, Real.exp_log two_pos]
  have hρ : Real.exp (σ * (K0 * M)) < 2 := by nlinarith [Real.exp_pos (σ * (K0 * M))]
  have hcoeff : 1 + 2 * Real.exp (σ * (K0 * M)) / (2 - Real.exp (σ * (K0 * M))) ≤ 7 := by
    have he : Real.exp (σ * (K0 * M)) ≤ 3 / 2 := by nlinarith [Real.exp_pos (σ * (K0 * M))]
    have hden : 0 < 2 - Real.exp (σ * (K0 * M)) := by linarith
    have hfrac : 2 * Real.exp (σ * (K0 * M)) / (2 - Real.exp (σ * (K0 * M))) ≤ 6 :=
      (div_le_iff₀ hden).2 (by linarith)
    linarith
  -- Choose `σ = log 2 / (2 K0 M)` so `exp (σ K0 M) = √2 ≤ 3/2` and the factor is at most `7`.
  have hexp :=
    (setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_isDoubling hD hf hfM hρ x₀ r₀).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _)
  set c := ⨍ y in ball x₀ r₀, f y ∂μ
  set A : ℝ := (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p
  have hA : 0 ≤ A := by have := Real.log_pos one_lt_two; positivity
  -- Bound `‖f x - c‖ ^ p` pointwise by `(p / σ)^p exp (σ ‖f x - c‖)`.
  have hpt (x : X) : ‖f x - c‖ₑ ^ p ≤
      ENNReal.ofReal (A * (M : ℝ) ^ p) * ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖f x - c‖ hp.le hσ.ne'
    rw [abs_norm, abs_of_pos hσ] at h
    have hpσ : p / σ = (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) * M := by
      simp only [σ, K0]; field_simp [(Real.log_pos one_lt_two).ne']; ring
    rwa [hpσ, Real.mul_rpow (by have := Real.log_pos one_lt_two; positivity) M.coe_nonneg] at h
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in ball x₀ r₀, ‖f x - c‖ₑ ^ p ∂μ
      ≤ ∫⁻ x in ball x₀ r₀,
          ENNReal.ofReal (A * (M : ℝ) ^ p) * ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ :=
        lintegral_mono hpt
    _ ≤ ENNReal.ofReal (A * (M : ℝ) ^ p) * (ENNReal.ofReal 7 * μ (ball x₀ r₀)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    _ = ENNReal.ofReal (7 * A) * (M : ℝ≥0∞) ^ p * μ (ball x₀ r₀) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 7), ENNReal.ofReal_mul hA,
          ← ENNReal.ofReal_rpow_of_nonneg M.coe_nonneg hp.le, ENNReal.ofReal_coe_nnreal]
        ring

/-- **The John–Nirenberg inequality in `Lᵖ` form on a space of homogeneous type.** For every
`0 < p`, on a doubling space with constant `D`, for every locally integrable `f` and every ball
`B = B(x₀, r₀)`,
`⨍_B ‖f - f_B‖ ^ p ≤ 7 * (p * 4 D³ (1 + D²) / log 2) ^ p * ‖f‖_{BMO} ^ p`. -/
theorem setLAverage_enorm_sub_setAverage_rpow_le_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {p : ℝ} (hp : 0 < p)
    (x₀ : X) (r₀ : ℝ) :
    ⨍⁻ x in ball x₀ r₀, ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (7 * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p) *
        bmoSeminorm f μ ^ p := by
  rcases eq_or_ne (μ (ball x₀ r₀)) 0 with hB0 | hB0
  · have hnull : μ.restrict (ball x₀ r₀) = 0 := Measure.restrict_eq_zero.2 hB0
    simp [hnull]
  have hDpos : 0 < (D : ℝ) :=
    by exact_mod_cast (zero_lt_one.trans_le (one_le_of_isDoubling_of_measure_ball_ne_zero hD hB0))
  set C : ℝ := 7 * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p
  have hCpos : 0 < C := by have := Real.log_pos one_lt_two; positivity
  rcases eq_or_ne (bmoSeminorm f μ) ∞ with htop | htop
  · rw [htop, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  set m := (bmoSeminorm f μ).toNNReal
  have hm : bmoSeminorm f μ = m := (ENNReal.coe_toNNReal htop).symm
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ ENNReal.ofReal C * ((m + ε : ℝ≥0) : ℝ≥0∞) ^ p) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal C * (m : ℝ≥0∞) ^ p)) := by
    have hc : Continuous fun ε : ℝ≥0 ↦ ((m + ε : ℝ≥0) : ℝ≥0∞) ^ p :=
      ENNReal.continuous_rpow_const.comp
        (ENNReal.continuous_coe.comp (continuous_const.add continuous_id))
    have h := hc.tendsto 0
    rw [add_zero] at h
    exact (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)).mono_left nhdsWithin_le_nhds
  rw [hm]
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
    setLAverage_enorm_sub_setAverage_rpow_le_of_bmoSeminorm_le_of_isDoubling hD hf hDpos
      (add_pos_of_nonneg_of_pos zero_le hε) ?_ hp x₀ r₀)
  rw [hm]
  exact_mod_cast le_self_add

/-- **`BMOᵖ` equivalence on a space of homogeneous type.** For every `0 < p`, on a doubling space
with constant `D`, the `BMOᵖ` seminorm is controlled by a constant multiple of the `BMO`
seminorm. -/
theorem bmoSeminormLp_le_mul_bmoSeminorm_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : LocallyIntegrable f μ) {p : ℝ} (hp : 0 < p) :
    bmoSeminormLp f p μ ≤
      ENNReal.ofReal ((7 : ℝ) ^ p⁻¹ * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2)) *
        bmoSeminorm f μ := by
  refine bmoSeminormLp_le fun x₀ r₀ ↦ ?_
  have h := setLAverage_enorm_sub_setAverage_rpow_le_of_isDoubling hD hf hp x₀ r₀
  calc (⨍⁻ x in ball x₀ r₀, ‖f x - ⨍ y in ball x₀ r₀, f y ∂μ‖ₑ ^ p ∂μ) ^ p⁻¹
      ≤ (ENNReal.ofReal (7 * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p) *
          bmoSeminorm f μ ^ p) ^ p⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hp.le)
    _ = ENNReal.ofReal (7 * (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2) ^ p) ^ p⁻¹ *
          (bmoSeminorm f μ ^ p) ^ p⁻¹ := ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le)
    _ = ENNReal.ofReal ((7 : ℝ) ^ p⁻¹ *
          (p * (4 * (D : ℝ) ^ 3 * (1 + (D : ℝ) ^ 2)) / Real.log 2)) * bmoSeminorm f μ := by
        have _ := Real.log_pos one_lt_two
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hp.le),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- **Functions of bounded mean oscillation on a doubling space are locally in every `Lᵖ`
(`p < ∞`).** -/
theorem MemBMO.memLp_restrict_ball_of_isDoubling
    [BorelSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F} (hf : MemBMO f μ) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (x₀ : X) (r₀ : ℝ) :
    MemLp f p (μ.restrict (ball x₀ r₀)) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have hfm : AEStronglyMeasurable f (μ.restrict (ball x₀ r₀)) :=
    hf.locallyIntegrable.aestronglyMeasurable.restrict
  have hB : μ (ball x₀ r₀) ≠ ∞ := hD.measure_ball_ne_top x₀ r₀
  rcases eq_or_ne p 0 with rfl | hp0
  · refine memLp_zero_iff.2 ⟨hfm, (measure_mono (Set.subset_univ _)).trans_lt ?_⟩
    rw [Measure.restrict_apply_univ]
    exact hB.lt_top
  have : IsFiniteMeasure (μ.restrict (ball x₀ r₀)) := isFiniteMeasure_restrict.2 hB
  set c := ⨍ y in ball x₀ r₀, f y ∂μ
  have hsub : MemLp (fun x ↦ f x - c) p (μ.restrict (ball x₀ r₀)) := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp
      (hfm.sub aestronglyMeasurable_const)).2 ?_
    rw [← measure_mul_setLAverage _ hB]
    exact ENNReal.mul_lt_top hB.lt_top
      ((setLAverage_enorm_sub_setAverage_rpow_le_of_isDoubling hD hf.locallyIntegrable
        (ENNReal.toReal_pos hp0 hp) x₀ r₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hf.bmoSeminorm_ne_top)))
  convert hsub.add (memLp_const c) using 1
  ext x
  simp

end Doubling

end TauCeti
