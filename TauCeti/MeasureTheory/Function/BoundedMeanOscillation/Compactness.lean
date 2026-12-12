/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.BallCutoff

/-!
# Compactness of families with a common VMO modulus

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let `F`
be a finite-dimensional real normed space. A family of functions `E → F` which is bounded in
`L¹_loc` and whose VMO moduli are all bounded by one function `η` with `η(r) → 0` as `r → 0⁺` is
relatively compact in `L¹_loc`: its restrictions to every compact set `K` form a totally bounded
subset of `L¹(K)` (`TauCeti.totallyBounded_of_setLIntegral_le_of_vmoModulus_le`), and every
sequence in it has a subsequence converging in `L¹_loc` to a function whose VMO modulus is again
bounded by `η` (`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_vmoModulus_le`). For a
uniformly bounded sequence, `‖uₙ‖ ≤ Λ`, the limit is bounded by `Λ` and has vanishing mean
oscillation (`TauCeti.exists_memVMO_and_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le`). A
further subsequence converges almost everywhere, and a constraint `uₙ x ∈ S x` at every point, by
closed sets `S x`, passes to a representative of the limit
(`TauCeti.exists_memVMO_and_forall_mem_and_subseq_tendsto_ae`).

This is the compactness of coefficient fields behind estimates for elliptic equations that depend
on the coefficients only through their ellipticity, their bound and their VMO modulus: such an
estimate is proved by contradiction along a sequence of coefficient fields, and the fields with a
common bound and a common VMO modulus converge, along a subsequence, in `L¹_loc` to a field of
vanishing mean oscillation with the same bound.

## The argument

The VMO modulus controls translations (`TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_vmoModulus`):
for `‖h‖ ≤ t`,

`∫_{B(c, r)} ‖f (x + h) - f x‖ ≤ 4ⁿ⁺¹ η_f(2t) μ(B(c, r + 3t))`,

where `n` is the dimension of `E`. Averaging the triangle inequality
`‖f (x + h) - f x‖ ≤ ‖f (x + h) - f w‖ + ‖f x - f w‖` over `w ∈ B(x, t)` reduces this to the
integrals of `‖f y - f w‖` over pairs of points at distance at most `2t`, which
`TauCeti.lintegral_lintegral_closedBall_enorm_sub_le` bounds by the VMO modulus. A cutoff equal to
one on a ball containing `K` then turns the family into one supported in a fixed bounded set,
bounded in `L¹`, whose translations are uniformly small in `L¹`, and the Fréchet–Kolmogorov
criterion (`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`) applies.
A diagonal argument (`TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure`) gives the
convergent subsequence. The mean oscillation of a function on a ball is continuous for
convergence in `L¹` of that ball, which passes the bound by `η` to the limit.

## References

* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 4.26 (the Fréchet–Kolmogorov theorem).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set Module
open scoped ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-! ### The translation estimate -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- Averaging `‖f (x + h) - f x‖ ≤ ‖f (x + h) - f w‖ + ‖f x - f w‖` over `w ∈ B(x, t)`, for
`‖h‖ ≤ t`. -/
private theorem measure_ball_mul_enorm_comp_add_sub_le (hf : StronglyMeasurable f) {t : ℝ}
    {h : E} (hh : ‖h‖ ≤ t) (x : E) :
    μ (ball (0 : E) t) * ‖f (x + h) - f x‖ₑ ≤
      ∫⁻ w in closedBall (x + h) (2 * t), ‖f (x + h) - f w‖ₑ ∂μ +
        ∫⁻ w in closedBall x t, ‖f x - f w‖ₑ ∂μ := by
  calc μ (ball (0 : E) t) * ‖f (x + h) - f x‖ₑ = ∫⁻ _ in ball x t, ‖f (x + h) - f x‖ₑ ∂μ := by
        rw [setLIntegral_const, Measure.addHaar_ball_center μ x t, mul_comm]
    _ ≤ ∫⁻ w in ball x t, (‖f (x + h) - f w‖ₑ + ‖f x - f w‖ₑ) ∂μ := by
        refine lintegral_mono fun w => ?_
        rw [← sub_sub_sub_cancel_right (f (x + h)) (f x) (f w)]
        exact eNorm_sub_le
    _ = ∫⁻ w in ball x t, ‖f (x + h) - f w‖ₑ ∂μ + ∫⁻ w in ball x t, ‖f x - f w‖ₑ ∂μ :=
        lintegral_add_right _ (stronglyMeasurable_const.sub hf).eNorm
    _ ≤ _ := by
        refine add_le_add (lintegral_mono_set (ball_subset_closedBall.trans
          (closedBall_subset_closedBall' ?_))) (lintegral_mono_set ball_subset_closedBall)
        simp only [dist_eq_norm, sub_add_cancel_left, norm_neg]
        linarith

/-- The constant of the translation estimate: `2²ⁿ⁺¹ + 2ⁿ⁺¹ ≤ 4ⁿ⁺¹`. -/
private theorem two_pow_add_two_pow_le_four_pow (n : ℕ) :
    (2 : ℝ≥0∞) ^ (2 * n + 1) + 2 ^ (n + 1) ≤ 4 ^ (n + 1) := by
  calc (2 : ℝ≥0∞) ^ (2 * n + 1) + 2 ^ (n + 1) ≤ 2 ^ (2 * n + 1) + 2 ^ (2 * n + 1) := by
        gcongr
        · exact one_le_two
        · omega
    _ = 4 ^ (n + 1) := by
        rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul]
        ring

/-- `TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_vmoModulus` for a strongly measurable `f`. -/
private theorem setLIntegral_enorm_comp_add_sub_le_of_stronglyMeasurable
    (hf : StronglyMeasurable f) {t : ℝ} (ht : 0 < t) {h : E} (hh : ‖h‖ ≤ t) (c : E) (r : ℝ) :
    ∫⁻ x in ball c r, ‖f (x + h) - f x‖ₑ ∂μ ≤
      4 ^ (finrank ℝ E + 1) * vmoModulus f μ (2 * t) * μ (ball c (r + 3 * t)) := by
  set n := finrank ℝ E
  set η₂ := vmoModulus f μ (2 * t)
  set V := μ (ball c (r + 3 * t))
  set ρ := μ (ball (0 : E) t)
  have hρ0 : ρ ≠ 0 := (measure_ball_pos μ _ ht).ne'
  have hρtop : ρ ≠ ∞ := measure_ball_lt_top.ne
  -- The pairs at distance at most `2 t` near `B(c + h, r)`, and at most `t` near `B(c, r)`.
  have hP : ∫⁻ x in ball c r, ∫⁻ w in closedBall (x + h) (2 * t), ‖f (x + h) - f w‖ₑ ∂μ ∂μ ≤
      ρ * (2 ^ (2 * n + 1) * η₂ * V) := by
    -- Translate the variable by `h`, which moves the centre of the ball to `c + h`.
    have hτ := (measurePreserving_add_right μ h).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight h)
      (fun y => ∫⁻ w in closedBall y (2 * t), ‖f y - f w‖ₑ ∂μ) (ball (c + h) r)
    rw [Metric.preimage_add_right_ball, add_sub_cancel_right] at hτ
    rw [hτ]
    refine (lintegral_lintegral_closedBall_enorm_sub_le hf (by positivity) (c + h) r).trans ?_
    rw [Measure.addHaar_ball_two_mul μ (0 : E) t]
    calc 2 ^ (n + 1) * η₂ * (2 ^ n * ρ) * μ (ball (c + h) (r + 2 * t))
        = ρ * (2 ^ (2 * n + 1) * η₂ * μ (ball (c + h) (r + 2 * t))) := by ring
      _ ≤ ρ * (2 ^ (2 * n + 1) * η₂ * V) := by
          gcongr
          refine measure_mono (ball_subset_ball' ?_)
          simp only [dist_eq_norm, add_sub_cancel_left]
          linarith
  have hQ : ∫⁻ x in ball c r, ∫⁻ w in closedBall x t, ‖f x - f w‖ₑ ∂μ ∂μ ≤
      ρ * (2 ^ (n + 1) * η₂ * V) := by
    refine (lintegral_lintegral_closedBall_enorm_sub_le hf ht c r).trans ?_
    calc 2 ^ (n + 1) * vmoModulus f μ t * ρ * μ (ball c (r + t))
        = ρ * (2 ^ (n + 1) * vmoModulus f μ t * μ (ball c (r + t))) := by ring
      _ ≤ ρ * (2 ^ (n + 1) * η₂ * V) := by
          gcongr
          · exact monotone_vmoModulus f μ (by linarith)
          · exact measure_mono (ball_subset_ball (by linarith))
  refine (ENNReal.mul_le_mul_iff_right hρ0 hρtop).1 ?_
  calc ρ * ∫⁻ x in ball c r, ‖f (x + h) - f x‖ₑ ∂μ
      = ∫⁻ x in ball c r, ρ * ‖f (x + h) - f x‖ₑ ∂μ := (lintegral_const_mul' _ _ hρtop).symm
    _ ≤ ∫⁻ x in ball c r, (∫⁻ w in closedBall (x + h) (2 * t), ‖f (x + h) - f w‖ₑ ∂μ +
          ∫⁻ w in closedBall x t, ‖f x - f w‖ₑ ∂μ) ∂μ :=
        lintegral_mono (measure_ball_mul_enorm_comp_add_sub_le hf hh)
    _ = ∫⁻ x in ball c r, ∫⁻ w in closedBall (x + h) (2 * t), ‖f (x + h) - f w‖ₑ ∂μ ∂μ +
          ∫⁻ x in ball c r, ∫⁻ w in closedBall x t, ‖f x - f w‖ₑ ∂μ ∂μ :=
        lintegral_add_right _ (measurable_setLIntegral_closedBall
          ((hf.comp_measurable measurable_fst).sub (hf.comp_measurable measurable_snd)).eNorm t)
    _ ≤ ρ * (2 ^ (2 * n + 1) * η₂ * V) + ρ * (2 ^ (n + 1) * η₂ * V) := add_le_add hP hQ
    _ = ρ * ((2 ^ (2 * n + 1) + 2 ^ (n + 1)) * η₂ * V) := by ring
    _ ≤ ρ * (4 ^ (n + 1) * η₂ * V) := by gcongr; exact two_pow_add_two_pow_le_four_pow n

/-- **The translation estimate.** If `‖h‖ ≤ t`, the integral over a ball `B(c, r)` of the
increment `‖f (x + h) - f x‖` is controlled by the VMO modulus of `f` at scale `2t`:

`∫_{B(c, r)} ‖f (x + h) - f x‖ ≤ 4ⁿ⁺¹ η_f(2t) μ(B(c, r + 3t))`,

where `n` is the dimension of `E`. In particular, the translations of the functions of a family
with a common VMO modulus are uniformly close to the functions in `L¹_loc`. -/
theorem setLIntegral_enorm_comp_add_sub_le_mul_vmoModulus (hf : AEStronglyMeasurable f μ) {t : ℝ}
    (ht : 0 < t) {h : E} (hh : ‖h‖ ≤ t) (c : E) (r : ℝ) :
    ∫⁻ x in ball c r, ‖f (x + h) - f x‖ₑ ∂μ ≤
      4 ^ (finrank ℝ E + 1) * vmoModulus f μ (2 * t) * μ (ball c (r + 3 * t)) := by
  have hcomp : (fun x => f (x + h)) =ᵐ[μ] fun x => hf.mk f (x + h) :=
    (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk
  calc ∫⁻ x in ball c r, ‖f (x + h) - f x‖ₑ ∂μ
      = ∫⁻ x in ball c r, ‖hf.mk f (x + h) - hf.mk f x‖ₑ ∂μ := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hcomp, hf.ae_eq_mk] with x h₁ h₂
        rw [h₁, h₂]
    _ ≤ 4 ^ (finrank ℝ E + 1) * vmoModulus (hf.mk f) μ (2 * t) * μ (ball c (r + 3 * t)) :=
        setLIntegral_enorm_comp_add_sub_le_of_stronglyMeasurable hf.stronglyMeasurable_mk ht hh c
          r
    _ = 4 ^ (finrank ℝ E + 1) * vmoModulus f μ (2 * t) * μ (ball c (r + 3 * t)) := by
        rw [vmoModulus_congr_ae hf.ae_eq_mk]

/-! ### Total boundedness in `L¹(K)` -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff `ballCutoff 0 R` is bounded by the indicator of `closedBall 0 (2 R + 1)`. -/
private theorem nnNorm_ballCutoff_le_indicator {R : ℝ} (hR : 0 < R) (x : E) :
    ‖ballCutoff (0 : E) R x‖₊ ≤ (closedBall (0 : E) (2 * R + 1)).indicator (fun _ => 1) x := by
  by_cases hx : x ∈ closedBall (0 : E) (2 * R + 1)
  · rw [indicator_of_mem hx, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact norm_ballCutoff_le 0 R x
  · rw [mem_closedBall_zero_iff, not_le] at hx
    rw [indicator_of_notMem (by simpa using hx),
      ballCutoff_zero_eq_zero_of_two_mul_le_norm hR (by linarith), nnNorm_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The increment of the cut-off function `χ u`, `χ = ballCutoff 0 R` with `R ≥ 1`, under a
translation by `h`, `‖h‖ < 1`, is bounded by the increment of `u` and by `‖h‖ ‖u‖`, on
`ball 0 (2 R + 1)`, and vanishes off it. -/
private theorem eNorm_ballCutoff_smul_comp_add_sub_le {R : ℝ} (hR : 1 ≤ R) (u : E → F) {h : E}
    (hh : ‖h‖ < 1) (x : E) :
    ‖ballCutoff 0 R (x + h) • u (x + h) - ballCutoff 0 R x • u x‖ₑ ≤
      (ball (0 : E) (2 * R + 1)).indicator (fun y => ‖u (y + h) - u y‖ₑ) x +
        ‖h‖ₑ * (closedBall (0 : E) (2 * R + 1)).indicator (fun y => ‖u y‖ₑ) x := by
  have hR0 : 0 < R := by linarith
  have hnorm : ‖x‖ - ‖h‖ ≤ ‖x + h‖ := by
    simpa using norm_sub_norm_le x (-h)
  by_cases hx : x ∈ ball (0 : E) (2 * R + 1)
  · rw [indicator_of_mem hx, indicator_of_mem (ball_subset_closedBall hx)]
    have hsplit : ballCutoff 0 R (x + h) • u (x + h) - ballCutoff 0 R x • u x =
        ballCutoff 0 R (x + h) • (u (x + h) - u x) +
          (ballCutoff 0 R (x + h) - ballCutoff 0 R x) • u x := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [eNorm_smul]
    · exact mul_le_of_le_one_left' (eNorm_ballCutoff_le_one 0 R _)
    · gcongr
      -- The cutoff is `R⁻¹`-Lipschitz, and `R⁻¹ ≤ 1`.
      have hL := (lipschitzWith_ballCutoff (0 : E) R).dist_le_mul (x + h) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, NNReal.coe_inv, coe_nnNorm,
        Real.norm_of_nonneg hR0.le] at hL
      rw [eNorm_le_iff_norm_le]
      exact hL.trans (mul_le_of_le_one_left (norm_nonneg h) (inv_le_one_of_one_le₀ hR))
  · rw [mem_ball_zero_iff, not_lt] at hx
    rw [ballCutoff_zero_eq_zero_of_two_mul_le_norm hR0 (by linarith),
      ballCutoff_zero_eq_zero_of_two_mul_le_norm hR0 (by linarith), zero_smul, zero_smul,
      sub_zero, eNorm_zero]
    exact bot_le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The `L¹` norm of the increment of the cut-off function `χ u` under a translation by `h`,
`‖h‖ < 1`, is bounded by the `L¹` norm of the increment of `u` on `ball 0 (2 R + 1)` and by `‖h‖`
times the `L¹` norm of `u` on `closedBall 0 (2 R + 1)`. -/
private theorem lintegral_enorm_ballCutoff_smul_comp_add_sub_le {R : ℝ} (hR : 1 ≤ R) {u : E → F}
    (hu : AEStronglyMeasurable u μ) {h : E} (hh : ‖h‖ < 1) :
    ∫⁻ x, ‖ballCutoff 0 R (x + h) • u (x + h) - ballCutoff 0 R x • u x‖ₑ ∂μ ≤
      ∫⁻ x in ball (0 : E) (2 * R + 1), ‖u (x + h) - u x‖ₑ ∂μ +
        ‖h‖ₑ * ∫⁻ x in closedBall (0 : E) (2 * R + 1), ‖u x‖ₑ ∂μ := by
  have hm : AEMeasurable ((ball (0 : E) (2 * R + 1)).indicator fun y => ‖u (y + h) - u y‖ₑ) μ :=
    ((hu.comp_measurePreserving (measurePreserving_add_right μ h)).sub hu).eNorm.indicator
      measurableSet_ball
  refine (lintegral_mono (eNorm_ballCutoff_smul_comp_add_sub_le hR u hh)).trans_eq ?_
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ eNorm_ne_top,
    lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_closedBall]

/-- The uniform translation estimate for the cut-off functions `χ u` of a family bounded in
`L¹_loc` with a common VMO modulus: the hypothesis of the Fréchet--Kolmogorov criterion. -/
private theorem exists_eLpNorm_ballCutoff_smul_comp_add_sub_le {S : Set (E → F)}
    (hmeas : ∀ u ∈ S, AEStronglyMeasurable u μ)
    (hbdd : ∀ L, IsCompact L → ∃ M : ℝ≥0, ∀ u ∈ S, ∫⁻ x in L, ‖u x‖ₑ ∂μ ≤ M)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (hSη : ∀ u ∈ S, ∀ r, vmoModulus u μ r ≤ η r)
    {R : ℝ} (hR : 1 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ {f : Lp F 1 μ | ∃ u ∈ S, f =ᵐ[μ] fun x => ballCutoff 0 R x • u x},
      ∀ h : E, ‖h‖ < δ → eLpNorm (fun x => f (x + h) - f x) 1 μ ≤ ε := by
  obtain ⟨M, hM⟩ := hbdd _ (isCompact_closedBall (0 : E) (2 * R + 1))
  set C := 4 ^ (finrank ℝ E + 1) * μ (ball (0 : E) (2 * R + 4))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    measure_ball_lt_top.ne
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- Choose the scale `s` of the VMO modulus, and then the size of the translations.
  have hlim : Tendsto (fun s => η s * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hη (Or.inr hC)
  obtain ⟨s, hsε, hs⟩ := ((hlim.eventually (gt_mem_nhds hε2)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, hδ, hδε⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (show (M : ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top) hε2.ne'
  refine ⟨min (s / 2) δ, lt_min (half_pos hs.1) (by exact_mod_cast hδ), ?_⟩
  rintro f ⟨u, hu, hf⟩ h hh
  have hh₁ : ‖h‖ ≤ s / 2 := (hh.trans_le (min_le_left _ _)).le
  have hh₂ : ‖h‖ ≤ δ := (hh.trans_le (min_le_right _ _)).le
  have hh1 : ‖h‖ < 1 := by linarith [hs.2]
  have hτ := measurePreserving_add_right μ h
  have hcomp : (fun x => f (x + h)) =ᵐ[μ] fun x => ballCutoff 0 R (x + h) • u (x + h) :=
    hτ.quasiMeasurePreserving.ae_eq_comp hf
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x => f (x + h) - f x)
    (((Lp.aestronglyMeasurable f).comp_measurePreserving hτ).sub (Lp.aestronglyMeasurable f))]
  calc ∫⁻ x, ‖f (x + h) - f x‖ₑ ∂μ
      = ∫⁻ x, ‖ballCutoff 0 R (x + h) • u (x + h) - ballCutoff 0 R x • u x‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hcomp, hf] with x h₁ h₂
        rw [h₁, h₂]
    _ ≤ ∫⁻ x in ball (0 : E) (2 * R + 1), ‖u (x + h) - u x‖ₑ ∂μ +
          ‖h‖ₑ * ∫⁻ x in closedBall (0 : E) (2 * R + 1), ‖u x‖ₑ ∂μ :=
        lintegral_enorm_ballCutoff_smul_comp_add_sub_le hR (hmeas u hu) hh1
    _ ≤ 4 ^ (finrank ℝ E + 1) * vmoModulus u μ (2 * (s / 2)) *
          μ (ball (0 : E) (2 * R + 1 + 3 * (s / 2))) + δ * M :=
        add_le_add (setLIntegral_enorm_comp_add_sub_le_mul_vmoModulus (hmeas u hu) (half_pos hs.1)
          hh₁ 0 (2 * R + 1)) (mul_le_mul' (eNorm_le_coe.mpr (by exact_mod_cast hh₂)) (hM u hu))
    _ ≤ η s * C + ε / 2 := by
        refine add_le_add ?_ hδε.le
        rw [show 2 * (s / 2) = s by ring]
        calc 4 ^ (finrank ℝ E + 1) * vmoModulus u μ s * μ (ball (0 : E) (2 * R + 1 + 3 * (s / 2)))
            ≤ 4 ^ (finrank ℝ E + 1) * η s * μ (ball (0 : E) (2 * R + 4)) :=
              mul_le_mul' (mul_le_mul' le_rfl (hSη u hu s))
                (measure_mono (ball_subset_ball (by linarith [hs.2])))
          _ = η s * C := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hsε.le le_rfl
    _ = ε := ENNReal.add_halves ε

variable [FiniteDimensional ℝ F]

/-- **Total boundedness of families with a common VMO modulus.** Let `S` be a family of functions
`E → F` which is bounded in `L¹_loc`, that is bounded in `L¹(L)` for every compact `L`, and whose
VMO moduli are all bounded by a function `η` with `η(r) → 0` as `r → 0⁺`. Then for every compact
`K` the restrictions to `K` of the members of `S` form a totally bounded subset of `L¹(K)`. -/
theorem totallyBounded_of_setLIntegral_le_of_vmoModulus_le {S : Set (E → F)}
    (hmeas : ∀ u ∈ S, AEStronglyMeasurable u μ)
    (hbdd : ∀ L, IsCompact L → ∃ M : ℝ≥0, ∀ u ∈ S, ∫⁻ x in L, ‖u x‖ₑ ∂μ ≤ M)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (hSη : ∀ u ∈ S, ∀ r, vmoModulus u μ r ≤ η r)
    {K : Set E} (hK : IsCompact K) :
    TotallyBounded {f : Lp F 1 (μ.restrict K) | ∃ u ∈ S, f =ᵐ[μ.restrict K] u} := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR : 1 ≤ R := le_max_right R₀ 1
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨M, hM⟩ := hbdd _ (isCompact_closedBall (0 : E) (2 * R + 1))
  -- The cut-off functions `χ u`, `χ = ballCutoff 0 R`, are integrable, with `L¹` norm at most `M`.
  have hnorm (u : E → F) (hu : u ∈ S) : ∫⁻ x, ‖ballCutoff 0 R x • u x‖ₑ ∂μ ≤ M := by
    refine (lintegral_enorm_smul_le_mul_setLIntegral (M := 1)
      (.of_forall (nnNorm_ballCutoff_le_indicator hR0)) u).trans ?_
    rw [ENNReal.coe_one, one_mul]
    exact hM u hu
  have hint (u : E → F) (hu : u ∈ S) : Integrable (fun x => ballCutoff 0 R x • u x) μ :=
    ⟨(lipschitzWith_ballCutoff (0 : E) R).continuous.aestronglyMeasurable.smul (hmeas u hu),
      (hnorm u hu).trans_lt ENNReal.coe_lt_top⟩
  -- The Fréchet--Kolmogorov criterion applies to the family of the `χ u` in `L¹`.
  have hT : TotallyBounded {f : Lp F 1 μ | ∃ u ∈ S, f =ᵐ[μ] fun x => ballCutoff 0 R x • u x} := by
    refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl ENNReal.one_ne_top
      (isBounded_closedBall (x := (0 : E)) (r := 2 * R)) ?_ (M := M) ENNReal.coe_ne_top ?_ ?_
    · rintro f ⟨u, -, hf⟩
      filter_upwards [hf] with x hx hxL
      rw [mem_closedBall_zero_iff, not_le] at hxL
      rw [hx, ballCutoff_zero_eq_zero_of_two_mul_le_norm hR0 hxL.le, zero_smul]
    · rintro f ⟨u, hu, hf⟩
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        lintegral_congr_ae (hf.mono fun x hx => by rw [hx])]
      exact hnorm u hu
    · intro ε hε
      exact exists_eLpNorm_ballCutoff_smul_comp_add_sub_le hmeas hbdd hη hSη hR hε
  exact totallyBounded_restrict_of_forall_eqOn (g := fun u x => ballCutoff 0 R x • u x)
    hK.measurableSet (fun u hu => memLp_one_iff_integrable.2 (hint u hu))
    (fun u _ x hx => by
      rw [ballCutoff_eq_one_of_mem_closedBall hR0 (closedBall_subset_closedBall
        (le_max_left R₀ 1) (hR₀ hx)), one_smul]) hT

/-! ### Sequential compactness in `L¹_loc` -/

/-- **Sequential compactness of sequences with a common VMO modulus.** Let `u n` be a sequence of
functions `E → F` which is bounded in `L¹_loc`, that is bounded in `L¹(K)` uniformly in `n` for
every compact `K`, and whose VMO moduli are all bounded by a function `η` with `η(r) → 0` as
`r → 0⁺`. Then a subsequence converges in `L¹_loc` to a locally integrable function `v`, that is
`∫_K ‖u (φ j) - v‖ → 0` for every compact `K`, and the VMO modulus of `v` is again bounded by
`η`. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_vmoModulus_le {u : ℕ → E → F}
    (hmeas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hbdd : ∀ K, IsCompact K → ∃ M : ℝ≥0, ∀ n, ∫⁻ x in K, ‖u n x‖ₑ ∂μ ≤ M)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (huη : ∀ n r, vmoModulus (u n) μ r ≤ η r) :
    ∃ v : E → F, LocallyIntegrable v μ ∧ (∀ r, vmoModulus v μ r ≤ η r) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K, IsCompact K →
        Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hint (n : ℕ) (K : Set E) (hK : IsCompact K) : IntegrableOn (u n) K μ := by
    obtain ⟨M, hM⟩ := hbdd K hK
    exact ⟨(hmeas n).restrict, (hM n).trans_lt ENNReal.coe_lt_top⟩
  -- On each compact `K` the sequence is relatively compact in `L¹(K)`.
  obtain ⟨v, hv, φ, hφ, hlim⟩ := exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure
    (p := 1) (u := u) isOpen_univ (fun n K hK _ => memLp_one_iff_integrable.2 (hint n K hK))
    fun K hK _ => by
      have hT := totallyBounded_of_setLIntegral_le_of_vmoModulus_le (S := range u)
        (by rintro _ ⟨n, rfl⟩; exact hmeas n)
        (fun L hL => (hbdd L hL).imp fun M hM => by rintro _ ⟨n, rfl⟩; exact hM n) hη
        (by rintro _ ⟨n, rfl⟩; exact huη n) hK
      simpa using hT.closure.isCompact_of_isClosed isClosed_closure
  have hvK (K : Set E) (hK : IsCompact K) : IntegrableOn v K μ :=
    memLp_one_iff_integrable.1 (hv K hK (subset_univ K))
  have hlim' (K : Set E) (hK : IsCompact K) :
      Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine (hlim K hK (subset_univ K)).congr fun j => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((hint _ K hK).aestronglyMeasurable.sub
      (hvK K hK).aestronglyMeasurable)]
    simp only [Pi.sub_apply]
  refine ⟨v, (locallyIntegrable_iff).2 hvK, fun r => vmoModulus_le fun c s hsr => ?_, φ, hφ,
    hlim'⟩
  rcases le_or_gt s 0 with hs | hs
  · simp [ball_eq_empty.2 hs]
  -- The mean oscillation on `B(c, s)` passes to the limit along the subsequence.
  have hμ : μ (ball c s) ≠ 0 := (measure_ball_pos μ c hs).ne'
  have hball (j : ℕ) : ⨍⁻ y in ball c s, ‖v y - ⨍ z in ball c s, v z ∂μ‖ₑ ∂μ ≤
      η r + 2 * ((∫⁻ x in closedBall c s, ‖u (φ j) x - v x‖ₑ ∂μ) / μ (ball c s)) := by
    refine (setLAverage_enorm_sub_setAverage_le_add_two_mul
      ((hint (φ j) _ (isCompact_closedBall c s)).mono_set ball_subset_closedBall)
      ((hvK _ (isCompact_closedBall c s)).mono_set ball_subset_closedBall)).trans
      (add_le_add ((setLAverage_enorm_sub_setAverage_le_vmoModulus (u (φ j)) μ c hsr).trans
        (huη (φ j) r)) ?_)
    rw [setLAverage_eq]
    gcongr 2 * (?_ / _)
    calc ∫⁻ y in ball c s, ‖v y - u (φ j) y‖ₑ ∂μ = ∫⁻ y in ball c s, ‖u (φ j) y - v y‖ₑ ∂μ :=
          lintegral_congr fun y => eNorm_sub_rev _ _
      _ ≤ ∫⁻ y in closedBall c s, ‖u (φ j) y - v y‖ₑ ∂μ := lintegral_mono_set ball_subset_closedBall
  have hzero : Tendsto (fun j => η r + 2 * ((∫⁻ x in closedBall c s, ‖u (φ j) x - v x‖ₑ ∂μ) /
      μ (ball c s))) atTop (𝓝 (η r)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.div_const (hlim' _ (isCompact_closedBall c s)) (Or.inr hμ))
      (Or.inr ENNReal.ofNat_ne_top))
  exact ge_of_tendsto' hzero hball

/-- **Uniformly bounded sequences with a common VMO modulus.** Let `u n` be a sequence of
functions `E → F` with `‖u n x‖ ≤ Λ` almost everywhere, whose VMO moduli are all bounded by a
function `η` with `η(r) → 0` as `r → 0⁺`. Then a subsequence converges in `L¹_loc` to a function
`v` of vanishing mean oscillation with `‖v x‖ ≤ Λ` almost everywhere and VMO modulus bounded by
`η`. -/
theorem exists_memVMO_and_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le {u : ℕ → E → F}
    (hmeas : ∀ n, AEStronglyMeasurable (u n) μ) {Λ : ℝ} (hΛ : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ Λ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (huη : ∀ n r, vmoModulus (u n) μ r ≤ η r) :
    ∃ v : E → F, MemVMO v μ ∧ (∀ᵐ x ∂μ, ‖v x‖ ≤ Λ) ∧ (∀ r, vmoModulus v μ r ≤ η r) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K, IsCompact K →
        Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hbdd (K : Set E) (hK : IsCompact K) :
      ∃ M : ℝ≥0, ∀ n, ∫⁻ x in K, ‖u n x‖ₑ ∂μ ≤ M := by
    refine ⟨(ENNReal.ofReal Λ * μ K).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne)]
    calc ∫⁻ x in K, ‖u n x‖ₑ ∂μ ≤ ∫⁻ _ in K, ENNReal.ofReal Λ ∂μ :=
          setLIntegral_mono_ae' hK.measurableSet ((hΛ n).mono fun x hx _ => by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal Λ * μ K := setLIntegral_const K _
  obtain ⟨v, hvi, hvη, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_vmoModulus_le hmeas hbdd hη huη
  have hvΛ := ae_norm_le_of_tendsto_setLIntegral_enorm_sub (fun j => hmeas (φ j))
    hvi.aestronglyMeasurable (fun j => hΛ (φ j)) hlim
  refine ⟨v, memVMO_iff_tendsto.2 ⟨(memLp_top_of_bound hvi.aestronglyMeasurable Λ hvΛ).memBMO,
    ?_⟩, hvΛ, hvη, φ, hφ, hlim⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη (fun _ => bot_le) hvη

/-- **Pointwise closed constraints pass to the limit.** Let `u n` be a sequence of functions
`E → F` with `‖u n x‖ ≤ Λ` almost everywhere, whose VMO moduli are all bounded by a function `η`
with `η(r) → 0` as `r → 0⁺`, and which satisfy `u n x ∈ S x` at every point `x`, for closed sets
`S x`. Then a subsequence converges almost everywhere and in `L¹_loc` to a function `v` of
vanishing mean oscillation, with VMO modulus bounded by `η` and `v x ∈ S x` at every point. -/
theorem exists_memVMO_and_forall_mem_and_subseq_tendsto_ae {u : ℕ → E → F}
    (hmeas : ∀ n, AEStronglyMeasurable (u n) μ) {Λ : ℝ} (hΛ : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ Λ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (huη : ∀ n r, vmoModulus (u n) μ r ≤ η r)
    {S : E → Set F} (hS : ∀ x, IsClosed (S x)) (huS : ∀ n x, u n x ∈ S x) :
    ∃ v : E → F, MemVMO v μ ∧ (∀ x, v x ∈ S x) ∧ (∀ r, vmoModulus v μ r ≤ η r) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ᵐ x ∂μ, Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x))) ∧
        ∀ K, IsCompact K → Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv, -, hvη, φ, hφ, hlim⟩ :=
    exists_memVMO_and_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le hmeas hΛ hη huη
  -- A further subsequence converges almost everywhere.
  obtain ⟨ψ, hψ, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub
    (fun j => hmeas (φ j)) hv.memBMO.locallyIntegrable.aestronglyMeasurable hlim
  -- Where it converges, the limit satisfies the closed constraint. Elsewhere, on a null set,
  -- replace it by `u 0`, which satisfies the constraint everywhere.
  set G := {x | Tendsto (fun j => u (φ (ψ j)) x) atTop (𝓝 (v x))}
  set w : E → F := fun x => if x ∈ G then v x else u 0 x
  have hw : w =ᵐ[μ] v := hae.mono fun x hx => by simp only [w, show x ∈ G from hx, ite_true]
  refine ⟨w, hv.congr_ae hw.symm, fun x => ?_, fun r => (vmoModulus_congr_ae hw r).trans_le (hvη r),
    φ ∘ ψ, hφ.comp hψ, ?_, fun K hK => ?_⟩
  · by_cases hx : x ∈ G
    · simpa only [w, hx, ite_true] using
        (hS x).mem_of_tendsto hx (Eventually.of_forall fun j => huS _ x)
    · simpa only [w, hx, ite_false] using huS 0 x
  · filter_upwards [hae, hw] with x hx hwx
    rwa [hwx]
  · refine ((hlim K hK).comp hψ.tendsto_atTop).congr fun j => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw] with x hx
    simp only [Function.comp_apply, hx]

end TauCeti
