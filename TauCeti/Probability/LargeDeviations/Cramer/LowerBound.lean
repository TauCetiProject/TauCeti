/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.Convex.Conjugate.Biconjugate
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.GartnerEllis.Steep
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Semicontinuity.EpiConvergence

/-!
# The lower bound in Cramér's theorem

Let `ν` be a finite measure on a finite-dimensional real inner product space `E`, with no moment
assumption, and let `ν.sampleMeanLaw n` be the law of the mean of `n + 1` independent
observations from `ν`. This file proves the lower half of Cramér's theorem: for every open set `G`,
`-inf_G I ≤ liminf (n + 1)⁻¹ log (ν.sampleMeanLaw n G)`,
where `I = legendreRate ν.logMGF` is the Cramér rate.

## The proof

By scaling, `ν` may be assumed to have total mass at most `1`. Let `ν_k` be the restriction of `ν`
to the closed ball of radius `k` about `0`, and let `I_k` be its Cramér rate. The function
`ν_k.logMGF` is less than `⊤` and differentiable, so the Gärtner–Ellis theorem gives the lower bound
for `ν_k` with the rate `I_k`. As `ν_k ≤ ν`, the bound with the rate `I_k` holds for `ν` too, for
every `k`, and so does the bound with the rate `J = inf_k I_k`.

The functions `ν_k.logMGF` increase to `ν.logMGF`. By the Fenchel–Moreau theorem the conjugate of
`J` is `sup_k ν_k.logMGF = ν.logMGF`, so `I` is the biconjugate of `J`. Since the `I_k` are convex
and decrease in `k`, the lower semicontinuous regularization of `J` is convex, so it is the
biconjugate: `I x = liminf_{y → x} J y`. A lower bound of `J` on an open set is therefore one of
`I`.

This replaces the argument by compactness of sublevel sets in the proof of Dembo and Zeitouni on the
real line, and it needs no case distinction on the support of `ν`.

## Main results

* `MeasureTheory.Measure.neg_biInf_legendreRate_le_liminf_sampleMeanLaw`: the lower bound of
  Cramér's theorem for open sets.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.2.3, and Corollary 6.1.6 for the lower bound without moment assumptions
  in finite dimension.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- The lower bound of Cramér's theorem for a law with bounded support, by the Gärtner–Ellis
theorem. -/
private theorem neg_legendreRate_le_liminf_of_ae_norm_le {ν : Measure E} (hν : ν univ ≤ 1) {K : ℝ}
    (hK : ∀ᵐ x ∂ν, ‖x‖ ≤ K) {G : Set E} (hG : IsOpen G) {y : E} (hy : y ∈ G) :
    -(legendreRate ν.logMGF y : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n G))
        atTop := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hfin := logMGF_lt_top_of_ae_norm_le hK
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hLDP := (gartnerEllis_of_apply_zero_nonpos hε (.of_forall fun n ↦ by positivity)
    (fun t ↦ tendsto_const_nhds.congr fun n ↦
      (coe_mul_log_lintegral_exp_div_sampleMeanLaw ν n t).symm)
    (by simpa using ENNReal.log_monotone hν) (by simp [hfin])
    (isEssentiallySmoothSteep_of_differentiable hfin (differentiable_toReal_logMGF hK))
    (lowerSemicontinuous_logMGF ν)).2
  refine le_trans (EReal.neg_le_neg_iff.2 ?_) (hLDP.lower_bound G hG)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hy)

/-- The Cramér rate is the lower semicontinuous regularization of the infimum of the rates of the
restrictions to balls. -/
private theorem lscRegularization_iInf_legendreRate {ν : Measure E} (hν : ν univ ≤ 1)
    (x : E) :
    lscRegularization (fun y ↦ ⨅ k : ℕ,
      (legendreRate (ν.restrict (Metric.closedBall 0 k)).logMGF y : EReal)) x =
        legendreRate ν.logMGF x := by
  set Λ : ℕ → E → EReal := fun k ↦ (ν.restrict (Metric.closedBall 0 k)).logMGF with hΛ
  have h0 (k : ℕ) : Λ k 0 ≤ 0 := by
    simpa [hΛ] using ENNReal.log_monotone ((measure_mono (subset_univ _)).trans hν)
  have h0' : ν.logMGF 0 ≤ 0 := by simpa using ENNReal.log_monotone hν
  have hI (k : ℕ) (y : E) : (legendreRate (ν.restrict (Metric.closedBall 0 k)).logMGF y : EReal) =
      fenchelConjugate (innerₗ E) (Λ k) y := coe_legendreRate (h0 k) y
  simp only [hI, coe_legendreRate h0']
  -- By the Fenchel–Moreau theorem, `Λ k` is its biconjugate, also if it is `⊥`.
  have hFM (k : ℕ) :
      fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (Λ k)) = Λ k := by
    have h := (fenchelConjugate_flip_fenchelConjugate_eq_iff (f := Λ k) (B := innerₗ E)
      exists_innerₗ_eq (fun y ↦ by simpa using by fun_prop)).2
        ⟨convex_epigraph_logMGF _, lowerSemicontinuous_logMGF _, ?_⟩
    · rwa [flip_innerₗ] at h
    · rcases eq_zero_or_neZero (ν.restrict (Metric.closedBall 0 (k : ℝ))) with h | _
      · right
        ext t
        simp [hΛ, h, logMGF_def]
      · exact .inl logMGF_ne_bot
  have hconj : fenchelConjugate (innerₗ E)
      (fun y ↦ ⨅ k, fenchelConjugate (innerₗ E) (Λ k) y) = ν.logMGF := by
    ext t
    rw [fenchelConjugate_iInf]
    simp only [hFM]
    exact iSup_logMGF_restrict_closedBall ν t
  have hmono : Monotone Λ := fun i j hij ↦ logMGF_mono (Measure.restrict_mono_set _
    (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hij)))
  have h := fenchelConjugate_flip_fenchelConjugate_eq_lscRegularization (B := innerₗ E)
    exists_innerₗ_eq (fun y ↦ by simpa using by fun_prop)
    ((Antitone.epiTendsto fun i j hij ↦ fenchelConjugate_antitone _ (hmono hij)).convex_epigraph
      (.of_forall fun k ↦ convex_epigraph_fenchelConjugate _ (Λ k)))
    ⟨0, by rw [hconj]; exact (h0'.trans_lt EReal.zero_lt_top).ne⟩
  rw [hconj, flip_innerₗ] at h
  exact (congrFun h x).symm

/-- The lower bound of Cramér's theorem for a measure of total mass at most `1`. -/
private theorem neg_biInf_legendreRate_le_liminf_of_measure_univ_le_one {ν : Measure E}
    (hν : ν univ ≤ 1) {G : Set E} (hG : IsOpen G) :
    -((⨅ x ∈ G, legendreRate ν.logMGF x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n G))
        atTop := by
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx ↦ EReal.neg_le.1 ?_
  rw [← lscRegularization_iInf_legendreRate hν, lscRegularization_def]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hG.mem_nhds hx] with y hy
  refine le_iInf fun k ↦ EReal.neg_le.1 ?_
  refine (neg_legendreRate_le_liminf_of_ae_norm_le (K := k)
    ((Measure.restrict_le_self univ).trans hν)
    ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
      (ae_of_all _ fun z hz ↦ mem_closedBall_zero_iff.1 hz)) hG hy).trans ?_
  exact ENNReal.liminf_coe_mul_log_mono
    (.of_forall fun n ↦ sampleMeanLaw_mono Measure.restrict_le_self n G)

/-- **The lower bound of Cramér's theorem.** Let `ν` be a finite measure on a finite-dimensional
real inner product space, with no moment assumption. For every open set `G`, the laws
`ν.sampleMeanLaw n` of the means of `n + 1` independent observations satisfy
`-inf_G (legendreRate ν.logMGF) ≤ liminf (n + 1)⁻¹ log (ν.sampleMeanLaw n G)`. This is the open-set
bound of a large deviation principle at the inverse speed `(n + 1)⁻¹`. -/
theorem neg_biInf_legendreRate_le_liminf_sampleMeanLaw {ν : Measure E} [IsFiniteMeasure ν]
    {G : Set E} (hG : IsOpen G) :
    -((⨅ x ∈ G, legendreRate ν.logMGF x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n G))
        atTop := by
  rcases le_total (ν univ) 1 with hν | hν
  · exact neg_biInf_legendreRate_le_liminf_of_measure_univ_le_one hν hG
  -- Otherwise `ν = c p` for a probability law `p` and `c ≥ 1`.
  obtain ⟨c, hcν⟩ : ∃ c : ℝ≥0, (c : ℝ≥0∞) = ν univ :=
    ⟨_, ENNReal.coe_toNNReal (measure_ne_top ν univ)⟩
  have hc : 1 ≤ c := by exact_mod_cast hcν ▸ hν
  have hc₀ : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  set p := c⁻¹ • ν with hp
  have hp₁ : p univ ≤ 1 := by
    rw [hp, smul_apply, ← hcν, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul,
      inv_mul_cancel₀ hc₀, ENNReal.coe_one]
  have hνp : ν = c • p := (smul_inv_smul₀ hc₀ ν).symm
  set l := Real.log c
  have hl : ENNReal.log c = l := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos (by positivity)]
  -- Passing from `p` to `ν` adds `log c` to the logarithms, and lowers the rate by at most `log c`.
  have hrate (x : E) : (legendreRate p.logMGF x : EReal) ≤ legendreRate ν.logMGF x + l := by
    conv_rhs => rw [hνp]
    exact coe_legendreRate_logMGF_le_add hc p x
  have hlog (n : ℕ) : ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n G) =
      l + ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (p.sampleMeanLaw n G) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    conv_lhs => rw [hνp]
    rw [sampleMeanLaw_smul, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow,
      ENNReal.log_mul_add, ENNReal.log_pow, hl, EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _),
      ← EReal.coe_coe_eq_natCast, NNReal.coe_inv, NNReal.coe_natCast,
      EReal.coe_inv_mul_cancel_left hn]
  simp only [hlog, EReal.liminf_coe_add]
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx ↦ ?_
  calc -(legendreRate ν.logMGF x : EReal) = l + -(legendreRate ν.logMGF x + (l : EReal)) := by
        rw [EReal.neg_add (.inr (EReal.coe_ne_top l)) (.inr (EReal.coe_ne_bot l)),
          add_comm (l : EReal), EReal.sub_add_cancel]
    _ ≤ l + -(legendreRate p.logMGF x : EReal) :=
        add_le_add le_rfl (EReal.neg_le_neg_iff.2 (hrate x))
    _ ≤ _ := add_le_add le_rfl ((EReal.neg_le_neg_iff.2
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hx))).trans
          (neg_biInf_legendreRate_le_liminf_of_measure_univ_le_one hp₁ hG))

end MeasureTheory.Measure
