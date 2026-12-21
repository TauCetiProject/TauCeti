/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Distributions.Gaussian.BorellTIS
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments


/-!
# The Borell–TIS inequality

Let `f : T → Ω → ℝ` be a Gaussian field whose paths are almost surely bounded above, with
variances at most `σ²`. The Borell–TIS inequality (Borell; Tsirelson, Ibragimov and Sudakov) says
that the supremum of `f` deviates from its mean no more than one Gaussian variable of variance
`σ²` does: `P(sup f - E sup f > u) ≤ exp (-u² / (2σ²))` for `u ≥ 0`. This file proves the form
with centring at the mean, for finite, countable and continuous fields. The form with centring at
a median is not proved here.

The results are stated first as sub-Gaussianity of `sup f - E sup f` with variance proxy `σ²`,
which bounds every exponential moment and is two-sided, and for arbitrary means of the field. The
tail bounds are for centred fields, where `σ² = sup_t E f(t)²`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'`,
  `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup`,
  `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_of_continuous`: the supremum of a
  Gaussian field over a finite set, a countable set, and a separable space when the paths are
  continuous.
* `ProbabilityTheory.IsGaussianProcess.bddAbove_range_integral_sq`: a centred Gaussian field with
  paths almost surely bounded above has bounded variances, for every index set.
* `ProbabilityTheory.IsGaussianProcess.borell_tis_mean`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_of_continuous`: integrable supremum, bounded
  variances and the tail bound, on a countable set and for continuous paths.
* `ProbabilityTheory.IsGaussianProcess.integrable_exp_mul_sq_iSup_abs`,
  `ProbabilityTheory.IsGaussianProcess.integrable_exp_sq_iSup_abs`: `exp (α (sup |f|)²)` is
  integrable for `2 σ² α < 1`, and hence for some `α > 0`.

The finite case uses `TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian`.
The countable case follows by monotone convergence.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, §2.1
  (Theorems 2.1.1 and 2.1.2, Lemma 2.1.6).
-/

public section

noncomputable section

open MeasureTheory Filter Finset Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

namespace IsGaussianProcess

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- **Borell–TIS for finite maxima**: the maximum of a Gaussian field over a finite nonempty set on
which its variances are at most `c` is sub-Gaussian about its mean with variance proxy `c`. The
field need not be centred. -/
theorem hasSubgaussianMGF_sup' (hf : IsGaussianProcess f P) {F : Finset T} (hF : F.Nonempty)
    {c : ℝ≥0} (hc : ∀ t ∈ F, Var[f t; P] ≤ c) :
    HasSubgaussianMGF (fun ω ↦ F.sup' hF (fun t ↦ f t ω) - ∫ ω', F.sup' hF (fun t ↦ f t ω') ∂P)
      c P := by
  classical
  have : Nonempty F := hF.to_subtype
  have hmap := hf.map_toLp_eq_multivariateGaussian (Subtype.val : F → T)
  set m := WithLp.toLp 2 fun i : F ↦ P[f i]
  set S : Matrix F F ℝ := Matrix.of fun i j ↦ cov[f i, f j; P]
  have hV : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : F ↦ f i ω) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hf.aemeasurable i)
  have hsup (ω : Ω) :
      univ.sup' univ_nonempty (fun i : F ↦ f i ω) = F.sup' hF (fun t ↦ f t ω) :=
    (sup'_comp_eq_image (f := Subtype.val) univ_nonempty fun t ↦ f t ω).trans
      (sup'_congr _ (by simp) fun _ _ ↦ rfl)
  have hS : (⨆ i, S i i).toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 <| ciSup_le fun i ↦ by
    simpa [S, covariance_self (hf.aemeasurable i)] using hc i i.property
  have key := (TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian
    (m := m) (S := S)).mono hS
  rw [← hmap, integral_map hV (Continuous.aestronglyMeasurable (by fun_prop))] at key
  simpa only [Function.comp_def, hsup] using key.of_map hV

/-- The case of a Gaussian sequence of `hasSubgaussianMGF_iSup`. -/
private theorem hasSubgaussianMGF_iSup_nat {g : ℕ → Ω → ℝ} (hg : IsGaussianProcess g P) {c : ℝ≥0}
    (hc : ∀ n, Var[g n; P] ≤ c) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ g n ω)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ n, g n ω) - ∫ ω', (⨆ n, g n ω') ∂P) c P := by
  have := hg.isProbabilityMeasure
  let M (n : ℕ) (ω : Ω) : ℝ := partialSups (fun k ↦ g k ω) n
  have hM (n : ℕ) (ω : Ω) : M n ω = (range (n + 1)).sup' nonempty_range_add_one fun k ↦ g k ω :=
    partialSups_eq_sup'_range _ n
  have hsub (n : ℕ) : HasSubgaussianMGF (fun ω ↦ M n ω - ∫ ω', M n ω' ∂P) c P := by
    simpa only [hM] using hg.hasSubgaussianMGF_sup' nonempty_range_add_one fun k _ ↦ hc k
  have hint (n : ℕ) : Integrable (M n) P := (hsub n).integrable_of_sub_const
  have hmono (ω : Ω) : Monotone fun n ↦ M n ω := (partialSups fun k ↦ g k ω).monotone
  have hle : ∀ᵐ ω ∂P, ∀ n, M n ω ≤ ⨆ k, g k ω := by
    filter_upwards [hbdd] with ω hω n
    exact partialSups_le _ _ _ fun k _ ↦ le_ciSup hω k
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (⨆ k, g k ω)) := by
    filter_upwards [hbdd] with ω hω
    rw [← ciSup_partialSups_eq hω]
    exact tendsto_atTop_ciSup (hmono ω) (bddAbove_range_partialSups.2 hω)
  -- The means of the partial maxima are bounded, so the supremum is integrable.
  obtain ⟨B, hB⟩ := TauCeti.exists_forall_norm_le_of_integral_norm_sub_le
    (f := fun ω ↦ |M 0 ω| + |⨆ k, g k ω|) (NeZero.ne P)
    (fun n ↦ hle.mono fun ω hω ↦ abs_le.2
      ⟨by linarith [hmono ω (Nat.zero_le n), neg_abs_le (M 0 ω), abs_nonneg (⨆ k, g k ω)],
        by linarith [hω n, le_abs_self (⨆ k, g k ω), abs_nonneg (M 0 ω)]⟩)
    (fun n ↦ (hsub n).integrable.norm)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using (hsub n).integral_abs_le)
  have hsup : Integrable (fun ω ↦ ⨆ k, g k ω) P := by
    have h : Integrable (fun ω ↦ (⨆ k, g k ω) - M 0 ω) P :=
      TauCeti.integrable_of_tendsto_of_integral_le (F := fun n ω ↦ M n ω - M 0 ω) (l := atTop)
        (D := B - ∫ ω, M 0 ω ∂P) (.of_forall fun n ↦ (hint n).sub (hint 0))
        (.of_forall fun n ↦ .of_forall fun ω ↦ sub_nonneg.2 (hmono ω (Nat.zero_le n)))
        (hlim.mono fun ω hω ↦ hω.sub_const _) (Frequently.of_forall fun n ↦ by
          rw [integral_sub (hint n) (hint 0)]
          exact sub_le_sub_right ((le_abs_self _).trans (hB n)) _)
    simpa only [sub_add_cancel] using h.fun_add (hint 0)
  have hmean := integral_tendsto_of_tendsto_of_monotone hint hsup (.of_forall hmono) hlim
  exact HasSubgaussianMGF.of_tendsto (.of_forall hsub) (hlim.mono fun ω hω ↦ hω.sub hmean)

/-- **Borell–TIS on a countable set**, as sub-Gaussianity: the supremum of a Gaussian field with
variances at most `c`, almost surely bounded above, is sub-Gaussian about its mean with variance
proxy `c`. The field need not be centred, and the supremum is integrable. -/
theorem hasSubgaussianMGF_iSup [Countable T] (hf : IsGaussianProcess f P) {c : ℝ≥0}
    (hc : ∀ t, Var[f t; P] ≤ c) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P) c P := by
  have := hf.isProbabilityMeasure
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have key := (hf.comp_right e).hasSubgaussianMGF_iSup_nat (fun n ↦ hc (e n)) <| by
    filter_upwards [hbdd] with ω hω
    exact hω.mono (Set.range_comp_subset_range e fun t ↦ f t ω)
  simpa only [Function.comp_apply, fun ω ↦ he.iSup_comp (g := fun t ↦ f t ω)] using key

/-- **Borell–TIS for continuous fields**, as sub-Gaussianity: on a separable space, the supremum of
a Gaussian field with almost surely continuous paths, almost surely bounded above, and with
variances at most `c`, is sub-Gaussian about its mean with variance proxy `c`. -/
theorem hasSubgaussianMGF_iSup_of_continuous [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] (hf : IsGaussianProcess f P) {c : ℝ≥0}
    (hc : ∀ t, Var[f t; P] ≤ c) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P) c P := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have := hD.to_subtype
  have heq : (fun ω ↦ ⨆ t : D, f t ω) =ᵐ[P] fun ω ↦ ⨆ t, f t ω := by
    filter_upwards [hcont] with ω hω using hDd.ciSup' hω
  have key := (hf.restrict D).hasSubgaussianMGF_iSup (fun t ↦ hc t) <| by
    filter_upwards [hbdd] with ω hω
    exact hω.mono (Set.range_comp_subset_range Subtype.val fun t ↦ f t ω)
  rw [integral_congr_ae heq] at key
  exact key.congr (heq.mono fun ω hω ↦ congrArg (· - _) hω)

/-- A centred Gaussian field that is almost surely bounded above has bounded variances. The index
set is arbitrary. -/
theorem bddAbove_range_integral_sq (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) := by
  have := hf.isProbabilityMeasure
  -- Some level `δ > 0` has standard normal distribution function less than `3 / 4`.
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ, cdf (gaussianReal 0 1) δ < 3 / 4 ∧ 0 < δ := by
    have h0 : cdf (gaussianReal 0 1) 0 < 3 / 4 := by
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
    have hc := (TauCeti.Probability.lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
    exact ((hc.continuousAt.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  -- The whole field is at most some `N` with probability greater than `3 / 4`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ENNReal.ofReal (3 / 4) < P {ω | ∀ t, f t ω ≤ N} := by
    have hmono : Monotone fun N : ℕ ↦ {ω | ∀ t, f t ω ≤ N} := fun a b hab ω hω t ↦
      (hω t).trans (Nat.cast_le.2 hab)
    have huniv : P (⋃ N : ℕ, {ω | ∀ t, f t ω ≤ N}) = 1 := by
      rw [← measure_univ (μ := P)]
      refine measure_congr (eventuallyEqSet_univ.2 ?_)
      filter_upwards [hbdd] with ω ⟨B, hB⟩
      obtain ⟨N, hN⟩ := exists_nat_ge B
      exact Set.mem_iUnion.2 ⟨N, fun t ↦ (hB ⟨t, rfl⟩).trans hN⟩
    have hlt : ENNReal.ofReal (3 / 4) < ⨆ N : ℕ, P {ω | ∀ t, f t ω ≤ N} := by
      rw [← hmono.measure_iUnion, huniv, ENNReal.ofReal_lt_one]
      norm_num
    exact lt_iSup_iff.1 hlt
  refine ⟨(N / δ) ^ 2, Set.forall_mem_range.2 fun t ↦ ?_⟩
  by_contra! hlt
  have hlaw := (hf.hasGaussianLaw_eval t).map_eq_gaussianReal
  rw [h0, variance_of_integral_eq_zero (hf.aemeasurable t) (h0 t)] at hlaw
  set v := ∫ ω, f t ω ^ 2 ∂P
  have hv : 0 < v := (sq_nonneg _).trans_lt hlt
  -- If the standard deviation exceeds `N / δ`, then `P (f t ≤ N) ≤ Φ(δ) < 3 / 4`.
  have hle : N / √v ≤ δ := by
    rw [div_le_comm₀ (Real.sqrt_pos.2 hv) hδ0]
    exact Real.le_sqrt_of_sq_le hlt.le
  refine (hN.trans_le (measure_mono (t := {ω | f t ω ≤ N}) fun ω hω ↦ hω t)).not_ge ?_
  calc P {ω | f t ω ≤ N} = P.map (f t) (Set.Iic (N : ℝ)) :=
        (Measure.map_apply_of_aemeasurable (hf.aemeasurable t) measurableSet_Iic).symm
    _ = ENNReal.ofReal (cdf (gaussianReal 0 1) (N / √v)) := by
        rw [hlaw, ← ofReal_cdf, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0
          (Real.toNNReal_pos.2 hv).ne', sub_zero, Real.coe_toNNReal v hv.le]
    _ ≤ ENNReal.ofReal (3 / 4) :=
        ENNReal.ofReal_le_ofReal ((monotone_cdf _ hle).trans hδ.le)

/-- Each variance of a centred Gaussian field is bounded by the nonnegative part of
the supremum of its second moments, provided those moments are bounded above. -/
theorem variance_le_iSup_integral_sq (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hb : BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P)) (t : T) :
    Var[f t; P] ≤ ((⨆ t, ∫ ω, f t ω ^ 2 ∂P).toNNReal : ℝ) := by
  rw [variance_of_integral_eq_zero (hf.aemeasurable t) (h0 t)]
  exact (le_ciSup hb t).trans (Real.le_coe_toNNReal _)

/-- The conclusions of the Borell–TIS inequality for a centred Gaussian field, from the
sub-Gaussianity of its supremum for every bound on the variances. -/
private theorem borell_tis_of_hasSubgaussianMGF (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (h : ∀ c : ℝ≥0, (∀ t, Var[f t; P] ≤ c) →
      HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P) c P) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P ∧ BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) ∧
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P} ≤
          ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ⨆ t, ∫ ω, f t ω ^ 2 ∂P))) := by
  have := hf.isProbabilityMeasure
  have hb := hf.bddAbove_range_integral_sq h0 hbdd
  have key := h _ (hf.variance_le_iSup_integral_sq h0 hb)
  exact ⟨key.integrable_of_sub_const, hb, fun u hu ↦ key.measure_gt_le hu⟩

/-- **The Borell–TIS inequality** with centring at the mean: for a centred Gaussian field on a
countable set, almost surely bounded above, the supremum is integrable, the variances are bounded,
and the supremum exceeds its mean by more than `u ≥ 0` with probability at most
`exp (-u² / (2σ²))`, where `σ² = sup_t E f(t)²`. If `σ² = 0`, the bound is `1`. -/
theorem borell_tis_mean [Countable T] (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P ∧ BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) ∧
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P} ≤
          ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ⨆ t, ∫ ω, f t ω ^ 2 ∂P))) :=
  hf.borell_tis_of_hasSubgaussianMGF h0 hbdd fun _ hc ↦ hf.hasSubgaussianMGF_iSup hc hbdd

/-- **The Borell–TIS inequality for continuous fields**, with centring at the mean: the conclusions
of `borell_tis_mean` hold for a centred Gaussian field on a separable space whose paths are almost
surely continuous and bounded above. -/
theorem borell_tis_of_continuous [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P ∧ BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) ∧
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P} ≤
          ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ⨆ t, ∫ ω, f t ω ^ 2 ∂P))) :=
  hf.borell_tis_of_hasSubgaussianMGF h0 hbdd fun _ hc ↦
    hf.hasSubgaussianMGF_iSup_of_continuous hc hcont hbdd

/-- For a Gaussian field on a countable set with variances at most `c` and almost surely bounded
paths, the supremum of `|f|` is sub-Gaussian about its mean with variance proxy `c`. The field
need not be centred. -/
theorem hasSubgaussianMGF_iSup_abs [Countable T] (hf : IsGaussianProcess f P)
    {c : ℝ≥0} (hc : ∀ t, Var[f t; P] ≤ c)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, |f t ω|) - ∫ ω', (⨆ t, |f t ω'|) ∂P) c P := by
  -- `⨆ |f|` is the supremum of the Gaussian field made of `f` and `-f` on two copies of `T`.
  let ε : T ⊕ T → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let g : T ⊕ T → Ω → ℝ := fun p ω ↦ ε p * f (p.elim id id) ω
  have hg : IsGaussianProcess g P := (hf.comp_right (Sum.elim id id)).smul ε
  have hε (p : T ⊕ T) : ε p ^ 2 = 1 := by cases p <;> simp [ε]
  have hle (p : T ⊕ T) (ω : Ω) : g p ω ≤ |f (p.elim id id) ω| := by
    cases p <;> simp [g, ε, le_abs_self, neg_le_abs]
  have hbddg : ∀ᵐ ω ∂P, BddAbove (Set.range fun p ↦ g p ω) := by
    filter_upwards [hbdd] with ω ⟨B, hB⟩
    exact ⟨B, Set.forall_mem_range.2 fun p ↦ (hle p ω).trans (hB ⟨_, rfl⟩)⟩
  have hvar (p : T ⊕ T) : Var[g p; P] ≤ c := by
    have hp := variance_const_mul (ε p) (f (p.elim id id)) P
    rw [hε, one_mul] at hp
    exact hp.trans_le (hc _)
  have heq : (fun ω ↦ ⨆ p, g p ω) =ᵐ[P] fun ω ↦ ⨆ t, |f t ω| := by
    filter_upwards [hbdd, hbddg] with ω hω hgω
    rcases isEmpty_or_nonempty T with hT | hT
    · simp
    refine le_antisymm (ciSup_le fun p ↦ (hle p ω).trans (le_ciSup hω _)) (ciSup_le fun t ↦ ?_)
    exact abs_le'.2 ⟨by simpa [g, ε] using le_ciSup hgω (.inl t),
      by simpa [g, ε] using le_ciSup hgω (.inr t)⟩
  have key := hg.hasSubgaussianMGF_iSup hvar hbddg
  rw [integral_congr_ae heq] at key
  exact key.congr (heq.mono fun ω hω ↦ congrArg (· - _) hω)

/-- **Exponential square integrability of the supremum**: for a centred Gaussian field on a
countable set with almost surely bounded paths and `σ² = sup_t E f(t)²`, the variable
`exp (α (sup |f|)²)` is integrable whenever `2σ²α < 1`. -/
theorem integrable_exp_mul_sq_iSup_abs [Countable T] (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) {α : ℝ}
    (hα : 2 * (⨆ t, ∫ ω, f t ω ^ 2 ∂P) * α < 1) :
    Integrable (fun ω ↦ Real.exp (α * (⨆ t, |f t ω|) ^ 2)) P := by
  have hb := hf.bddAbove_range_integral_sq h0 <| hbdd.mono fun ω hω ↦
    hω.range_mono _ fun t ↦ le_abs_self (f t ω)
  have key := hf.hasSubgaussianMGF_iSup_abs (hf.variance_le_iSup_integral_sq h0 hb) hbdd
  simpa only [sub_add_cancel] using
    key.integrable_exp_mul_sq_add (∫ ω', (⨆ t, |f t ω'|) ∂P) (s := α) <| by
      rwa [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _)]

/-- For a centred Gaussian field on a countable set with almost surely bounded paths,
`exp (α (sup |f|)²)` is integrable for some `α > 0`. -/
theorem integrable_exp_sq_iSup_abs [Countable T] (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) :
    ∃ α : ℝ, 0 < α ∧ Integrable (fun ω ↦ Real.exp (α * (⨆ t, |f t ω|) ^ 2)) P := by
  have hσ : 0 ≤ ⨆ t, ∫ ω, f t ω ^ 2 ∂P :=
    Real.iSup_nonneg fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _
  refine ⟨1 / (2 * (⨆ t, ∫ ω, f t ω ^ 2 ∂P) + 1), by positivity,
    hf.integrable_exp_mul_sq_iSup_abs h0 hbdd ?_⟩
  rw [mul_one_div, div_lt_one (by positivity)]
  exact lt_add_one _

end IsGaussianProcess

end ProbabilityTheory
