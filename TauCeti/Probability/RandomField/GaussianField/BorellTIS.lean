/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Distributions.Gaussian.BorellTIS
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The Borell–TIS inequality for Gaussian fields on countable index sets

Let `f : T → Ω → ℝ` be a Gaussian field on a countable index set `T` whose paths are almost
surely bounded above, let `‖f‖ = sup_T f` be its pathwise supremum and `σ_T² = sup_T Var f(t)` its
largest variance. Then

* if `f` is centred, the variances are bounded, `σ_T² < ∞`
  (`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`; this holds for every index set);
* if the variances are bounded, the supremum is integrable
  (`ProbabilityTheory.IsGaussianProcess.integrable_iSup`) and `‖f‖ - E‖f‖` has a sub-Gaussian
  moment generating function with variance proxy `σ_T²`
  (`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_sub_integral`);
* in particular, for every `u ≥ 0`, the **Borell–TIS inequality**
  `P(‖f‖ - E‖f‖ > u) ≤ exp (-u² / (2 σ_T²))` holds
  (`ProbabilityTheory.IsGaussianProcess.measure_lt_iSup_sub_integral_le`).

For a centred field `σ_T² = sup_T E f(t)²`, and the three results together are the Borell–TIS
theorem of Adler and Taylor. The bound involves only the largest variance: it does not depend on
the size of `T`, which enters only through the mean `E‖f‖`. The lower tail
`P(‖f‖ - E‖f‖ < -u)` obeys the same bound, by `ProbabilityTheory.HasSubgaussianMGF.neg`. Without
centring, bounded variances do not follow from bounded paths: `f t = t ξ - t²` on `ℕ`, with `ξ`
standard normal, has `sup_t f t ≤ ξ² / 4` and `Var f(t) = t²`.

For a finite nonempty `F ⊆ T` and any Gaussian field, centred or not, the maximum `max_F f` minus
its mean is sub-Gaussian with variance proxy `max_F Var f(t)`
(`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'_sub_integral`). This is the
Borell–TIS inequality for Gaussian vectors, `TauCeti.Probability.borell_tis_finite`, transported
along the finite-dimensional law of the field.

## Implementation notes

Almost sure boundedness gives a level `n` with `P(f t ≤ n for every t) > 3/4`. If `f` is centred,
each `f t` is centred Gaussian, so `Φ(n / σ_t) ≥ 3/4` bounds its standard deviation `σ_t` by
`n / Φ⁻¹(3/4)`, uniformly in `t`. For finite `F`, the same event and the lower tail of the finite
Borell–TIS inequality bound `E max_F f` uniformly in `F`: since `max_F f ≤ n` with probability
above `3/4`, the mean `E max_F f` cannot exceed `n` by more than a multiple of `σ_T`. Exhausting
`T` by finite sets `F_k`, the maxima increase to `‖f‖` almost surely, so Fatou's lemma makes `‖f‖`
integrable and monotone convergence gives `E max_{F_k} f → E‖f‖`. The sub-Gaussian bound with the
fixed proxy `σ_T²` passes to the almost sure limit of `max_{F_k} f - E max_{F_k} f`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 2.1.1 and
  its proof, pp. 50 and 55–56.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- The maximum over a finite nonempty set as the maximum over its elements as a type. -/
private theorem sup'_eq_univ_sup' {F : Finset T} (hF : F.Nonempty) (g : T → ℝ) :
    F.sup' hF g = univ.sup' (univ_nonempty_iff.2 hF.to_subtype) fun i : F ↦ g i := by
  refine le_antisymm (Finset.sup'_le _ _ fun t ht ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · exact Finset.le_sup' (fun i : F ↦ g i) (mem_univ ⟨t, ht⟩)
  · exact Finset.le_sup' g i.prop

/-- **The Borell–TIS inequality on a finite set**, in sub-Gaussian form. For a Gaussian field
and a finite nonempty `F ⊆ T`, the maximum `max_F f` minus its mean has a sub-Gaussian moment
generating function with variance proxy the largest variance `max_F Var f(t)`. -/
theorem hasSubgaussianMGF_sup'_sub_integral (hf : IsGaussianProcess f P) {F : Finset T}
    (hF : F.Nonempty) :
    HasSubgaussianMGF (fun ω ↦ F.sup' hF (fun t ↦ f t ω) - ∫ ω', F.sup' hF (fun t ↦ f t ω') ∂P)
      (F.sup' hF fun t ↦ Var[f t; P]).toNNReal P := by
  classical
  have := hf.isProbabilityMeasure
  have : Nonempty F := hF.to_subtype
  set Y : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 fun i : F ↦ f i ω
  have hY : AEMeasurable Y P :=
    (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp_aemeasurable
      (hf.hasGaussianLaw F).aemeasurable
  have hB := TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian
    (m := WithLp.toLp 2 fun i : F ↦ P[f i])
    (S := Matrix.of fun i j : F ↦ cov[f i, f j; P])
  rw [← hf.map_toLp_eq_multivariateGaussian (fun i : F ↦ (i : T))] at hB
  have hG := hB.of_map hY
  -- Identify the transported maximum, its mean and the variance proxy.
  have hsup (ω : Ω) : univ.sup' univ_nonempty (fun i : F ↦ Y ω i) =
      F.sup' hF fun t ↦ f t ω := (sup'_eq_univ_sup' hF fun t ↦ f t ω).symm
  rw [integral_map hY (by fun_prop)] at hG
  simp only [Function.comp_def, hsup] at hG
  convert hG using 2
  rw [sup'_eq_univ_sup' hF, Finset.sup'_univ_eq_ciSup]
  simp [covariance_self (hf.hasGaussianLaw_eval _).aemeasurable]

/-- Almost sure boundedness above gives a level `n` below which the whole path lies with
probability more than `3 / 4`. -/
private theorem exists_three_div_four_lt_measure [IsProbabilityMeasure P]
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    ∃ n : ℕ, 3 / 4 < P.real {ω | ∀ t, f t ω ≤ n} := by
  set A : ℕ → Set Ω := fun n ↦ {ω | ∀ t, f t ω ≤ n}
  have hmono : Monotone A := fun m n hmn ω hω t ↦ (hω t).trans (by exact_mod_cast hmn)
  -- The sets `A n` exhaust the bounded paths, so their union has full measure.
  have hnull : P (⋃ n, A n)ᶜ = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hbdd)
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact hω n fun t ↦ (hb ⟨t, rfl⟩).trans hn
  have hone : P (⋃ n, A n) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (⋃ n, A n) + P (⋃ n, A n)ᶜ := by
        rw [← Set.union_compl_self (⋃ n, A n)]
        exact measure_union_le _ _
      _ = P (⋃ n, A n) := by rw [hnull, add_zero]
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hone] at hlim
  have hlim' : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  exact (hlim'.eventually (lt_mem_nhds (by norm_num))).exists

/-- **Bounded variances.** A centred Gaussian field whose paths are almost surely bounded above
has bounded variances. No countability is needed. -/
theorem bddAbove_range_variance (hf : IsGaussianProcess f P) (hc : ∀ t, P[f t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    BddAbove (Set.range fun t ↦ Var[f t; P]) := by
  have := hf.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_three_div_four_lt_measure hbdd
  set e : ℝ := erfInv (1 / 2)
  have he : 0 < e := Real.erfInv_pos_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨(n : ℝ) ^ 2 / (2 * e ^ 2), ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  set v := Var[f t; P].toNNReal
  have hv : (v : ℝ) = Var[f t; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  rw [← hv]
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0, NNReal.coe_zero]
    positivity
  -- `Φ(n / σ_t) ≥ 3/4`, that is `erf (n / √(2 v)) ≥ 1/2`, so `√(2 v) erfInv (1/2) ≤ n`.
  have hlaw := (hf.hasGaussianLaw_eval t).hasLaw_gaussianReal
  rw [hc t] at hlaw
  have hle : 3 / 4 ≤ P.real {ω | f t ω ≤ n} :=
    hn.le.trans (measureReal_mono fun ω hω ↦ hω t)
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal 0 hv0 hlaw, sub_zero] at hle
  have hpos : 0 < √(2 * (v : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have herf : e ≤ n / √(2 * (v : ℝ)) :=
    (Real.erfInv_le_iff ⟨by norm_num, by norm_num⟩).2 (by linarith)
  rw [le_div_iff₀ hpos] at herf
  have hsq : (√(2 * (v : ℝ)) * e) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A random variable `Y` that exceeds its mean by a sub-Gaussian amount with variance proxy `c`
and lies below `a` with probability more than `exp (-1)` has mean at most `a + √(2 (c + 1))`. -/
private theorem integral_le_add_of_hasSubgaussianMGF [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {c : ℝ≥0} (hY : HasSubgaussianMGF (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) c P) {a : ℝ}
    (ha : exp (-1) < P.real {ω | Y ω ≤ a}) :
    ∫ ω, Y ω ∂P ≤ a + √(2 * ((c : ℝ) + 1)) := by
  by_contra! hlt
  set ε := √(2 * ((c : ℝ) + 1))
  -- The lower tail at `ε` has probability at most `exp (-1)`, but it contains `{Y ≤ a}`.
  have htail := (hY.neg.mono (le_add_of_nonneg_right zero_le_one : c ≤ c + 1)).measure_ge_le
    (Real.sqrt_nonneg (2 * ((c : ℝ) + 1)))
  have hε : -ε ^ 2 / (2 * ((c + 1 : ℝ≥0) : ℝ)) = -1 := by
    rw [Real.sq_sqrt (by positivity), NNReal.coe_add, NNReal.coe_one, neg_div,
      div_self (by positivity)]
  rw [hε] at htail
  refine (ha.trans_le ((measureReal_mono fun ω hω ↦ ?_).trans htail)).false
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hω ⊢
  linarith

/-- Along an exhaustion of `T` by finite sets, the finite maxima of a path that is bounded above
increase to its supremum. -/
private theorem tendsto_sup'_iSup {F : ℕ → Finset T} (hFm : Monotone F)
    (hFne : ∀ k, (F k).Nonempty) (hFcov : ∀ t, ∃ k, t ∈ F k) {g : T → ℝ}
    (hg : BddAbove (Set.range g)) :
    Tendsto (fun k ↦ (F k).sup' (hFne k) g) atTop (𝓝 (⨆ t, g t)) := by
  have hmono : Monotone fun k ↦ (F k).sup' (hFne k) g :=
    fun j k hjk ↦ Finset.sup'_mono g (hFm hjk) (hFne j)
  refine tendsto_atTop_isLUB hmono ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact Finset.sup'_le _ _ fun t _ ↦ le_ciSup hg t
  · have : Nonempty T := ⟨(hFne 0).choose⟩
    refine ciSup_le fun t ↦ ?_
    obtain ⟨k, hk⟩ := hFcov t
    exact (Finset.le_sup' g hk).trans (hb ⟨k, rfl⟩)

variable [Countable T]

/-- The data behind the Borell–TIS inequality on a countable nonempty set: finite maxima along an
exhaustion of `T` are sub-Gaussian with the common proxy `σ_T²` and increase to the supremum almost
surely; the supremum is integrable and the means of the finite maxima converge to its mean. -/
private theorem exists_sup'_tendsto [Nonempty T] (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P])) :
    ∃ (F : ℕ → Finset T) (hFne : ∀ k, (F k).Nonempty),
      (∀ k, HasSubgaussianMGF (fun ω ↦ (F k).sup' (hFne k) (fun t ↦ f t ω) -
          ∫ ω', (F k).sup' (hFne k) (fun t ↦ f t ω') ∂P)
        (⨆ t, Var[f t; P]).toNNReal P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ (F k).sup' (hFne k) fun t ↦ f t ω) atTop
        (𝓝 (⨆ t, f t ω))) ∧
      Integrable (fun ω ↦ ⨆ t, f t ω) P ∧
      Tendsto (fun k ↦ ∫ ω, (F k).sup' (hFne k) (fun t ↦ f t ω) ∂P) atTop
        (𝓝 (∫ ω, ⨆ t, f t ω ∂P)) := by
  classical
  have := hf.isProbabilityMeasure
  -- Exhaust `T` by finite sets `F k`, all containing a fixed point `t₀`.
  obtain ⟨S, hSm, hScov⟩ := Countable.exists_monotone_finset_exhaustion T
  obtain ⟨t₀⟩ := ‹Nonempty T›
  set F : ℕ → Finset T := fun k ↦ insert t₀ (S k)
  have hFm : Monotone F := fun j k hjk ↦ insert_subset_insert t₀ (hSm hjk)
  have hFne (k : ℕ) : (F k).Nonempty := insert_nonempty t₀ (S k)
  have hFcov (t : T) : ∃ k, t ∈ F k := (hScov t).imp fun k ↦ mem_insert_of_mem
  -- Each finite maximum is sub-Gaussian with the common proxy `σ_T²`.
  have hsub (k : ℕ) := (hf.hasSubgaussianMGF_sup'_sub_integral (hFne k)).mono <|
    Real.toNNReal_le_toNNReal <| Finset.sup'_le _ _ fun t _ ↦ le_ciSup hV t
  set M : ℕ → Ω → ℝ := fun k ω ↦ (F k).sup' (hFne k) fun t ↦ f t ω
  have hint (k : ℕ) : Integrable (M k) P :=
    ((hsub k).integrable.add (integrable_const (∫ ω, M k ω ∂P))).congr
      (.of_forall fun ω ↦ sub_add_cancel _ _)
  have hmono (ω : Ω) : Monotone fun k ↦ M k ω :=
    fun j k hjk ↦ Finset.sup'_mono _ (hFm hjk) (hFne j)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ M k ω) atTop (𝓝 (⨆ t, f t ω)) :=
    hbdd.mono fun ω hω ↦ tendsto_sup'_iSup hFm hFne hFcov hω
  -- The means of the finite maxima are bounded uniformly.
  obtain ⟨n, hn⟩ := exists_three_div_four_lt_measure hbdd
  have hmean (k : ℕ) :
      ∫ ω, M k ω ∂P ≤ n + √(2 * (((⨆ t, Var[f t; P]).toNNReal : ℝ) + 1)) := by
    refine integral_le_add_of_hasSubgaussianMGF (hsub k) ?_
    refine exp_neg_one_lt_half.trans (lt_trans (by norm_num) (hn.trans_le ?_))
    exact measureReal_mono fun ω hω ↦ Finset.sup'_le _ _ fun t _ ↦ hω t
  -- Fatou's lemma, applied to `M k - f t₀ ≥ 0`, makes the supremum integrable.
  have hge (k : ℕ) (ω : Ω) : f t₀ ω ≤ M k ω := Finset.le_sup' (fun t ↦ f t ω) (mem_insert_self _ _)
  have hX₀ := (hf.hasGaussianLaw_eval t₀).integrable
  have hsupint : Integrable (fun ω ↦ ⨆ t, f t ω) P := by
    have hG := TauCeti.integrable_of_tendsto_of_integral_le (l := atTop)
      (F := fun k ω ↦ M k ω - f t₀ ω) (G := fun ω ↦ (⨆ t, f t ω) - f t₀ ω)
      (.of_forall fun k ↦ (hint k).sub hX₀)
      (.of_forall fun k ↦ .of_forall fun ω ↦ sub_nonneg.2 (hge k ω))
      (hlim.mono fun ω hω ↦ hω.sub_const _)
      (.of_forall fun k ↦ by rw [integral_sub (hint k) hX₀]; exact sub_le_sub_right (hmean k) _)
    exact (hG.add hX₀).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  exact ⟨F, hFne, hsub, hlim, hsupint, integral_tendsto_of_tendsto_of_monotone hint hsupint
    (.of_forall hmono) hlim⟩

/-- **Integrability of the supremum.** A Gaussian field on a countable set whose paths are almost
surely bounded above and whose variances are bounded has an integrable supremum `sup_T f`. For a
centred field the variances are bounded automatically
(`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`). -/
theorem integrable_iSup (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P])) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P := by
  have := hf.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp
  obtain ⟨_, _, _, _, hint, _⟩ := exists_sup'_tendsto hf hbdd hV
  exact hint

/-- **The Borell–TIS inequality**, in sub-Gaussian form. For a Gaussian field on a countable set
whose paths are almost surely bounded above and whose variances are bounded, the supremum
`‖f‖ = sup_T f` minus its mean has a sub-Gaussian moment generating function with variance proxy
the largest variance `σ_T² = sup_T Var f(t)`. For a centred field the variances are bounded
automatically (`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`). -/
theorem hasSubgaussianMGF_iSup_sub_integral (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P])) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', ⨆ t, f t ω' ∂P)
      (⨆ t, Var[f t; P]).toNNReal P := by
  have := hf.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp
  obtain ⟨F, hFne, hsub, hlim, -, hmean⟩ := exists_sup'_tendsto hf hbdd hV
  exact HasSubgaussianMGF.of_tendsto (l := atTop) (.of_forall hsub)
    (hlim.mono fun ω hω ↦ hω.sub hmean)

/-- **The Borell–TIS inequality** (Adler–Taylor, Theorem 2.1.1). For a Gaussian field on a
countable set whose paths are almost surely bounded above, the supremum `‖f‖ = sup_T f` exceeds
its mean by more than `u ≥ 0` with probability at most `exp (-u² / (2 σ_T²))`, where
`σ_T² = sup_T Var f(t)` is the largest variance; for a centred field `σ_T² = sup_T E f(t)²`. When
the variances are unbounded, or all vanish, `σ_T²` is `0` in Lean and the right side is
`exp 0 = 1`. -/
theorem measure_lt_iSup_sub_integral_le (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < (⨆ t, f t ω) - ∫ ω', ⨆ t, f t ω' ∂P} ≤
      ENNReal.ofReal (exp (-u ^ 2 / (2 * ⨆ t, Var[f t; P]))) := by
  have := hf.isProbabilityMeasure
  by_cases hV : BddAbove (Set.range fun t ↦ Var[f t; P])
  · have h := (hf.hasSubgaussianMGF_iSup_sub_integral hbdd hV).measure_ge_le hu
    rw [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ variance_nonneg _ _)] at h
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 ?_
    exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)).trans h
  · rw [Real.iSup_of_not_bddAbove hV, mul_zero, div_zero, exp_zero, ENNReal.ofReal_one]
    exact prob_le_one

end ProbabilityTheory.IsGaussianProcess
