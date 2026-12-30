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
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Distributions.Gaussian.BorellTIS
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# The Borell–TIS inequality for Gaussian fields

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

For a centred field, `σ_T² = sup_T E f(t)²` and the second moments are bounded
(`ProbabilityTheory.IsGaussianProcess.bddAbove_range_integral_sq`).
`ProbabilityTheory.IsGaussianProcess.borell_tis_mean` combines integrability of the supremum,
boundedness of the second moments and the upper tail bound in the mean form of Adler and
Taylor's Borell–TIS theorem. The size of `T` enters only through the mean `E‖f‖`. The lower tail
`P(‖f‖ - E‖f‖ < -u)` obeys the same bound, by `ProbabilityTheory.HasSubgaussianMGF.neg`. Without
centring, bounded variances do not follow from paths bounded above: `f t = t ξ - t²` on `ℕ`, with
`ξ` standard normal, has `sup_t f t ≤ ξ² / 4` and `Var f(t) = t²`.

For a finite nonempty `F ⊆ T` and any Gaussian field, centred or not, the maximum `max_F f` minus
its mean is sub-Gaussian with variance proxy `max_F Var f(t)`
(`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'_sub_integral`). This is the
sub-Gaussian bound for the maximum of a Gaussian vector,
`TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian`, transported along
the finite-dimensional law of the field; its tail form for Gaussian vectors is
`TauCeti.Probability.borell_tis_finite`.

If the paths are almost surely bounded in absolute value, so that `sup_T |f|` is almost surely
finite, then the variances are bounded even without centring; this needs only Gaussian marginals
(`ProbabilityTheory.bddAbove_range_variance_of_bddAbove_abs`). For a Gaussian field on a countable
set, any nonnegative upper bound on the variances serves as a sub-Gaussian proxy for both
`sup_T f - E sup_T f` and `sup_T |f| - E sup_T |f|`, even without centring the field
(`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_sub_integral_of_variance_le` and
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_abs_sub_integral`).
The exponential square bound `E exp (α (sup_T |f|)²) < ∞` holds for every `α` with `2 σ_T² α < 1`
(`ProbabilityTheory.IsGaussianProcess.integrable_exp_mul_sq_iSup_abs`) and hence for some `α > 0`
(`ProbabilityTheory.IsGaussianProcess.exists_integrable_exp_sq_iSup_abs`).

On an uncountable index set the three Borell–TIS results above, for `‖f‖ = sup_T f`, hold for a
field with almost surely continuous paths on a separable topological space
(`ProbabilityTheory.IsGaussianProcess.integrable_iSup_of_continuous`,
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_sub_integral_of_continuous` and
`ProbabilityTheory.IsGaussianProcess.measure_lt_iSup_sub_integral_le_of_continuous`): its supremum
agrees almost surely with the supremum over a countable dense set, to which the countable results
apply, and for a centred field `ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`
bounds the variances on all of `T`. No first countability is needed: `Dense.ciSup'` compares the
two suprema of a continuous path directly. For a centred field,
`ProbabilityTheory.IsGaussianProcess.borell_tis_of_continuous` combines the three conclusions
of the mean form on a separable space.

For a Gaussian field with bounded variances on an arbitrary index set with a modification whose
paths are almost surely bounded above, the expected maxima over finite sets are bounded,
`sup_F (E max_F f)⁺ < ∞` (`ProbabilityTheory.IsGaussianProcess.iSup_ofReal_integral_sup'_lt_top`):
each finite set lies in a countable one, where the supremum is integrable.

## Implementation notes

Almost sure boundedness gives a level `n` with `P(f t ≤ n for every t) > 3/4`. If `f` is centred,
each `f t` is centred Gaussian, so `Φ(n / σ_t) ≥ 3/4` bounds its standard deviation `σ_t` by
`n / Φ⁻¹(3/4)`, uniformly in `t`. For finite `F`, the same event and the lower tail of the finite
Borell–TIS inequality bound `E max_F f` uniformly in `F`: since `max_F f ≤ n` with probability
above `3/4 > exp (-1)`, the mean `E max_F f` exceeds `n` by at most `√(2 (σ_T² + 1))`
(`ProbabilityTheory.HasSubgaussianMGF.integral_le_add`, with the proxy raised to `σ_T² + 1`).
Exhausting `T` by finite sets `F_k`, the maxima increase to `‖f‖` almost surely, so Fatou's lemma
makes `‖f‖` integrable and monotone convergence gives `E max_{F_k} f → E‖f‖`. The sub-Gaussian
bound with the fixed proxy `σ_T²` passes to the almost sure limit of
`max_{F_k} f - E max_{F_k} f`.

Without centring, two-sided bounds still bound the variances, by the small-ball estimate for
Gaussian laws (`ProbabilityTheory.bddAbove_range_variance_of_bddAbove_abs`).
Applying the countable bound to the field formed by adjoining `-f` to `f` shows that
`sup_T |f|` is sub-Gaussian about its mean with the same variance bound
(`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_abs_sub_integral`).
This gives exponential square integrability since a sub-Gaussian variable `X` with proxy `c`
has `E exp (s (X + m)²) < ∞` for every shift `m` once `2 c s < 1`
(`ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_add_sq`).

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 2.1.1 and
  its proof, pp. 50 and 55–56, Theorem 2.1.2, p. 51, and Lemma 2.1.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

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
      F.sup' hF fun t ↦ f t ω := sup'_coe_sort hF fun t ↦ f t ω
  rw [integral_map hY (by fun_prop)] at hG
  simp only [Function.comp_def, hsup] at hG
  convert hG using 2
  rw [← sup'_coe_sort hF, Finset.sup'_univ_eq_ciSup]
  simp [covariance_self (hf.hasGaussianLaw_eval _).aemeasurable]

/-- Almost sure boundedness above gives a level `n` below which the whole path lies with
probability more than `3 / 4`. -/
private theorem exists_three_div_four_lt_measure [IsProbabilityMeasure P]
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    ∃ n : ℕ, 3 / 4 < P.real {ω | ∀ t, f t ω ≤ n} := by
  have hlim := TauCeti.tendsto_measure_setOf_forall_le_natCast (μ := P) hbdd
  rw [measure_univ] at hlim
  exact (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim).eventually
    (lt_mem_nhds (by norm_num))).exists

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

section Countable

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
    integrable_finset_sup' (hFne k) fun t _ ↦ (hf.hasGaussianLaw_eval t).integrable
  have hmono (ω : Ω) : Monotone fun k ↦ M k ω :=
    fun j k hjk ↦ Finset.sup'_mono _ (hFm hjk) (hFne j)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ M k ω) atTop (𝓝 (⨆ t, f t ω)) :=
    hbdd.mono fun ω hω ↦ TauCeti.tendsto_finset_sup'_ciSup hFm hFne hFcov hω
  -- The means of the finite maxima are bounded uniformly.
  obtain ⟨n, hn⟩ := exists_three_div_four_lt_measure hbdd
  have hmean (k : ℕ) :
      ∫ ω, M k ω ∂P ≤ n + √(2 * (((⨆ t, Var[f t; P]).toNNReal : ℝ) + 1)) := by
    set c := (⨆ t, Var[f t; P]).toNNReal
    -- Raise the proxy to `c + 1`, so that the tail threshold at `√(2 (c + 1))` is `exp (-1)`.
    have hε : -√(2 * ((c : ℝ) + 1)) ^ 2 / (2 * ((c + 1 : ℝ≥0) : ℝ)) = -1 := by
      rw [Real.sq_sqrt (by positivity), NNReal.coe_add, NNReal.coe_one, neg_div,
        div_self (by positivity)]
    refine ((hsub k).mono (le_self_add : c ≤ c + 1)).integral_le_add (Real.sqrt_nonneg _) ?_
    rw [hε]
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
  exact measure_lt_le_of_bddAbove_imp_hasSubgaussianMGF prob_le_one
    (hf.hasSubgaussianMGF_iSup_sub_integral hbdd) hu

/-- **Borell–TIS on a countable set**, as sub-Gaussianity: the supremum of a Gaussian field with
variances at most `c`, almost surely bounded above, is sub-Gaussian about its mean with variance
proxy `c`. The field need not be centred. -/
theorem hasSubgaussianMGF_iSup_sub_integral_of_variance_le
    (hf : IsGaussianProcess f P) {c : ℝ≥0}
    (hc : ∀ t, Var[f t; P] ≤ c) (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P) c P := by
  have hV : BddAbove (Set.range fun t ↦ Var[f t; P]) := ⟨c, Set.forall_mem_range.2 hc⟩
  refine (hf.hasSubgaussianMGF_iSup_sub_integral hbdd hV).mono ?_
  cases isEmpty_or_nonempty T
  · simp
  exact Real.toNNReal_le_iff_le_coe.mpr (ciSup_le hc)

/-- For a Gaussian field on a countable set with variances at most `c` and almost surely bounded
paths, the supremum of `|f|` is sub-Gaussian about its mean with variance proxy `c`. The field
need not be centred. -/
theorem hasSubgaussianMGF_iSup_abs_sub_integral (hf : IsGaussianProcess f P)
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
  have key := hg.hasSubgaussianMGF_iSup_sub_integral_of_variance_le hvar hbddg
  rw [integral_congr_ae heq] at key
  exact key.congr (heq.mono fun ω hω ↦ congrArg (· - _) hω)

/-- **Exponential square integrability** (Adler–Taylor, Theorem 2.1.2). For a Gaussian field on a
countable set whose paths are almost surely bounded in absolute value, centred or not, the
supremum `sup_T |f|` satisfies `E exp (α (sup_T |f|)²) < ∞` for every `α` with `2 σ_T² α < 1`,
where `σ_T² = sup_T Var f(t)` is finite by
`ProbabilityTheory.bddAbove_range_variance_of_bddAbove_abs`. The range of `α` cannot be enlarged:
for one standard normal variable `X`, `E exp (α X²)` is finite exactly when `α < 1 / 2`. -/
theorem integrable_exp_mul_sq_iSup_abs (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) {α : ℝ}
    (hα : 2 * (⨆ t, Var[f t; P]) * α < 1) :
    Integrable (fun ω ↦ exp (α * (⨆ t, |f t ω|) ^ 2)) P := by
  have := hf.isProbabilityMeasure
  have hV := bddAbove_range_variance_of_bddAbove_abs hf.hasGaussianLaw_eval hbdd
  have key := hf.hasSubgaussianMGF_iSup_abs_sub_integral
    (c := (⨆ t, Var[f t; P]).toNNReal)
    (fun t ↦ (le_ciSup hV t).trans (Real.le_coe_toNNReal _)) hbdd
  simpa only [sub_add_cancel] using
    key.integrable_exp_mul_add_sq (∫ ω, ⨆ t, |f t ω| ∂P) (s := α) <| by
      rwa [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ variance_nonneg _ _)]

/-- For a Gaussian field on a countable set with almost surely bounded paths,
`exp (α (sup |f|)²)` is integrable for some `α > 0`. -/
theorem exists_integrable_exp_sq_iSup_abs (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) :
    ∃ α : ℝ, 0 < α ∧ Integrable (fun ω ↦ Real.exp (α * (⨆ t, |f t ω|) ^ 2)) P := by
  have hσ : 0 ≤ ⨆ t, Var[f t; P] :=
    Real.iSup_nonneg fun t ↦ variance_nonneg _ _
  refine ⟨1 / (2 * (⨆ t, Var[f t; P]) + 1), by positivity,
    hf.integrable_exp_mul_sq_iSup_abs hbdd ?_⟩
  rw [mul_one_div, div_lt_one (by positivity)]
  exact lt_add_one _

end Countable

section Continuous

/-! ### Continuous fields on separable spaces

A field with continuous paths on a separable space has the same supremum as its restriction to a
countable dense set, so the results above apply to it. -/

variable [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

/-- **The Borell–TIS inequality for continuous fields**, in sub-Gaussian form. For a Gaussian field
on a separable space with almost surely continuous paths that are almost surely bounded above, and
with bounded variances, the supremum `‖f‖ = sup_T f` minus its mean has a sub-Gaussian moment
generating function with variance proxy `σ_T² = sup_T Var f(t)`. For a centred field the variances
are bounded automatically (`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`). -/
theorem hasSubgaussianMGF_iSup_sub_integral_of_continuous (hf : IsGaussianProcess f P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P])) :
    HasSubgaussianMGF (fun ω ↦ (⨆ t, f t ω) - ∫ ω', ⨆ t, f t ω' ∂P)
      (⨆ t, Var[f t; P]).toNNReal P := by
  have := hf.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp
  -- On a countable dense set `D`, every continuous path has the same supremum as on `T`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hDd.nonempty.to_subtype
  have hD : (fun ω ↦ ⨆ t : D, f t ω) =ᵐ[P] fun ω ↦ ⨆ t, f t ω :=
    hcont.mono fun ω hω ↦ hDd.ciSup' hω
  have h := (hf.restrict D).hasSubgaussianMGF_iSup_sub_integral
    (hbdd.mono fun ω h ↦ h.range_comp_right Subtype.val) (hV.range_comp_right Subtype.val)
  refine (h.mono (Real.toNNReal_le_toNNReal (ciSup_le fun t ↦ le_ciSup hV t))).congr ?_
  rw [integral_congr_ae hD]
  filter_upwards [hD] with ω hω
  rw [hω]

/-- **Integrability of the supremum of a continuous field.** A Gaussian field on a separable space
with almost surely continuous paths that are almost surely bounded above, and with bounded
variances, has an integrable supremum `sup_T f`. For a centred field the variances are bounded
automatically (`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance`). -/
theorem integrable_iSup_of_continuous (hf : IsGaussianProcess f P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω))
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P])) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P := by
  exact (hf.hasSubgaussianMGF_iSup_sub_integral_of_continuous hcont hbdd hV).integrable_of_sub_const

/-- **The Borell–TIS inequality for continuous fields** (Adler–Taylor, Theorem 2.1.1). For a
Gaussian field on a separable space with almost surely continuous paths that are almost surely
bounded above, the supremum `‖f‖ = sup_T f` exceeds its mean by more than `u ≥ 0` with
probability at most `exp (-u² / (2 σ_T²))`, where `σ_T² = sup_T Var f(t)`; for a centred field
`σ_T² = sup_T E f(t)²`. When the variances are unbounded, or all vanish, `σ_T²` is `0` in Lean and
the right side is `exp 0 = 1`. -/
theorem measure_lt_iSup_sub_integral_le_of_continuous (hf : IsGaussianProcess f P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < (⨆ t, f t ω) - ∫ ω', ⨆ t, f t ω' ∂P} ≤
      ENNReal.ofReal (exp (-u ^ 2 / (2 * ⨆ t, Var[f t; P]))) := by
  have := hf.isProbabilityMeasure
  exact measure_lt_le_of_bddAbove_imp_hasSubgaussianMGF prob_le_one
    (hf.hasSubgaussianMGF_iSup_sub_integral_of_continuous hcont hbdd) hu

end Continuous

/-- A centred Gaussian field that is almost surely bounded above has bounded second moments. The
index set is arbitrary. -/
theorem bddAbove_range_integral_sq (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) := by
  simpa only [fun t ↦ variance_of_integral_eq_zero (hf.aemeasurable t) (h0 t)] using
    hf.bddAbove_range_variance h0 hbdd

/-- **The Borell–TIS inequality** with centring at the mean: for a centred Gaussian field on a
countable set, almost surely bounded above, the supremum is integrable, the variances are bounded,
and the supremum exceeds its mean by more than `u ≥ 0` with probability at most
`exp (-u² / (2σ²))`, where `σ² = sup_t E f(t)²`. If `σ² = 0`, the bound is `1`. -/
theorem borell_tis_mean [Countable T] (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω)) :
    Integrable (fun ω ↦ ⨆ t, f t ω) P ∧ BddAbove (Set.range fun t ↦ ∫ ω, f t ω ^ 2 ∂P) ∧
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < (⨆ t, f t ω) - ∫ ω', (⨆ t, f t ω') ∂P} ≤
          ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ⨆ t, ∫ ω, f t ω ^ 2 ∂P))) := by
  refine ⟨hf.integrable_iSup hbdd (hf.bddAbove_range_variance h0 hbdd),
    hf.bddAbove_range_integral_sq h0 hbdd, fun u hu ↦ ?_⟩
  simpa only [fun t ↦ variance_of_integral_eq_zero (hf.aemeasurable t) (h0 t)] using
    hf.measure_lt_iSup_sub_integral_le hbdd hu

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
          ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ⨆ t, ∫ ω, f t ω ^ 2 ∂P))) := by
  refine ⟨hf.integrable_iSup_of_continuous hcont hbdd (hf.bddAbove_range_variance h0 hbdd),
    hf.bddAbove_range_integral_sq h0 hbdd, fun u hu ↦ ?_⟩
  simpa only [fun t ↦ variance_of_integral_eq_zero (hf.aemeasurable t) (h0 t)] using
    hf.measure_lt_iSup_sub_integral_le_of_continuous hcont hbdd hu


/-- **Bounded paths give bounded expected finite maxima.** If a Gaussian field with bounded
variances on an arbitrary index set has a modification whose paths are almost surely bounded
above, then `sup_F (E max_F f)⁺ < ∞`, the supremum over the finite nonempty `F ⊆ T`. No topology
or countability of `T` is assumed. -/
theorem iSup_ofReal_integral_sup'_lt_top (hf : IsGaussianProcess f P)
    (hV : BddAbove (Set.range fun t ↦ Var[f t; P]))
    {f' : T → Ω → ℝ} (hf' : ∀ t, f' t =ᵐ[P] f t)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f' t ω)) :
    ⨆ (F : Finset T) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) < ⊤ := by
  have := hf.isProbabilityMeasure
  have hint (t : T) : Integrable (f t) P := (hf.hasGaussianLaw_eval t).integrable
  -- Otherwise there are finite sets `F k` with `E max_{F k} f > k`.
  by_contra! htop
  have hk (k : ℕ) : ∃ (F : Finset T) (hF : F.Nonempty),
      (k : ℝ≥0∞) < ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) := by
    simpa only [lt_iSup_iff] using (ENNReal.natCast_lt_top k).trans_le htop
  choose F hF hFk using hk
  -- The modification restricted to the countable set `D = ⋃ k, F k` has an integrable supremum,
  -- by the integrability part of the Borell–TIS inequality.
  set D : Set T := ⋃ k, (F k : Set T)
  have : Countable D := (Set.countable_iUnion fun k ↦ (F k).countable_toSet).to_subtype
  set g : D → Ω → ℝ := fun t ↦ f' t
  have hg : IsGaussianProcess g P := (hf.congr fun t ↦ (hf' t).symm).comp_right Subtype.val
  have hgV : BddAbove (Set.range fun t ↦ Var[g t; P]) :=
    hV.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, (variance_congr (hf' t)).symm⟩)
  have hgbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ g t ω) :=
    hbdd.mono fun ω h ↦ h.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
  have hgint := hg.integrable_iSup hgbdd hgV
  -- `E max_{F k} f = E max_{F k} f' ≤ E sup_D f'`, which is finite.
  have hle (k : ℕ) : ∫ ω, (F k).sup' (hF k) (fun t ↦ f t ω) ∂P ≤ ∫ ω, ⨆ t, g t ω ∂P := by
    have hae : ∀ᵐ ω ∂P, ∀ t ∈ F k, f' t ω = f t ω :=
      (Filter.eventually_all_finset (F k)).mpr fun t _ ↦ hf' t
    refine integral_mono_ae (integrable_finset_sup' _ fun t _ ↦ hint t) hgint ?_
    filter_upwards [hae, hgbdd] with ω hω hb
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rw [← hω t ht]
    exact le_ciSup hb ⟨t, Set.mem_iUnion.mpr ⟨k, ht⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (∫ ω, ⨆ t, g t ω ∂P)
  have := (hFk k).trans_le (ENNReal.ofReal_le_ofReal (hle k))
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at this
  linarith [this.1]

end ProbabilityTheory.IsGaussianProcess
