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
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Moments.SubGaussian.Basic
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

For a centred field `σ_T² = sup_T E f(t)²`, and the three results together are the Borell–TIS
theorem of Adler and Taylor. The bound involves only the largest variance: it does not depend on
the size of `T`, which enters only through the mean `E‖f‖`. The lower tail
`P(‖f‖ - E‖f‖ < -u)` obeys the same bound, by `ProbabilityTheory.HasSubgaussianMGF.neg`. Without
centring, bounded variances do not follow from bounded paths: `f t = t ξ - t²` on `ℕ`, with `ξ`
standard normal, has `sup_t f t ≤ ξ² / 4` and `Var f(t) = t²`.

For a finite nonempty `F ⊆ T` and any Gaussian field, centred or not, the maximum `max_F f` minus
its mean is sub-Gaussian with variance proxy `max_F Var f(t)`
(`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'_sub_integral`). This is the
sub-Gaussian bound for the maximum of a Gaussian vector,
`TauCeti.Probability.hasSubgaussianMGF_sup'_sub_integral_multivariateGaussian`, transported along
the finite-dimensional law of the field; its tail form for Gaussian vectors is
`TauCeti.Probability.borell_tis_finite`.

If the paths are almost surely bounded, so that `‖f‖ = sup_T |f|` is almost surely finite, then
the variances are bounded even without centring
(`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance_of_bddAbove_abs`), and
`E exp (α ‖f‖²) < ∞` for every `α < 1 / (2 σ_T²)`
(`ProbabilityTheory.IsGaussianProcess.integrable_exp_mul_sq_iSup_abs`), the exponential square
integrability of Adler and Taylor's Theorem 2.1.2.

On an uncountable index set the same conclusions hold for a field with almost surely continuous
paths on a separable topological space
(`ProbabilityTheory.IsGaussianProcess.integrable_iSup_of_continuous`,
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_iSup_sub_integral_of_continuous` and
`ProbabilityTheory.IsGaussianProcess.measure_lt_iSup_sub_integral_le_of_continuous`): its supremum
agrees almost surely with the supremum over a countable dense set, to which the countable results
apply, and `ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance` bounds the variances on
all of `T`. No first countability is needed: `Dense.ciSup'` compares the two suprema of a
continuous path directly.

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

Without centring, two-sided bounds still bound the variances: `N(m, v)` puts mass at most
`2 n / √(2 π v)` on `[-n, n]`, and this mass exceeds `3/4` for a suitable level `n`.
For exponential square integrability, `sup_T |f| = max (sup_T f) (sup_T (-f))` and both suprema
are sub-Gaussian about their means with proxy `σ_T²`. A sub-Gaussian variable `X` with proxy `c`
has `E exp (s (X + m)²) < ∞` for every shift `m` once `2 c s < 1`
(`ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_add_sq`).

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 2.1.1 and
  its proof, pp. 50 and 55–56, and Theorem 2.1.2, p. 51.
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

/-- **Bounded variances from bounded paths.** A Gaussian field, centred or not, whose paths are
almost surely bounded has bounded variances. No countability is needed. -/
theorem bddAbove_range_variance_of_bddAbove_abs (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) :
    BddAbove (Set.range fun t ↦ Var[f t; P]) := by
  have := hf.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_three_div_four_lt_measure (f := fun t ω ↦ |f t ω|) hbdd
  refine ⟨(8 * n / 3) ^ 2 / (2 * π), ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  set v := Var[f t; P].toNNReal
  have hv : (v : ℝ) = Var[f t; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  rw [← hv]
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0, NNReal.coe_zero]
    positivity
  -- `N(m, v)` puts mass more than `3/4` on `[-n, n]`, and at most `2 n / √(2 π v)` there.
  have hlaw := (hf.hasGaussianLaw_eval t).hasLaw_gaussianReal
  have hle : 3 / 4 < 2 * n / √(2 * π * v) := by
    have hsub : P.real {ω | ∀ t, |f t ω| ≤ n} ≤ P.real {ω | |f t ω| ≤ n} :=
      measureReal_mono fun ω hω ↦ hω t
    refine hn.trans_le (hsub.trans ?_)
    have hI : {y : ℝ | |y| ≤ n} = Set.Icc (-(n : ℝ)) n := by
      ext; simp [abs_le]
    rw [hlaw.measureReal_eq (p := fun y ↦ |y| ≤ n) (hI ▸ measurableSet_Icc), hI]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((TauCeti.Probability.gaussianReal_Icc_le _ hv0 _ _).trans_eq ?_)
    rw [sub_neg_eq_add, ← two_mul]
  have hpos : 0 < √(2 * π * v) := Real.sqrt_pos.2 (by positivity)
  rw [lt_div_iff₀ hpos] at hle
  have hsq : (√(2 * π * v)) ^ 2 ≤ (8 * n / 3) ^ 2 :=
    pow_le_pow_left₀ hpos.le (by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The tail form of the Borell–TIS inequality follows from its sub-Gaussian form with variance
proxy `σ_T² = sup_T Var f(t)`. When the variances are unbounded, `σ_T²` is `0` in Lean and the
bound is `exp 0 = 1`, so the sub-Gaussian form is needed only for bounded variances. -/
private theorem measure_lt_le_of_hasSubgaussianMGF [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : BddAbove (Set.range fun t ↦ Var[f t; P]) →
      HasSubgaussianMGF Y (⨆ t, Var[f t; P]).toNNReal P) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < Y ω} ≤ ENNReal.ofReal (exp (-u ^ 2 / (2 * ⨆ t, Var[f t; P]))) := by
  by_cases hV : BddAbove (Set.range fun t ↦ Var[f t; P])
  · have h := (hY hV).measure_ge_le hu
    rw [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ variance_nonneg _ _)] at h
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 ?_
    exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)).trans h
  · rw [Real.iSup_of_not_bddAbove hV, mul_zero, div_zero, exp_zero, ENNReal.ofReal_one]
    exact prob_le_one

/-- Since `sup_T |g| = max (sup_T g) (sup_T (-g))`, for `α ≥ 0` the exponential square of
`sup_T |g|` is at most the sum of those of `sup_T g` and `sup_T (-g)`. -/
private theorem exp_mul_sq_iSup_abs_le [Nonempty T] {g : T → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (h₁ : BddAbove (Set.range g)) (h₂ : BddAbove (Set.range fun t ↦ -g t)) :
    exp (α * (⨆ t, |g t|) ^ 2) ≤ exp (α * (⨆ t, g t) ^ 2) + exp (α * (⨆ t, -g t) ^ 2) := by
  have hle : ⨆ t, |g t| ≤ max (⨆ t, g t) (⨆ t, -g t) := ciSup_le fun t ↦ by
    rw [abs_eq_max_neg]
    exact max_le_max (le_ciSup h₁ t) (le_ciSup h₂ t)
  have h0 : 0 ≤ ⨆ t, |g t| := Real.iSup_nonneg fun t ↦ abs_nonneg _
  have hexp {x : ℝ} (hx : ⨆ t, |g t| ≤ x) : exp (α * (⨆ t, |g t|) ^ 2) ≤ exp (α * x ^ 2) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hx 2) hα)
  rcases le_total (⨆ t, g t) (⨆ t, -g t) with h | h
  · rw [max_eq_right h] at hle
    exact (hexp hle).trans (le_add_of_nonneg_left (exp_pos _).le)
  · rw [max_eq_left h] at hle
    exact (hexp hle).trans (le_add_of_nonneg_right (exp_pos _).le)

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
  exact measure_lt_le_of_hasSubgaussianMGF (hf.hasSubgaussianMGF_iSup_sub_integral hbdd) hu

/-- **Exponential square integrability** (Adler–Taylor, Theorem 2.1.2). For a Gaussian field on a
countable set whose paths are almost surely bounded, centred or not, the supremum
`‖f‖ = sup_T |f|` satisfies `E exp (α ‖f‖²) < ∞` for every `α < 1 / (2 σ_T²)`, where
`σ_T² = sup_T Var f(t)` is finite by
`ProbabilityTheory.IsGaussianProcess.bddAbove_range_variance_of_bddAbove_abs`. The range of `α`
cannot be enlarged: for one standard normal variable `X`, `E exp (α X²)` is finite exactly when
`α < 1 / 2`. -/
theorem integrable_exp_mul_sq_iSup_abs (hf : IsGaussianProcess f P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) {α : ℝ}
    (hα : 2 * (⨆ t, Var[f t; P]) * α < 1) :
    Integrable (fun ω ↦ exp (α * (⨆ t, |f t ω|) ^ 2)) P := by
  have := hf.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp
  have hV := hf.bddAbove_range_variance_of_bddAbove_abs hbdd
  -- `sup_T |f| = max (sup_T f) (sup_T (-f))`, and both suprema are sub-Gaussian about their means
  -- with proxy `σ_T²`.
  have hf' : IsGaussianProcess (fun t ω ↦ -f t ω) P := by
    simpa using hf.smul fun _ ↦ (-1 : ℝ)
  have hbdd₁ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f t ω) := hbdd.mono fun ω ⟨b, hb⟩ ↦
    ⟨b, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hb ⟨t, rfl⟩)⟩
  have hbdd₂ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ -f t ω) := hbdd.mono fun ω ⟨b, hb⟩ ↦
    ⟨b, by rintro _ ⟨t, rfl⟩; exact (neg_le_abs _).trans (hb ⟨t, rfl⟩)⟩
  have hvar : (fun t ↦ Var[fun ω ↦ -f t ω; P]) = fun t ↦ Var[f t; P] :=
    funext fun t ↦ variance_fun_neg
  have hα' : 2 * ((⨆ t, Var[f t; P]).toNNReal : ℝ) * α < 1 := by
    rwa [Real.coe_toNNReal _ (Real.iSup_nonneg fun t ↦ variance_nonneg _ _)]
  have h₁ := (hf.hasSubgaussianMGF_iSup_sub_integral hbdd₁ hV).integrable_exp_mul_add_sq
    (∫ ω, ⨆ t, f t ω ∂P) hα'
  have h₂ := hf'.hasSubgaussianMGF_iSup_sub_integral hbdd₂ (hvar ▸ hV)
  rw [hvar] at h₂
  have h₂ := h₂.integrable_exp_mul_add_sq (∫ ω, ⨆ t, -f t ω ∂P) hα'
  simp only [sub_add_cancel] at h₁ h₂
  have hsup : AEMeasurable (fun ω ↦ ⨆ t, |f t ω|) P :=
    AEMeasurable.iSup fun t ↦ continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable t)
  have hmeas : AEStronglyMeasurable (fun ω ↦ exp (α * (⨆ t, |f t ω|) ^ 2)) P :=
    (Real.measurable_exp.comp_aemeasurable ((hsup.pow_const 2).const_mul α)).aestronglyMeasurable
  rcases le_or_gt α 0 with hα0 | hα0
  · refine Integrable.of_bound hmeas 1 (.of_forall fun _ ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hα0 (sq_nonneg _)
  refine (h₁.add h₂).mono' hmeas ?_
  filter_upwards [hbdd₁, hbdd₂] with ω hω₁ hω₂
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_mul_sq_iSup_abs_le hα0.le hω₁ hω₂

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
  have hsub (g : T → ℝ) : Set.range (fun t : D ↦ g t) ⊆ Set.range g :=
    Set.range_comp_subset_range Subtype.val g
  have h := (hf.restrict D).hasSubgaussianMGF_iSup_sub_integral
    (hbdd.mono fun ω h ↦ h.mono (hsub fun t ↦ f t ω)) (hV.mono (hsub fun t ↦ Var[f t; P]))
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
  have := hf.isProbabilityMeasure
  exact ((hf.hasSubgaussianMGF_iSup_sub_integral_of_continuous hcont hbdd hV).integrable.add
    (integrable_const (∫ ω, ⨆ t, f t ω ∂P))).congr (.of_forall fun _ ↦ sub_add_cancel _ _)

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
  exact measure_lt_le_of_hasSubgaussianMGF
    (hf.hasSubgaussianMGF_iSup_sub_integral_of_continuous hcont hbdd) hu

end Continuous

end ProbabilityTheory.IsGaussianProcess
