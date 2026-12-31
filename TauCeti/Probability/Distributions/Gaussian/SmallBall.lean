/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Small-ball bounds for real Gaussian laws

Because `gaussianPDFReal μ v` never exceeds its value `(√(2 * π * v))⁻¹` at the mean, every
nondegenerate real Gaussian law `gaussianReal μ v` (`v ≠ 0`) is dominated by `(√(2 * π * v))⁻¹`
times Lebesgue measure. Specializing to intervals and `ℓ^∞` boxes gives small-ball
(anti-concentration) estimates for one-dimensional real Gaussian laws and finite products of
independent Gaussian coordinates. In the other direction, since the density decreases with the
distance to the mean, the mass of an interval `[x - δ, x + δ]` is at least its length times the
density at its point farthest from the mean; this is the local estimate behind lower bounds for
Gaussian probabilities of small balls, as in large deviations of Gaussian laws with vanishing
variance.

At the degenerate boundary `v = 0`, `gaussianReal μ 0` is `Measure.dirac μ`, which assigns mass `1`
to `{μ}` while `volume {μ} = 0`; the positive-variance hypothesis `v ≠ 0` is therefore sharp.

## Main statements

* `TauCeti.Probability.gaussianReal_apply_le` — Lebesgue domination
  `gaussianReal μ v s ≤ ENNReal.ofReal (√(2 * π * v))⁻¹ * volume s` for `v ≠ 0`.
* `TauCeti.Probability.measureReal_gaussianReal_le` — real-valued counterpart for sets of finite
  Lebesgue measure.
* `TauCeti.Probability.gaussianReal_Icc_le`, `TauCeti.Probability.gaussianReal_closedBall_le`, and
  `TauCeti.Probability.gaussianReal_Icc_neg_le` — interval and symmetric small-ball bounds
  `gaussianReal μ v [x - r, x + r] ≤ ENNReal.ofReal (√(2 / (π * v)) * r)`.
* `TauCeti.Probability.ofReal_mul_le_gaussianReal_Icc` — the lower small-ball bound: the mass of
  `[x - δ, x + δ]` is at least `2δ` times the density at distance `|x - μ| + δ` from the mean.
* `TauCeti.Probability.pi_gaussianReal_forall_abs_sub_le_le` and
  `TauCeti.Probability.pi_gaussianReal_zero_one_forall_abs_le_le` — `ℓ^∞` box small-ball bounds for
  product Gaussian measures over a finite index type.
* `TauCeti.Probability.pi_gaussianReal_abs_sub_le_le` — the small-ball bound for the difference of
  two coordinates of a product Gaussian measure.
* `ProbabilityTheory.HasLaw.measure_abs_sub_le_le_of_gaussianReal`,
  `ProbabilityTheory.HasLaw.measure_forall_abs_sub_le_le_of_pi_gaussianReal`, and
  `ProbabilityTheory.HasLaw.measure_forall_abs_le_le_of_pi_gaussianReal_zero_one` — random-variable
  small-ball bounds under `HasLaw`.
* `ProbabilityTheory.bddAbove_range_variance_of_bddAbove_abs` — a family of real Gaussian random
  variables whose paths are almost surely bounded in absolute value has bounded variances.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- At nonzero variance, `gaussianReal μ v` is dominated by `(√(2 * π * v))⁻¹` times Lebesgue
measure on every subset of `ℝ` (measurable or not). The hypothesis `v ≠ 0` is required because
`gaussianReal μ 0 = Measure.dirac μ` gives mass `1` to the Lebesgue-null singleton `{μ}`. -/
theorem gaussianReal_apply_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal μ v s ≤ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s := by
  rw [gaussianReal_apply μ hv s]
  calc
    ∫⁻ x in s, gaussianPDF μ v x
      ≤ ∫⁻ _ in s, ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ :=
        lintegral_mono fun x ↦ gaussianPDF_le μ v x
    _ = ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s := by
        rw [lintegral_const, Measure.restrict_apply_univ]

/-- Real-valued Lebesgue domination for `gaussianReal μ v` on sets of finite Lebesgue measure.
Finiteness `volume s ≠ ∞` is required because `volume.real Set.univ = 0` while
`(gaussianReal μ v).real Set.univ = 1`. -/
theorem measureReal_gaussianReal_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : volume s ≠ ∞) :
    (gaussianReal μ v).real s ≤ (√(2 * π * (v : ℝ)))⁻¹ * volume.real s := by
  have htop : ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have h := ENNReal.toReal_mono htop (gaussianReal_apply_le μ hv s)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- Small-ball bound for `gaussianReal μ v` on any closed interval `[a, b]` (when `b < a`, both
sides vanish). -/
theorem gaussianReal_Icc_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    gaussianReal μ v (Icc a b) ≤ ENNReal.ofReal ((b - a) / √(2 * π * (v : ℝ))) := by
  calc
    gaussianReal μ v (Icc a b)
      ≤ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume (Icc a b) :=
        gaussianReal_apply_le μ hv (Icc a b)
    _ = ENNReal.ofReal ((b - a) / √(2 * π * (v : ℝ))) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

/-- Small-ball bound for `gaussianReal μ v` (`v ≠ 0`) on any closed ball `[x - r, x + r]`:
the mass is at most `√(2 / (π * v)) * r` (and `0` when `r ≤ 0`), uniformly in the center `x` and
mean `μ`. -/
theorem gaussianReal_closedBall_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x r : ℝ) :
    gaussianReal μ v (Metric.closedBall x r) ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  have : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hconst : (2 : ℝ) * r / √(2 * π * (v : ℝ)) = √(2 / (π * (v : ℝ))) * r := by
    have hsqrt : √(2 / (π * (v : ℝ))) = 2 / √(2 * π * (v : ℝ)) := by
      have harg : (2 : ℝ) / (π * (v : ℝ)) = (2 : ℝ) ^ 2 / (2 * π * (v : ℝ)) := by
        field_simp
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
    rw [hsqrt, div_mul_eq_mul_div]
  rw [Real.closedBall_eq_Icc]
  refine (gaussianReal_Icc_le μ hv (x - r) (x + r)).trans_eq ?_
  rw [← hconst]
  congr 1
  ring

/-- Symmetric small-ball bound for `gaussianReal μ v` (`v ≠ 0`) on `[-r, r]`. -/
theorem gaussianReal_Icc_neg_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal μ v (Icc (-r) r) ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  simpa [Real.closedBall_eq_Icc] using gaussianReal_closedBall_le μ hv 0 r

/-- Symmetric small-ball bound for the standard Gaussian law `gaussianReal 0 1` on `[-r, r]`. -/
theorem gaussianReal_zero_one_Icc_neg_le (r : ℝ) :
    gaussianReal 0 1 (Icc (-r) r) ≤ ENNReal.ofReal (√(2 / π) * r) := by
  simpa using gaussianReal_Icc_neg_le 0 one_ne_zero r

/-- Lower small-ball bound: the mass of `gaussianReal μ v` on `[x - δ, x + δ]` is at least the
length `2δ` of the interval times the Gaussian density at distance `|x - μ| + δ` from the mean,
written with the centred density `gaussianPDFReal 0 v`. -/
theorem ofReal_mul_le_gaussianReal_Icc (μ x : ℝ) (v : ℝ≥0) (δ : ℝ) :
    ENNReal.ofReal (gaussianPDFReal 0 v (|x - μ| + δ) * (2 * δ)) ≤
      gaussianReal μ v (Icc (x - δ) (x + δ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hvol : volume (Icc (x - δ) (x + δ)) = ENNReal.ofReal (2 * δ) := by
    simpa only [Real.closedBall_eq_Icc] using Real.volume_closedBall x δ
  rw [gaussianReal_of_var_ne_zero μ hv, withDensity_apply _ measurableSet_Icc,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← hvol, ← setLIntegral_const]
  refine setLIntegral_mono (measurable_gaussianPDF μ v) fun y hy => ?_
  rw [← Real.closedBall_eq_Icc] at hy
  have hy' : |y - μ| ≤ |x - μ| + δ := by
    calc |y - μ| ≤ |y - x| + |x - μ| := abs_sub_le y x μ
      _ ≤ δ + |x - μ| := by
        gcongr
        exact Real.dist_eq y x ▸ Metric.mem_closedBall.1 hy
      _ = |x - μ| + δ := add_comm _ _
  -- Centre the density; by evenness it depends only on `|y - μ|`, where it is decreasing.
  have hpdf : gaussianPDFReal μ v y = gaussianPDFReal 0 v |y - μ| := by
    rw [← zero_add μ, ← gaussianPDFReal_sub, zero_add]
    rcases abs_choice (y - μ) with h | h
    · rw [h]
    · rw [h, gaussianPDFReal_zero_neg]
  simp only [gaussianPDF_def, hpdf]
  exact ENNReal.ofReal_le_ofReal
    (antitoneOn_gaussianPDFReal 0 v (abs_nonneg _) ((abs_nonneg _).trans hy') hy')

/-- Small-ball bound for an `ℓ^∞` box under a finite product of nondegenerate real Gaussian laws. -/
theorem pi_gaussianReal_forall_abs_sub_le_le {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x r : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) {y | ∀ i, |y i - x i| ≤ r i} ≤
      ∏ i, ENNReal.ofReal (√(2 / (π * (v i : ℝ))) * r i) := by
  have hset : {y : ι → ℝ | ∀ i, |y i - x i| ≤ r i} =
      Set.univ.pi fun i ↦ Metric.closedBall (x i) (r i) := by
    ext y
    simp [Metric.mem_closedBall, Real.dist_eq]
  rw [hset, Measure.pi_pi]
  exact Finset.prod_le_prod fun i _ ↦ gaussianReal_closedBall_le (μ i) (hv i) (x i) (r i)

/-- Cube small-ball bound for a finite product of standard Gaussian laws `gaussianReal 0 1`:
the `ℓ^∞` ball of radius `r` has measure at most `(√(2 / π) * r) ^ |ι|`. -/
theorem pi_gaussianReal_zero_one_forall_abs_le_le (ι : Type*) [Fintype ι] (r : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) {y | ∀ i, |y i| ≤ r} ≤
      ENNReal.ofReal (√(2 / π) * r) ^ Fintype.card ι := by
  simpa using pi_gaussianReal_forall_abs_sub_le_le (ι := ι) (fun _ ↦ 0) (fun _ ↦ one_ne_zero)
    (fun _ ↦ 0) (fun _ ↦ r)

/-- **Small-ball bound for the difference of two independent Gaussian coordinates.** Under a product
of real Gaussian laws whose variances `v i` and `v j` at `i ≠ j` are not both zero, the probability
that `|x i - x j| ≤ r` is at most `√(2 / (π (v i + v j))) r`, uniformly in the means. -/
theorem pi_gaussianReal_abs_sub_le_le {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) {i j : ι}
    (hij : i ≠ j) (hv : v i + v j ≠ 0) (r : ℝ) :
    Measure.pi (fun k ↦ gaussianReal (m k) (v k)) {x | |x i - x j| ≤ r} ≤
      ENNReal.ofReal (√(2 / (π * (v i + v j : ℝ≥0))) * r) := by
  classical
  have hset : {x : ι → ℝ | |x i - x j| ≤ r} =
      (fun x ↦ (Pi.single i 1 - Pi.single j 1 : ι → ℝ) ⬝ᵥ x) ⁻¹' Icc (-r) r := by
    ext x
    simp [sub_dotProduct, abs_le]
  have hvar : ∑ k, v k * ‖(Pi.single i 1 - Pi.single j 1 : ι → ℝ) k‖₊ ^ 2 = v i + v j := by
    rw [Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
    simp [hij, hij.symm]
  rw [hset, ← Measure.map_apply (by fun_prop) measurableSet_Icc, map_dotProduct_pi_gaussianReal,
    hvar]
  exact gaussianReal_Icc_neg_le _ hv r

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Small-ball bound for a real random variable with law `gaussianReal μ v` (`v ≠ 0`), uniformly
in the center `x`. -/
theorem measure_abs_sub_le_le_of_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (hv : v ≠ 0) (x r : ℝ) :
    P {ω | |X ω - x| ≤ r} ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  have hset : {y : ℝ | |y - x| ≤ r} = Metric.closedBall x r := by
    ext y
    simp [Metric.mem_closedBall, Real.dist_eq]
  have hmeas : MeasurableSet {y : ℝ | |y - x| ≤ r} := by
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet
  rw [hX.measure_eq hmeas, hset]
  exact gaussianReal_closedBall_le μ hv x r

/-- Box small-ball bound for a random vector whose coordinates have independent nondegenerate real
Gaussian laws `gaussianReal (μ i) (v i)`. -/
theorem measure_forall_abs_sub_le_le_of_pi_gaussianReal {ι : Type*} [Fintype ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hX : HasLaw X (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) P)
    (hv : ∀ i, v i ≠ 0) (x r : ι → ℝ) :
    P {ω | ∀ i, |X ω i - x i| ≤ r i} ≤
      ∏ i, ENNReal.ofReal (√(2 / (π * (v i : ℝ))) * r i) := by
  have hmeas : MeasurableSet {y : ι → ℝ | ∀ i, |y i - x i| ≤ r i} :=
    MeasurableSet.univ_pi' (t := fun i ↦ {z : ℝ | |z - x i| ≤ r i}) fun i ↦
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
  rw [hX.measure_eq hmeas]
  exact pi_gaussianReal_forall_abs_sub_le_le μ hv x r

/-- Cube small-ball bound for a random vector whose coordinates are independent standard Gaussians:
`P(∀ i, |X ω i| ≤ r) ≤ (√(2 / π) * r) ^ |ι|`. -/
theorem measure_forall_abs_le_le_of_pi_gaussianReal_zero_one {ι : Type*} [Fintype ι]
    {X : Ω → ι → ℝ} (hX : HasLaw X (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (r : ℝ) :
    P {ω | ∀ i, |X ω i| ≤ r} ≤ ENNReal.ofReal (√(2 / π) * r) ^ Fintype.card ι := by
  simpa using hX.measure_forall_abs_sub_le_le_of_pi_gaussianReal (fun _ ↦ one_ne_zero)
    (fun _ ↦ 0) (fun _ ↦ r)

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory

/-- **Bounded variances from bounded paths.** A family of Gaussian random variables, centred or
not and not necessarily jointly Gaussian, whose paths are almost surely bounded in absolute value
has bounded variances. No countability is needed. -/
theorem bddAbove_range_variance_of_bddAbove_abs {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : T → Ω → ℝ} (hf : ∀ t, HasGaussianLaw (f t) P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ |f t ω|)) :
    BddAbove (Set.range fun t ↦ Var[f t; P]) := by
  cases isEmpty_or_nonempty T
  · simp
  have := (hf (Classical.arbitrary T)).isProbabilityMeasure
  -- Some level `n` bounds the whole path with probability more than `1 / 2`.
  have hhalf : ENNReal.ofReal (1 / 2) < P Set.univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    norm_num
  obtain ⟨n, hn⟩ := ((TauCeti.tendsto_measure_setOf_forall_le_natCast hbdd).eventually
    (lt_mem_nhds hhalf)).exists
  refine ⟨8 * n ^ 2 / π, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  set v := Var[f t; P].toNNReal
  have hv : (v : ℝ) = Var[f t; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  rw [← hv]
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0, NNReal.coe_zero]
    positivity
  -- The small-ball bound for `[-n, n]` then reads `1 / 2 < √(2 / (π v)) n`.
  have hball := (hf t).hasLaw_gaussianReal.measure_abs_sub_le_le_of_gaussianReal hv0 0 n
  simp only [sub_zero] at hball
  have hsub : {ω | ∀ t, |f t ω| ≤ n} ⊆ {ω | |f t ω| ≤ n} := fun ω hω ↦ hω t
  have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1
    (hn.trans_le ((measure_mono hsub).trans hball))
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv0)
  rw [← Real.sqrt_mul_self n.cast_nonneg, ← Real.sqrt_mul (by positivity),
    Real.lt_sqrt (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hlt
  rw [le_div_iff₀ pi_pos]
  linarith

end ProbabilityTheory
