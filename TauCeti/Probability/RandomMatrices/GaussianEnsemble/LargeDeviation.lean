/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Principle
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.Nat.Factorial.SuperFactorial
import TauCeti.Probability.Distributions.BetaGas.OneParticle

/-!
# Large deviations of the GOE and GUE empirical spectral measures

For `β = 1` (GOE) and `β = 2` (GUE), the empirical spectral measure of the matrix
`TauCeti.Probability.gaussianEnsemble β N g` built from independent standard Gaussian coordinates
`g` has the law of the empirical measure of the Gaussian beta gas of `N` particles with potential
`x ² / 2`: its eigenvalues in uniformly random order form the Hermite beta ensemble
(`TauCeti.Probability.map_spectralMeasure_gaussianEnsemble`), which is that gas
(`TauCeti.Probability.betaGasMeasure_quadratic_eq_hermite`); together these give
`TauCeti.Probability.hasLaw_spectralMeasure_gaussianEnsemble`. The large deviation principle of the
Gaussian beta gas (`TauCeti.Probability.hasLDP_betaGasMeasure_sq_div_two`) therefore transfers to
the spectral measures: at speed `N²` they satisfy the large deviation principle with the good rate
function `(β / 2) (E_V(μ) - 3 / 4)` for `V x = x ^ 2 / 2`, which vanishes only at the standard
semicircle law (Anderson–Guionnet–Zeitouni, Theorem 2.6.1).

Since the probabilities of leaving a neighbourhood of the semicircle law decay like `exp (-c N²)`,
the Borel–Cantelli lemma gives the semicircle law almost surely for the spectral measures of
matrices `gaussianEnsemble β (n + 1) (G n)` built on one probability space from arrays `G n` with
independent standard Gaussian coordinates, whatever the joint law of the arrays `G n` for
different `n`.

For `β = 1, 2` the largest eigenvalue `λ_max` has the law of the largest particle of the Gaussian
beta gas (`TauCeti.Probability.hasLaw_iSup_eigenvalues_gaussianEnsemble`), so the left-tail bounds
for the gas transfer to it. For `x < 2`, the event `λ_max ≤ x` puts every eigenvalue in
`(-∞, x]`, so the spectral measure does not charge `(x, ∞)`, which the semicircle law charges; the
event therefore has probability at most `exp (-c N²)`. Conversely, sampling the eigenvalues from a
measure `μ` with a bounded density carried by `(-∞, x]` shows that the probability is at least
`exp (-(β / 2) N² (E_V(μ) - 3 / 4) + o(N²))`, on the same scale `N²` when `E_V(μ)` is finite. At
the speed `N` of the largest-eigenvalue principle (Anderson–Guionnet–Zeitouni, Theorem 2.6.6),
whose rate `TauCeti.Probability.gaussianLargestEigenvalueRate β` is `+∞` below `2`, the normalized
logarithms `N⁻¹ log P(λ_max ≤ x)` therefore tend to `-∞`.

For the right tail, the largest eigenvalue is at least `x` only if some particle of the gas is, so
splitting one particle off the gas bounds `P(λ_max ≥ x)` by `N` times an integral over `[x, ∞)` of
the one-particle density, written with the `(N - 1)`-particle Gaussian gas. The normalizing
constant of that density is the ratio `Z'ₙ / Z_N` of the partition function of the `n`-particle gas
with potential `((n + 1) / n) s² / 2` to that of the `N = n + 1`-particle Gaussian gas. At `β = 2`
both partition functions are explicit (`TauCeti.Probability.hermiteBetaPartition_two`), and
Stirling's formula gives `N⁻¹ log (Z'ₙ / Z_N) → 1 = β / 2` (Anderson–Guionnet–Zeitouni,
Lemma 2.6.7, at `β = 2`).

## Main results

* `TauCeti.Probability.hasLDP_map_spectralMeasure_gaussianEnsemble`: the large deviation principle
  for the laws of the GOE and GUE spectral measures.
* `TauCeti.Probability.hasLDP_map_spectralMeasure_gaussianEnsemble_of_hasLaw`: the same principle
  for matrices built from arrays with independent standard Gaussian coordinates on any probability
  space.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw`: the almost sure
  semicircle law for such matrices on one probability space, for any coupling of the arrays and
  every `β` (for `β ≠ 1`, `gaussianEnsemble β` is the GUE).
* `TauCeti.Probability.ae_forall_eventually_lt_card_eigenvalues₀_gaussianEnsemble`: almost surely
  the number of eigenvalues in every open set that meets `(-2, 2)` tends to infinity.
* `TauCeti.Probability.exists_eventually_map_iSup_eigenvalues_gaussianEnsemble_Iic_le`: for
  `x < 2`, the largest eigenvalue is at most `x` with probability at most `exp (-c N²)`.
* `TauCeti.Probability.le_liminf_map_iSup_eigenvalues_gaussianEnsemble_Iic`: conversely, this
  probability is at least `exp (-(β / 2) N² (E_V(μ) - 3 / 4) + o(N²))` for every measure `μ` with
  a bounded density and finite second moment that does not charge `(x, ∞)`.
* `TauCeti.Probability.tendsto_log_map_iSup_eigenvalues_gaussianEnsemble_Iic`: the lower-tail
  half of the largest-eigenvalue principle at speed `N`, where the rate is `+∞` below `2`.
* `TauCeti.Probability.map_iSup_eigenvalues_gaussianEnsemble_Ici_le_lintegral`: the one-particle
  bound on the right tail of the largest eigenvalue.
* `TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div_two`: at `β = 2`, the
  normalized ratio `N⁻¹ log (Z'ₙ / Z_N)` of the partition functions in that bound tends to `1`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2, Theorem 2.6.1, Theorem 2.6.6 and Lemma 2.6.7.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Large deviations of the GOE and GUE spectral measures** (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1). For `β = 1` (GOE) and `β = 2` (GUE), the laws of the empirical spectral measures of
`TauCeti.Probability.gaussianEnsemble β N g`, for arrays `g` of independent standard Gaussian
coordinates and `N = n + 1`, satisfy the large deviation principle at inverse speed `N⁻²` with the
good rate function `(β / 2) (E_V(μ) - 3 / 4)` for `V x = x ^ 2 / 2`, which vanishes only at the
standard semicircle law. -/
theorem hasLDP_map_spectralMeasure_gaussianEnsemble (hβ : β = 1 ∨ β = 2) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1).map
        fun g ↦ (gaussianEnsemble β (n + 1) g).spectralMeasure
          (isHermitian_gaussianEnsemble β (n + 1) g))
      (fun μ ↦ ENNReal.ofReal ((β : ℝ) / 2) *
        (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal) :=
  (hasLDP_betaGasMeasure_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num)).congr
    (.of_forall fun _ ↦ (hasLaw_spectralMeasure_gaussianEnsemble hβ HasLaw.id).map_eq.symm)

/-- **Large deviations of the GOE and GUE spectral measures on a probability space**
(Anderson–Guionnet–Zeitouni, Theorem 2.6.1). For `β = 1` (GOE) and `β = 2` (GUE), if each array
`G n` has independent standard Gaussian coordinates, the laws of the empirical spectral measures of
`TauCeti.Probability.gaussianEnsemble β (n + 1) (G n)` satisfy the large deviation principle at
inverse speed `(n + 1)⁻²` with the good rate function `(β / 2) (E_V(μ) - 3 / 4)` for
`V x = x ^ 2 / 2`. -/
theorem hasLDP_map_spectralMeasure_gaussianEnsemble_of_hasLaw (hβ : β = 1 ∨ β = 2)
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ P.map fun ω ↦ (gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω)))
      (fun μ ↦ ENNReal.ofReal ((β : ℝ) / 2) *
        (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal) :=
  (hasLDP_map_spectralMeasure_gaussianEnsemble hβ).congr (.of_forall fun n ↦
    (hasLaw_spectralMeasure_gaussianEnsemble hβ HasLaw.id).map_eq.trans
      (hasLaw_spectralMeasure_gaussianEnsemble hβ (hG n)).map_eq.symm)

/-- **Almost sure semicircle law for the GOE and GUE on one probability space.** If each array
`G n` on one probability space has independent standard Gaussian coordinates, then almost surely
the empirical spectral measures of `TauCeti.Probability.gaussianEnsemble β (n + 1) (G n)` converge
weakly to the standard semicircle law. This holds for every `β`, since `gaussianEnsemble β` is the
GOE for `β = 1` and the GUE `gaussianEnsemble 2` otherwise. No relation between the arrays for
different `n` is assumed: the large deviation bounds `exp (-c (n + 1)²)` are summable, so the
Borel–Cantelli lemma applies whatever the coupling. -/
theorem ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω))) atTop
      (𝓝 (semicircleReal 0 1).toProbabilityMeasure) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  exact ae_tendsto_of_hasLaw_map_empiricalMeasureOfFintype (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (fun _ h ↦ isMinOn_logarithmicEnergy_sq_div_two_iff.1 h) fun n ↦
      hasLaw_spectralMeasure_gaussianEnsemble hβ (hG n)

/-- **The bulk of the GOE and GUE fills up.** If each array `G n` on one probability space has
independent standard Gaussian coordinates, then almost surely every open set that meets `(-2, 2)`
eventually contains more than `r` eigenvalues of `gaussianEnsemble β N (G n)`, `N = n + 1`, for
every `r`. The eigenvalues are counted with multiplicity. -/
theorem ae_forall_eventually_lt_card_eigenvalues₀_gaussianEnsemble
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ (V : Set ℝ) [DecidablePred (· ∈ V)], IsOpen V → (V ∩ Set.Ioo (-2) 2).Nonempty →
      ∀ r : ℕ, ∀ᶠ n in atTop, r < Finset.card
        {j | (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀ j ∈ V} := by
  filter_upwards [ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw (β := β) hG]
    with ω hω V _ hV ⟨x, hx⟩ r
  refine eventually_lt_card_eigenvalues₀_mem_of_tendsto_spectralMeasure hω hV ?_
  -- The support `[-2, 2]` of the semicircle law contains infinitely many points of `V`.
  rw [((infinite_of_mem_nhds x ((hV.inter isOpen_Ioo).mem_nhds hx)).mono
    (Set.inter_subset_inter_right V fun y hy ↦ ?_)).encard_eq]
  · exact ENat.natCast_lt_top r
  · simpa using Set.Ioo_subset_Icc_self hy

/-- **The left tail of the GOE and GUE largest eigenvalue at speed `N²`.** Let each array `G n`
have independent standard Gaussian coordinates. For `x < 2` there is `c > 0` such that the largest
eigenvalue of `gaussianEnsemble β N (G n)`, `N = n + 1`, is at most `x` with probability
eventually at most `exp (-c N²)`. On this event the empirical spectral measure does not charge
`(x, ∞)`, while the semicircle law does, since `2` lies in its support: the event is a large
deviation of the spectral measure, at speed `N²`. This holds for every `β`, since
`gaussianEnsemble β` is the GOE for `β = 1` and the GUE `gaussianEnsemble 2` otherwise. -/
theorem exists_eventually_map_iSup_eigenvalues_gaussianEnsemble_Iic_le
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {x : ℝ} (hx : x < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
          (Set.Iic x) ≤ ENNReal.ofReal (Real.exp (-c * ((n + 1 : ℝ) ^ 2))) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  obtain ⟨c, hc, h⟩ := exists_eventually_betaGasMeasure_forall_le_le (β := β) (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (integrable_exp_neg_mul_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num))
    (pos_apply_Ioi_of_isMinOn_logarithmicEnergy_sq_div_two hx)
  refine ⟨c, hc, h.mono fun n hn ↦ ?_⟩
  rw [(hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq,
    Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Iic]
  exact (measure_mono fun y hy ↦ (ciSup_le_iff (Set.finite_range _).bddAbove).1 hy).trans hn

/-- **The left tail of the GOE and GUE largest eigenvalue at speed `N²`: the lower bound.** For
`β = 1` (GOE) and `β = 2` (GUE), let each array `G n` have independent standard Gaussian
coordinates, and let a probability measure `μ ≤ c • volume`, for a finite `c`, have finite second
moment and not charge `(x, ∞)`. Then the largest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at most `x` with probability at least
`exp (-(β / 2) N² (E_V(μ) - 3 / 4) + o(N²))` for `V x = x ^ 2 / 2`. With
`TauCeti.Probability.exists_eventually_map_iSup_eigenvalues_gaussianEnsemble_Iic_le`, for `x < 2`
this places the left tail of the largest eigenvalue on the exponential scale `N²` whenever such a
`μ` has finite energy. -/
theorem le_liminf_map_iSup_eigenvalues_gaussianEnsemble_Iic (hβ : β = 1 ∨ β = 2)
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {x : ℝ}
    {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : (μ : Measure ℝ) ≤ c • volume)
    (hμ2 : Integrable (fun y : ℝ ↦ y ^ 2 / 2) μ) (hμx : (μ : Measure ℝ) (Set.Ioi x) = 0) :
    -((ENNReal.ofReal ((β : ℝ) / 2) * (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ -
        ((3 / 4 : ℝ) : EReal)).toENNReal : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
          (Set.Iic x))) atTop := by
  have h := le_liminf_betaGasMeasure_forall_le (β := β) (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (integrable_exp_neg_mul_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num)) hc hμ hμ2 hμx
  rw [logarithmicEnergyRate_def, iInf_logarithmicEnergy_sq_div_two] at h
  refine h.trans (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ ?_))
  rw [(hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq,
    Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Iic]
  exact measure_mono fun y hy ↦ ciSup_le hy

/-- **The left tail of the GOE and GUE largest eigenvalue at speed `N`.** For arrays `G n` with
independent standard Gaussian coordinates and `x < 2`, the normalized logarithms
`N⁻¹ log P(λ_max ≤ x)` of the largest eigenvalue of `gaussianEnsemble β N (G n)`, `N = n + 1`,
tend to `-∞`. This is the lower-tail half of the largest-eigenvalue large deviation principle
(Anderson–Guionnet–Zeitouni, Theorem 2.6.6), whose rate
`TauCeti.Probability.gaussianLargestEigenvalueRate β` is `+∞` below `2`; it holds since these
probabilities even decay at speed `N²`. As `gaussianEnsemble β` is the GUE for `β ≠ 1`, it holds
for every `β`. -/
theorem tendsto_log_map_iSup_eigenvalues_gaussianEnsemble_Iic
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {x : ℝ} (hx : x < 2) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
          (Set.Iic x))) atTop (𝓝 ⊥) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  have hlaw := fun n ↦ (hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq
  simp only [hlaw]
  exact tendsto_log_map_iSup_betaGasMeasure_Iic (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (integrable_exp_neg_mul_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num))
    (pos_apply_Ioi_of_isMinOn_logarithmicEnergy_sq_div_two hx)

/-- **The right tail of the GOE and GUE largest eigenvalue: the one-particle bound**
(Anderson–Guionnet–Zeitouni, proof of Theorem 2.6.6). For `β = 1` (GOE) and `β = 2` (GUE) and
an array `G` with independent standard Gaussian coordinates, the largest eigenvalue of
`gaussianEnsemble β (n + 1) G` is at least `x` with probability at most
`(n + 1) ∫_x^∞ (Z' / Z) exp (-(β (n + 1) / 4) t²) E[∏ⱼ |t - √(n / (n + 1)) yⱼ|^β] dt`. Here `Z` is
the partition function of the `(n + 1)`-particle Gaussian beta gas, `Z'` that of the `n`-particle
gas with potential `((n + 1) / n) s² / 2`, and `E` the expectation under the `n`-particle Gaussian
beta gas. -/
theorem map_iSup_eigenvalues_gaussianEnsemble_Ici_le_lintegral (hβ : β = 1 ∨ β = 2) {n : ℕ}
    {G : Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (x : ℝ) :
    (P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G ω)).eigenvalues i)
        (Set.Ici x) ≤ (n + 1) * ∫⁻ t in Set.Ici x,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            Real.exp (-(β * (n + 1) / 2) * (t ^ 2 / 2))) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - √(n / (n + 1)) * y j| ^ (β : ℝ))
          ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
  rw [(hasLaw_iSup_eigenvalues_gaussianEnsemble hβ hG).map_eq,
    Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Ici]
  refine (measure_mono fun y hy ↦ ?_).trans
    (betaGasMeasure_sq_div_two_setOf_exists_mem_le_lintegral
      (by rcases hβ with rfl | rfl <;> norm_num) (Set.Ici x))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := y)
  exact ⟨i, hi ▸ hy⟩

open Real in
/-- The normalized ratio of partition functions at `β = 2` in closed form:
`log (Z'ₙ / Z_N) = N - log N - log s_N - log (4π) / 2` with `N = n + 1` and `s_N` the Stirling
sequence `N! / (√(2N) (N / e)^N)`. -/
private theorem log_betaGasPartitionFunction_sq_div_two_div_two (n : ℕ) :
    log (betaGasPartitionFunction n 2 (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) 2 (fun s ↦ s ^ 2 / 2)) =
      (n + 1) - log (n + 1) - log (Stirling.stirlingSeq (n + 1)) - log (4 * π) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `Z'₀ / Z₁ = (√(2π))⁻¹` and `s₁ = e / √2`.
    have hZ : betaGasPartitionFunction 0 2 (fun s ↦ ((0 : ℕ) + 1) / (0 : ℕ) * (s ^ 2 / 2)) /
        betaGasPartitionFunction 1 2 (fun s ↦ s ^ 2 / 2) = (√(2 * π))⁻¹ := by
      rw [betaGasPartitionFunction_const_mul_sq_div_two,
        betaGasPartitionFunction_quadratic_eq_hermite,
        betaGasPartitionFunction_quadratic_eq_hermite, hermiteBetaPartition_two,
        hermiteBetaPartition_two]
      norm_num
    rw [hZ, Nat.cast_zero, zero_add, Stirling.stirlingSeq_one, log_inv, log_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by positivity),
      log_sqrt zero_le_two, log_mul two_ne_zero pi_pos.ne', show (4 : ℝ) * π = 2 ^ 2 * π by ring,
      log_mul (by positivity) pi_pos.ne', Real.log_pow]
    push_cast
    ring
  have hn0 : (0 : ℝ) < n := by positivity
  have hZn := hermiteBetaPartition_pos two_pos n
  have hZn1 := hermiteBetaPartition_pos two_pos (n + 1)
  have hst := Stirling.log_stirlingSeq_formula (n + 1)
  have hexp : ((n : ℝ) + 2 * (n.choose 2 : ℕ)) / 2 = n ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    ring
  rw [betaGasPartitionFunction_const_mul_sq_div_two, betaGasPartitionFunction_quadratic_eq_hermite,
    betaGasPartitionFunction_quadratic_eq_hermite, hexp,
    log_div (by positivity) hZn1.ne', log_mul (by positivity) hZn.ne', log_rpow (by positivity),
    log_div hn0.ne' (by positivity), log_hermiteBetaPartition_two n,
    log_hermiteBetaPartition_two (n + 1), Nat.superFactorial_succ, Nat.cast_mul,
    log_mul (x := ((n + 1).factorial : ℝ)) (y := (n.superFactorial : ℝ)) (by positivity)
      (by exact_mod_cast (Nat.superFactorial_pos n).ne')]
  rw [Nat.cast_add_one, log_mul two_ne_zero (by positivity), log_div (by positivity)
    (exp_pos 1).ne', log_exp] at hst
  have h4 : log (4 * π) = log 2 + log (2 * π) := by
    rw [← log_mul two_ne_zero (by positivity), ← mul_assoc]
    norm_num
  rw [h4]
  push_cast
  linear_combination hst

open Real in
/-- **The normalized ratio of partition functions at `β = 2`** (Anderson, Guionnet and Zeitouni,
Lemma 2.6.7, at `β = 2`). For the partition function `Z_N` of the Gaussian beta gas of `N = n + 1`
particles at `β = 2` and the partition function `Z'ₙ` of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`, `N⁻¹ log (Z'ₙ / Z_N) → 1 = β / 2`. Both are explicit
(`TauCeti.Probability.hermiteBetaPartition_two`), and Stirling's formula evaluates the limit. -/
theorem tendsto_log_betaGasPartitionFunction_sq_div_two_div_two :
    Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n 2 (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) 2 (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ log (Stirling.stirlingSeq (n + 1))) atTop (𝓝 (log √π)) :=
    ((continuousAt_log (by positivity)).tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hlogN : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hN
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlogN).sub (hs.div_atTop hN)).sub
    ((tendsto_const_nhds (x := log (4 * π) / 2)).div_atTop hN)
  rw [sub_zero, sub_zero, sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [log_betaGasPartitionFunction_sq_div_two_div_two n]
  field_simp

end TauCeti.Probability
