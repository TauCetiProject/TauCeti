/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.Moments.Variance

/-!
# The supercritical Galton–Watson martingale and `L²` convergence

Let `ν` be an offspring law on `ℕ` with mean `m = ∫ k, (k : ℝ) ∂ν` and variance `σ²`. For a
Galton–Watson process `Z` with offspring law `ν`, the normalized generation sizes
`W n = (Z n : ℝ) / m ^ n` form a nonnegative martingale whenever `0 < m < ∞`.

When `ν` has a finite second moment and is supercritical (`1 < m`), the second moments of `W n`
are uniformly bounded by `1 + σ² / (m (m - 1))`. Because martingale increments are orthogonal in
`L²`, the distances `‖W k - W n‖_{L²}` decay geometrically at rate `m ^ (-n / 2)`. Completeness
of `L²` and summability of these `L²` errors yield a square-integrable limit `W` to which `W n`
converges both in `L²` and almost surely, with `E[W] = 1` and `Var(W) = σ² / (m (m - 1))`.

By the one-step Markov property and the branching property of the Galton–Watson path law, the
probability `P(W = 0)` is a fixed point of the offspring generating function `f` in `[0, 1]`.
Since `1 < m` excludes `ν {1} = 1`, the only fixed points of `f` in `[0, 1]` are the extinction
probability `ν.extinctionProb` and `1`; `E[W] = 1` rules out `1`, so `P(W = 0) = ν.extinctionProb`
and `P(W > 0) = 1 - ν.extinctionProb > 0`.

The argument is carried out on canonical path space `ℕ → ℕ` under
`markovChainLaw (dirac 1) ν.gwKernel` and transferred to any Galton–Watson process `Z` via
equality of path laws, requiring no measurability assumption on the individual coordinates of `Z`.

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.variance_eq_of_ne_one`,
  `MeasureTheory.Measure.IsGaltonWatson.variance_eq_of_eq_one`: closed forms of `Var(Z n)`.
* `MeasureTheory.Measure.IsGaltonWatson.variance_div_pow`,
  `MeasureTheory.Measure.IsGaltonWatson.integral_sq_div_pow`,
  `MeasureTheory.Measure.IsGaltonWatson.integral_sq_div_pow_le`: variance and second-moment
  identities and uniform `L²` bound for `W n = Z n / m ^ n`.
* `MeasureTheory.Martingale.integral_mul_eq_integral_sq`,
  `MeasureTheory.Martingale.integral_sub_sq_eq_sub`: orthogonality of `L²`-martingale increments.
* `MeasureTheory.Measure.martingale_div_pow_markovChainLaw_gwKernel`,
  `MeasureTheory.Measure.IsGaltonWatson.martingale_div_pow`: the martingale property of
  `Z n / m ^ n`.
* `MeasureTheory.Measure.IsGaltonWatson.integral_sub_sq_div_pow`: explicit `L²` distance between
  `W k` and `W n`.
* `MeasureTheory.Measure.IsGaltonWatson.exists_tendsto_eLpNorm_two`: `L²` and almost-sure
  convergence of `Z n / m ^ n` to a limit `W ∈ L²` with `E[W] = 1`,
  `Var(W) = σ² / (m (m - 1))`, and `P(W = 0) = ν.extinctionProb`.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_pos_of_tendsto_div_pow`: nonnegativity and
  positivity probability `P(W > 0) = 1 - ν.extinctionProb > 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 5.1, Corollary 5.7 and Exercise 5.27.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press
  (2019), Section 4.3.4, Exercise 4.3.11 and Example 4.4.9.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ### Closed-form variances and normalized moments -/

private theorem sum_pow_sub_one_add_eq {m : ℝ} (hm1 : m ≠ 1) (n : ℕ) :
    ∑ i ∈ range n, m ^ (n - 1 + i) = m ^ (n - 1) * (m ^ n - 1) / (m - 1) := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    have hfactor : ∑ i ∈ range (n + 1), m ^ (n + i) = m ^ n * ∑ i ∈ range (n + 1), m ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_add m n i
    rw [hfactor, eq_div_iff (sub_ne_zero.2 hm1), mul_assoc, geom_sum_mul]

private theorem sum_pow_sub_one_add_div_sq {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (n : ℕ) :
    (∑ i ∈ range n, m ^ (n - 1 + i)) / (m ^ n) ^ 2 = (1 - m⁻¹ ^ n) / (m * (m - 1)) := by
  rcases n with _ | n
  · simp
  · have hsub : m - 1 ≠ 0 := sub_ne_zero.2 hm1
    rw [sum_pow_sub_one_add_eq hm1, Nat.add_sub_cancel, inv_pow, pow_succ]
    field_simp

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- Closed form of the variance of generation `n` when the offspring mean `m` differs from `1`:
`Var(Z n) = σ² m ^ (n - 1) (m ^ n - 1) / (m - 1)`. -/
theorem IsGaltonWatson.variance_eq_of_ne_one (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm1 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 1) (n : ℕ) :
    Var[fun ω => (Z n ω : ℝ); μ] =
      Var[fun k : ℕ => (k : ℝ); ν] * (∫ k : ℕ, (k : ℝ) ∂ν) ^ (n - 1) *
        ((∫ k : ℕ, (k : ℝ) ∂ν) ^ n - 1) / ((∫ k : ℕ, (k : ℝ) ∂ν) - 1) := by
  rw [h.variance_eq hν n, sum_pow_sub_one_add_eq hm1 n]
  ring

/-- In the critical case `m = 1`, the variance of generation `n` grows linearly:
`Var(Z n) = n * σ²`. -/
theorem IsGaltonWatson.variance_eq_of_eq_one (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm1 : ∫ k : ℕ, (k : ℝ) ∂ν = 1) (n : ℕ) :
    Var[fun ω => (Z n ω : ℝ); μ] = n * Var[fun k : ℕ => (k : ℝ); ν] := by
  rw [h.variance_eq hν n, hm1]
  simp [mul_comm]

/-- When `ν` has a finite second moment, each normalized generation size `Z n / m ^ n` is in
`L²(μ)`. -/
theorem IsGaltonWatson.memLp_div_pow (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (n : ℕ) :
    MemLp (fun ω => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n) 2 μ := by
  simp_rw [div_eq_mul_inv]
  exact (h.memLp hν n).mul_const _

/-- For an offspring law with nonzero real mean `m`, each normalized generation size `Z n / m ^ n`
has mean `1`. -/
theorem IsGaltonWatson.integral_div_pow (h : IsGaltonWatson ν Z μ)
    (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0) (n : ℕ) :
    ∫ ω, (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n ∂μ = 1 := by
  rw [integral_div, h.integral_eq_pow n, div_self (pow_ne_zero n hm0)]

/-- Variance of the normalized generation size `Z n / m ^ n` for `m ≠ 0` and `m ≠ 1`:
`Var(Z n / m ^ n) = (σ² / (m (m - 1))) (1 - m⁻¹ ^ n)`. -/
theorem IsGaltonWatson.variance_div_pow (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0)
    (hm1 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 1) (n : ℕ) :
    Var[fun ω => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n; μ] =
      Var[fun k : ℕ => (k : ℝ); ν] /
        ((∫ k : ℕ, (k : ℝ) ∂ν) * ((∫ k : ℕ, (k : ℝ) ∂ν) - 1)) *
        (1 - (∫ k : ℕ, (k : ℝ) ∂ν)⁻¹ ^ n) := by
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  have hdiv : (fun ω => (Z n ω : ℝ) / m ^ n) = fun ω => (m ^ n)⁻¹ * (Z n ω : ℝ) := by
    funext ω
    rw [div_eq_inv_mul]
  rw [hdiv, variance_const_mul, h.variance_eq hν n]
  have hcalc : ((m ^ n)⁻¹) ^ 2 * (Var[fun k : ℕ => (k : ℝ); ν] *
      ∑ i ∈ range n, m ^ (n - 1 + i)) =
      Var[fun k : ℕ => (k : ℝ); ν] * ((∑ i ∈ range n, m ^ (n - 1 + i)) / (m ^ n) ^ 2) := by
    rw [inv_pow, div_eq_inv_mul]
    ring
  rw [hcalc, sum_pow_sub_one_add_div_sq hm0 hm1 n]
  ring

/-- Second moment of the normalized generation size `Z n / m ^ n` for `m ≠ 0` and `m ≠ 1`:
`E[(Z n / m ^ n)²] = 1 + (σ² / (m (m - 1))) (1 - m⁻¹ ^ n)`. -/
theorem IsGaltonWatson.integral_sq_div_pow (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0)
    (hm1 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 1) (n : ℕ) :
    ∫ ω, ((Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n) ^ 2 ∂μ =
      1 + Var[fun k : ℕ => (k : ℝ); ν] /
        ((∫ k : ℕ, (k : ℝ) ∂ν) * ((∫ k : ℕ, (k : ℝ) ∂ν) - 1)) *
        (1 - (∫ k : ℕ, (k : ℝ) ∂ν)⁻¹ ^ n) := by
  have := h.isProbabilityMeasure
  have hvar := variance_eq_sub (h.memLp_div_pow hν n)
  simp only [Pi.pow_apply] at hvar
  rw [h.variance_div_pow hν hm0 hm1 n, h.integral_div_pow hm0 n] at hvar
  linarith

/-- Uniform `L²` bound in the supercritical case `1 < m`:
`E[(Z n / m ^ n)²] ≤ 1 + σ² / (m (m - 1))`. -/
theorem IsGaltonWatson.integral_sq_div_pow_le (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν) (n : ℕ) :
    ∫ ω, ((Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n) ^ 2 ∂μ ≤
      1 + Var[fun k : ℕ => (k : ℝ); ν] /
        ((∫ k : ℕ, (k : ℝ) ∂ν) * ((∫ k : ℕ, (k : ℝ) ∂ν) - 1)) := by
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  rw [h.integral_sq_div_pow hν (zero_lt_one.trans hm).ne' hm.ne' n]
  have hcoeff : 0 ≤ Var[fun k : ℕ => (k : ℝ); ν] / (m * (m - 1)) :=
    div_nonneg (variance_nonneg _ _) (mul_nonneg (zero_le_one.trans hm.le) (sub_nonneg.2 hm.le))
  have hpow : 0 ≤ m⁻¹ ^ n := pow_nonneg (inv_nonneg.2 (zero_le_one.trans hm.le)) n
  nlinarith

end Moments

/-! ### Orthogonality of `L²`-martingale increments and the Galton–Watson martingale -/

/-- For a square-integrable martingale with a σ-finite filtration, `E[f n * f k] = E[(f n)²]`
whenever `n ≤ k`. -/
theorem _root_.MeasureTheory.Martingale.integral_mul_eq_integral_sq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    (hf₂ : ∀ n, MemLp (f n) 2 μ) {n k : ℕ} (hnk : n ≤ k) :
    ∫ ω, f n ω * f k ω ∂μ = ∫ ω, (f n ω) ^ 2 ∂μ := by
  have hmul : Integrable (f n * f k) μ := (hf₂ n).integrable_mul (hf₂ k)
  have hpull : μ[f n * f k | ℱ n] =ᵐ[μ] f n * μ[f k | ℱ n] :=
    condExp_mul_of_stronglyMeasurable_left (hf.stronglyMeasurable n) hmul (hf.integrable k)
  have hae : μ[f n * f k | ℱ n] =ᵐ[μ] fun ω => (f n ω) ^ 2 := by
    filter_upwards [hpull, hf.condExp_ae_eq hnk] with ω hω₁ hω₂
    simp only [Pi.mul_apply, hω₂, sq] at hω₁ ⊢
    exact hω₁
  calc ∫ ω, f n ω * f k ω ∂μ
      = ∫ ω, (μ[f n * f k | ℱ n]) ω ∂μ := (integral_condExp (ℱ.le n)).symm
    _ = ∫ ω, (f n ω) ^ 2 ∂μ := integral_congr_ae hae

/-- Orthogonality of `L²`-martingale increments: for `n ≤ k`,
`E[(f k - f n)²] = E[(f k)²] - E[(f n)²]`. -/
theorem _root_.MeasureTheory.Martingale.integral_sub_sq_eq_sub
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    (hf₂ : ∀ n, MemLp (f n) 2 μ) {n k : ℕ} (hnk : n ≤ k) :
    ∫ ω, (f k ω - f n ω) ^ 2 ∂μ = ∫ ω, (f k ω) ^ 2 ∂μ - ∫ ω, (f n ω) ^ 2 ∂μ := by
  have hsq (i : ℕ) : Integrable (fun ω => (f i ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hf₂ i).aestronglyMeasurable).1 (hf₂ i)
  have hmul : Integrable (fun ω => 2 * (f n ω * f k ω)) μ :=
    ((hf₂ n).integrable_mul (hf₂ k)).const_mul 2
  have hdiff : Integrable (fun ω => (f k ω) ^ 2 - 2 * (f n ω * f k ω)) μ := (hsq k).sub hmul
  have hexp : (fun ω => (f k ω - f n ω) ^ 2) =
      fun ω => ((f k ω) ^ 2 - 2 * (f n ω * f k ω)) + (f n ω) ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add hdiff (hsq n), integral_sub (hsq k) hmul,
    integral_const_mul, hf.integral_mul_eq_integral_sq hf₂ hnk]
  ring

section Martingale

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem integrable_of_integral_ne_zero (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0) :
    Integrable (fun k : ℕ => (k : ℝ)) ν := by
  by_contra hni
  exact hm0 (integral_undef hni)

private theorem integrable_eval_markovChainLaw_gwKernel
    (hint : Integrable (fun k : ℕ => (k : ℝ)) ν) (j n : ℕ) :
    Integrable (fun x : ℕ → ℕ => (x n : ℝ)) (markovChainLaw (dirac j) ν.gwKernel) := by
  have hlaw : HasLaw (fun x : ℕ → ℕ => x n) ((ν.gwKernel ^ n) j)
      (markovChainLaw (dirac j) ν.gwKernel) := by
    have h := HasLaw.eval_markovChainLaw (dirac j) ν.gwKernel HasLaw.id n
    rwa [dirac_bind (Kernel.measurable _)] at h
  have hfin : ((ν.gwKernel ^ n) j).offspringMean < ∞ := by
    rw [offspringMean_def, lintegral_gwKernel_pow_apply]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top j)
      (ENNReal.pow_lt_top (offspringMean_lt_top_iff.2 hint))
  exact hlaw.integrable_comp (offspringMean_lt_top_iff.1 hfin)

/-- On canonical path space, the normalized generation sizes `x n / m ^ n` of a Galton–Watson
chain started from `j` individuals form a martingale for the natural filtration `Filtration.piLE`,
whenever the real offspring mean `m = ∫ k, (k : ℝ) ∂ν` is nonzero (which ensures `0 < m < ∞`). -/
theorem martingale_div_pow_markovChainLaw_gwKernel (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0) (j : ℕ) :
    Martingale (fun n (x : ℕ → ℕ) => (x n : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n)
      Filtration.piLE (markovChainLaw (dirac j) ν.gwKernel) := by
  have hint := integrable_of_integral_ne_zero hm0
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  refine martingale_nat (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · exact (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (Filtration.adapted_piLE n)).div_const _).stronglyMeasurable
  · exact (integrable_eval_markovChainLaw_gwKernel hint j n).div_const _
  · have hcond := condExp_comp_eval_eval_succ_markovChainLaw (dirac j) ν.gwKernel n
      (F := fun _ y => (y : ℝ) / m ^ (n + 1)) (measurable_of_countable _)
      ((integrable_eval_markovChainLaw_gwKernel hint j (n + 1)).div_const _)
    refine (hcond.trans (.of_forall fun x => ?_)).symm
    dsimp only
    rw [integral_div, integral_gwKernel_apply, pow_succ]
    field_simp
    rfl

/-- For any Galton–Watson process with measurable coordinates and nonzero real offspring mean
`m = ∫ k, (k : ℝ) ∂ν`, the normalized process `Z n / m ^ n` is a martingale for the natural
filtration of `Z`. -/
theorem IsGaltonWatson.martingale_div_pow {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    {μ : Measure Ω} (h : IsGaltonWatson ν Z μ) (hZ : ∀ n, Measurable (Z n))
    (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0) :
    Martingale (fun n ω => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n)
      (Filtration.natural Z fun n => (hZ n).stronglyMeasurable) μ := by
  have := h.isProbabilityMeasure
  have hint := integrable_of_integral_ne_zero hm0
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  have hmart := martingale_div_pow_markovChainLaw_gwKernel hm0 1
  have hpath : Measurable fun ω (k : ℕ) => Z k ω := Measurable.of_eval hZ
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (fun n => ?_) (fun n s hs => ?_)
  · have had := Filtration.stronglyAdapted_natural (fun k => (hZ k).stronglyMeasurable) n
    exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp had.measurable).div_const _
      |>.stronglyMeasurable
  · exact ((isGaltonWatson_iff.1 h).integrable_comp
      (integrable_eval_markovChainLaw_gwKernel hint 1 n)).div_const _
  · rw [Filtration.natural_eq_comap_prefix] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    let B : Set (ℕ → ℕ) := (fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A
    have hB_pi : MeasurableSet[Filtration.piLE n] B := by
      rw [Filtration.piLE_eq_comap_prefix]; exact ⟨A, hA, rfl⟩
    have hB : MeasurableSet B := Filtration.piLE.le n B hB_pi
    have hpre : (fun ω (i : Fin (n + 1)) => Z i ω) ⁻¹' A = (fun ω k => Z k ω) ⁻¹' B := rfl
    have heq (k : ℕ) : ∫ ω in (fun ω k => Z k ω) ⁻¹' B, (Z k ω : ℝ) / m ^ k ∂μ =
        ∫ x in B, (x k : ℝ) / m ^ k ∂markovChainLaw (dirac 1) ν.gwKernel := by
      have hm_k : AEStronglyMeasurable (fun x : ℕ → ℕ => (x k : ℝ) / m ^ k)
          (μ.map fun ω i => Z i ω) :=
        (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          (measurable_pi_apply k)).div_const _).aestronglyMeasurable
      rw [← (isGaltonWatson_iff.1 h).map_eq, setIntegral_map hB hm_k hpath.aemeasurable]
    rw [hpre, heq n, heq (n + 1)]
    exact hmart.setIntegral_eq n.le_succ hB_pi

/-- Explicit `L²` increment formula for a Galton–Watson process with finite second moment and
`m ≠ 0, 1`: for `n ≤ k`,
`E[(Z k / m ^ k - Z n / m ^ n)²] = (σ² / (m (m - 1))) (m⁻¹ ^ n - m⁻¹ ^ k)`. -/
theorem IsGaltonWatson.integral_sub_sq_div_pow {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    {μ : Measure Ω} (h : IsGaltonWatson ν Z μ) (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν)
    (hm0 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 0) (hm1 : ∫ k : ℕ, (k : ℝ) ∂ν ≠ 1) {n k : ℕ} (hnk : n ≤ k) :
    ∫ ω, ((Z k ω : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ k -
        (Z n ω : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ n) ^ 2 ∂μ =
      Var[fun i : ℕ => (i : ℝ); ν] /
        ((∫ i : ℕ, (i : ℝ) ∂ν) * ((∫ i : ℕ, (i : ℝ) ∂ν) - 1)) *
        ((∫ i : ℕ, (i : ℝ) ∂ν)⁻¹ ^ n - (∫ i : ℕ, (i : ℝ) ∂ν)⁻¹ ^ k) := by
  set m := ∫ i : ℕ, (i : ℝ) ∂ν
  have hcomp := (isGaltonWatson_iff.1 h).integral_comp
    (f := fun x : ℕ → ℕ => ((x k : ℝ) / m ^ k - (x n : ℝ) / m ^ n) ^ 2) (by fun_prop)
  rw [Function.comp_def] at hcomp
  rw [hcomp]
  have hmart := martingale_div_pow_markovChainLaw_gwKernel hm0 1
  rw [hmart.integral_sub_sq_eq_sub (isGaltonWatson_coord.memLp_div_pow hν) hnk,
    isGaltonWatson_coord.integral_sq_div_pow hν hm0 hm1 k,
    isGaltonWatson_coord.integral_sq_div_pow hν hm0 hm1 n]
  ring

end Martingale

/-! ### Supercritical `L²` convergence and the event `{W = 0}` -/

section Supercritical

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private theorem eLpNorm_two_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, (f x) ^ 2 ∂μ ≤ c) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt c) := by
  refine eLpNorm_le_of_lintegral_rpow_le two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable ?_
  have hsq : Integrable (fun x => (f x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hlhs : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlhs]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  exact ENNReal.ofReal_le_ofReal h

private theorem eLpNorm_sub_div_pow_coord_le (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν)
    (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν) (N n k : ℕ) (hNn : N ≤ n) (hNk : N ≤ k) :
    eLpNorm ((fun x : ℕ → ℕ => (x n : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ n) -
        fun x : ℕ → ℕ => (x k : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ k)
      2 (markovChainLaw (dirac 1) ν.gwKernel) ≤
      ENNReal.ofReal (Real.sqrt (Var[fun i : ℕ => (i : ℝ); ν] /
        ((∫ i : ℕ, (i : ℝ) ∂ν) * ((∫ i : ℕ, (i : ℝ) ∂ν) - 1))) *
        Real.sqrt (∫ i : ℕ, (i : ℝ) ∂ν)⁻¹ ^ N) := by
  set m := ∫ i : ℕ, (i : ℝ) ∂ν
  set C := Var[fun i : ℕ => (i : ℝ); ν] / (m * (m - 1))
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hC : 0 ≤ C := div_nonneg (variance_nonneg _ _) (mul_nonneg hm0.le (sub_nonneg.2 hm.le))
  have hminv_le : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm.le
  have hminv0 : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have hle_of_le {a b : ℕ} (hNa : N ≤ a) (hab : a ≤ b) :
      ∫ x, ((x b : ℝ) / m ^ b - (x a : ℝ) / m ^ a) ^ 2 ∂markovChainLaw (dirac 1) ν.gwKernel ≤
        C * m⁻¹ ^ N := by
    rw [isGaltonWatson_coord.integral_sub_sq_div_pow hν hm0.ne' hm.ne' hab]
    have h1 : m⁻¹ ^ a ≤ m⁻¹ ^ N := pow_le_pow_of_le_one hminv0 hminv_le hNa
    have h2 : 0 ≤ m⁻¹ ^ b := pow_nonneg hminv0 b
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hint : ∫ x, ((x n : ℝ) / m ^ n - (x k : ℝ) / m ^ k) ^ 2
      ∂markovChainLaw (dirac 1) ν.gwKernel ≤ C * m⁻¹ ^ N := by
    rcases le_total n k with hnk | hkn
    · simpa [sub_sq_comm] using hle_of_le hNn hnk
    · exact hle_of_le hNk hkn
  have hmem : MemLp ((fun x : ℕ → ℕ => (x n : ℝ) / m ^ n) -
      fun x : ℕ → ℕ => (x k : ℝ) / m ^ k) 2 (markovChainLaw (dirac 1) ν.gwKernel) :=
    (isGaltonWatson_coord.memLp_div_pow hν n).sub (isGaltonWatson_coord.memLp_div_pow hν k)
  have hsqrt_pow : Real.sqrt (m⁻¹ ^ N) = Real.sqrt m⁻¹ ^ N := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) N), ← pow_mul, mul_comm N 2, pow_mul,
      Real.sq_sqrt hminv0]
  rw [← hsqrt_pow, ← Real.sqrt_mul hC]
  exact eLpNorm_two_le_of_integral_sq_le hmem (mul_nonneg hC (pow_nonneg hminv0 N)) hint

private theorem exists_stronglyMeasurable_limit_coord (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν)
    (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν) :
    ∃ W : (ℕ → ℕ) → ℝ, StronglyMeasurable W ∧
      MemLp W 2 (markovChainLaw (dirac 1) ν.gwKernel) ∧
      Tendsto (fun n => eLpNorm
        ((fun x : ℕ → ℕ => (x n : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ n) - W)
        2 (markovChainLaw (dirac 1) ν.gwKernel)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂markovChainLaw (dirac 1) ν.gwKernel,
        Tendsto (fun n => (x n : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ n) atTop (𝓝 (W x))) := by
  set m := ∫ i : ℕ, (i : ℝ) ∂ν
  set P := markovChainLaw (dirac 1) ν.gwKernel
  set a := Real.sqrt (Var[fun i : ℕ => (i : ℝ); ν] / (m * (m - 1)))
  set r := Real.sqrt m⁻¹
  set B : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (a * r ^ N)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using inv_lt_one_of_one_lt₀ hm)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul a)
  have hsm (n : ℕ) : AEStronglyMeasurable (fun x : ℕ → ℕ => (x n : ℝ) / m ^ n) P :=
    (isGaltonWatson_coord.memLp_div_pow hν n).aestronglyMeasurable
  obtain ⟨W, hW_sm, hbound, htend⟩ := TauCeti.exists_tendsto_eLpNorm_of_tendsto_eLpNorm_bound
    (.of_forall hsm) hB (eLpNorm_sub_div_pow_coord_le hν hm)
  have hW_memLp : MemLp W 2 P := by
    have hdiff : MemLp ((fun x : ℕ → ℕ => (x 0 : ℝ) / m ^ 0) - W) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((hbound 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top)
    simpa using (isGaltonWatson_coord.memLp_div_pow hν 0).sub hdiff
  have hsum : ∑' n, eLpNorm ((fun x : ℕ → ℕ => (x n : ℝ) / m ^ n) - W) 2 P ≠ ∞ := by
    have hsumm : Summable fun n => a * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left a
    refine ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top ?_
    exact tsum_le_tsum fun n => hbound n n le_rfl
  have hae := TauCeti.ae_tendsto_of_tsum_eLpNorm_sub_ne_top one_le_two hsm
    hW_sm.aestronglyMeasurable hsum
  exact ⟨W, hW_sm, hW_memLp, htend, hae⟩

private theorem integral_and_variance_of_tendsto_eLpNorm_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {W : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hW : MemLp W 2 μ)
    (htend : Tendsto (fun n => eLpNorm (f n - W) 2 μ) atTop (𝓝 0))
    (hmean : ∀ n, ∫ ω, f n ω ∂μ = 1) {v : ℝ}
    (hvar : Tendsto (fun n => Var[f n; μ]) atTop (𝓝 v)) :
    ∫ ω, W ω ∂μ = 1 ∧ Var[W; μ] = v := by
  refine ⟨?_, ?_⟩
  · have hL1 : Tendsto (fun n => eLpNorm (f n - W) 1 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ => zero_le)
        fun n => by simpa using eLpNorm_le_eLpNorm_of_exponent_le (f := f n - W) (μ := μ) one_le_two
    have hreal : Tendsto (fun n => (eLpNorm (f n - W) 1 μ).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    have hdiff : Tendsto (fun n => |∫ ω, f n ω ∂μ - ∫ ω, W ω ∂μ|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
        (fun _ => abs_nonneg _) fun n => ?_
      rw [← integral_sub ((hf n).integrable one_le_two) (hW.integrable one_le_two),
        ← Real.norm_eq_abs, toReal_eLpNorm,
        lpNorm_one_eq_integral_norm ((hf n).sub hW).aestronglyMeasurable]
      exact norm_integral_le_integral_norm _
    have hconst : (fun n => |∫ ω, f n ω ∂μ - ∫ ω, W ω ∂μ|) = fun _ => |1 - ∫ ω, W ω ∂μ| :=
      funext fun n => by rw [hmean n]
    rw [hconst] at hdiff
    have hzero : |1 - ∫ ω, W ω ∂μ| = 0 := tendsto_nhds_unique tendsto_const_nhds hdiff
    linarith [abs_eq_zero.1 hzero]
  · exact tendsto_nhds_unique (tendsto_variance_of_tendsto_eLpNorm_sub hW hf htend) hvar

private theorem measurableSet_tendsto_div_pow_zero (m : ℝ) :
    MeasurableSet {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} := by
  have heq : {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {x : ℕ → ℕ | |(x n : ℝ) / m ^ n| < ((k : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_iUnion]
    refine ⟨fun h k => h _ (by positivity), fun h ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => (hN n hn).trans (by simpa [one_div] using hk)⟩
  rw [heq]
  exact .iInter fun k => .iUnion fun N => .iInter fun n => .iInter fun _ =>
    measurableSet_lt (by fun_prop) measurable_const

private theorem preimage_shift_tendsto_div_pow_zero {m : ℝ} (hm0 : m ≠ 0) :
    shift ℕ ⁻¹' {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} =
      {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_apply]
  have hmul (n : ℕ) : (x (n + 1) : ℝ) / m ^ n = m * ((x (n + 1) : ℝ) / m ^ (n + 1)) := by
    rw [pow_succ]
    field_simp
  refine ⟨fun h => (tendsto_add_atTop_iff_nat 1).1 ?_, fun h => ?_⟩
  · have h' := h.const_mul m⁻¹
    simpa [hmul, inv_mul_cancel_left₀ hm0] using h'
  · have h' := ((tendsto_add_atTop_iff_nat 1).2 h).const_mul m
    simpa [hmul] using h'

private theorem preimage_add_tendsto_div_pow_zero {m : ℝ} (hm0 : 0 < m) :
    (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.fst + p.snd) ⁻¹'
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} =
      {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} ×ˢ
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Pi.add_apply, Nat.cast_add,
    add_div]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hx, hy⟩ => by simpa using hx.add hy⟩
  · exact squeeze_zero (fun n => by positivity)
      (fun n => le_add_of_nonneg_right (by positivity)) h
  · exact squeeze_zero (fun n => by positivity)
      (fun n => le_add_of_nonneg_left (by positivity)) h

private theorem measure_markovChainLaw_dirac_tendsto_div_pow_zero {m : ℝ} (hm0 : 0 < m) (j : ℕ) :
    markovChainLaw (dirac j) ν.gwKernel
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} =
      (markovChainLaw (dirac 1) ν.gwKernel
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)}) ^ j := by
  set E := {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)}
  have hE : MeasurableSet E := measurableSet_tendsto_div_pow_zero m
  induction j with
  | zero =>
    have h0 : (fun _ : ℕ => (0 : ℕ)) ∈ E := by simp [E]
    rw [pow_zero, markovChainLaw_dirac_of_apply_eq_dirac gwKernel_zero,
      dirac_apply' _ hE, Set.indicator_of_mem h0]
    rfl
  | succ j ih =>
    rw [markovChainLaw_dirac_add_gwKernel, Measure.conv,
      Measure.map_apply measurable_add hE, preimage_add_tendsto_div_pow_zero hm0,
      Measure.prod_prod, ih, pow_succ]

private theorem pgf_measureReal_tendsto_div_pow_zero {m : ℝ} (hm0 : 0 < m) :
    pgf id ν ((markovChainLaw (dirac 1) ν.gwKernel).real
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)}) =
      (markovChainLaw (dirac 1) ν.gwKernel).real
        {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)} := by
  set E := {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)}
  set P := markovChainLaw (dirac 1) ν.gwKernel
  have hE : MeasurableSet E := measurableSet_tendsto_div_pow_zero m
  have hstep : P E = ∫⁻ y, (P E) ^ y ∂ν := by
    have h := markovChainLaw_dirac_preimage_shift_iterate ν.gwKernel 1 hE 1
    rw [Function.iterate_one, preimage_shift_tendsto_div_pow_zero hm0.ne', pow_one, gwKernel_one]
      at h
    refine h.trans (lintegral_congr fun y => ?_)
    exact measure_markovChainLaw_dirac_tendsto_div_pow_zero hm0 y
  have hr : ENNReal.ofReal (P.real E) = P E := ofReal_measureReal (measure_ne_top P E)
  have hle1 : P.real E ≤ 1 := by
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono (Set.subset_univ E)
  have hint : Integrable (fun k : ℕ => (P.real E) ^ k) ν :=
    integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.2 ⟨by linarith [measureReal_nonneg (μ := P) (s := E)], hle1⟩)
  have hpgf : ENNReal.ofReal (pgf id ν (P.real E)) = ∫⁻ k, (P E) ^ k ∂ν := by
    rw [pgf_def]
    simp only [id_eq]
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun k => pow_nonneg measureReal_nonneg k)]
    exact lintegral_congr fun k => by rw [ENNReal.ofReal_pow measureReal_nonneg, hr]
  have hnn : 0 ≤ pgf id ν (P.real E) := by
    rw [pgf_def]
    exact integral_nonneg fun k => pow_nonneg measureReal_nonneg k
  exact (ENNReal.ofReal_eq_ofReal_iff hnn measureReal_nonneg).1 (by rw [hpgf, ← hstep, hr])

private theorem measureReal_eq_zero_coord {W : (ℕ → ℕ) → ℝ} (hW_sm : StronglyMeasurable W)
    (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν)
    (hae : ∀ᵐ x ∂markovChainLaw (dirac 1) ν.gwKernel,
      Tendsto (fun n => (x n : ℝ) / (∫ i : ℕ, (i : ℝ) ∂ν) ^ n) atTop (𝓝 (W x)))
    (hmean : ∫ x, W x ∂markovChainLaw (dirac 1) ν.gwKernel = 1) :
    (markovChainLaw (dirac 1) ν.gwKernel).real {x | W x = 0} = ν.extinctionProb := by
  set m := ∫ i : ℕ, (i : ℝ) ∂ν
  set P := markovChainLaw (dirac 1) ν.gwKernel
  set E := {x : ℕ → ℕ | Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)}
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hset : ({x | W x = 0} : Set (ℕ → ℕ)) =ᵐ[P] E := by
    filter_upwards [hae] with x hx
    exact ⟨fun h0 => by rwa [h0] at hx, fun hE => tendsto_nhds_unique hx hE⟩
  have hreal : P.real {x | W x = 0} = P.real E := by
    simp only [measureReal_def, measure_congr hset]
  have h1 : ν {1} ≠ 1 := by
    intro hdir
    have hcompl : ν {1}ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hdir
    have hae1 : (fun k : ℕ => (k : ℝ)) =ᵐ[ν] fun _ => (1 : ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 hcompl |>.mono fun k hk => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hk
        simp [hk]
    have hm_eq : m = 1 := by
      rw [show m = ∫ k : ℕ, (k : ℝ) ∂ν from rfl, integral_congr_ae hae1]; simp
    exact hm.ne hm_eq.symm
  have hle1 : P.real E ≤ 1 := by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ E)
  have hmem : P.real E ∈ {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ pgf id ν s = s} :=
    ⟨measureReal_nonneg, hle1, pgf_measureReal_tendsto_div_pow_zero hm0⟩
  rw [setOf_pgf_eq_self_eq_pair ν h1 isLeast_extinctionProb] at hmem
  rcases hmem with hq | h1'
  · exact hreal.trans hq
  · exfalso
    have hmeas : MeasurableSet {x | W x = 0} :=
      measurableSet_eq_fun hW_sm.measurable measurable_const
    have hfull : P {x | W x = 0} = 1 := by
      rw [← ofReal_measureReal (measure_ne_top P _), hreal, h1', ENNReal.ofReal_one]
    have hW0 : W =ᵐ[P] 0 :=
      measure_eq_zero_iff_ae_notMem.1 ((prob_compl_eq_zero_iff hmeas).2 hfull)
        |>.mono fun x hx => by simpa using hx
    have hzero : ∫ x, W x ∂P = 0 := by rw [integral_congr_ae hW0]; simp
    linarith

private theorem tendsto_variance_div_pow_coord (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν)
    (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν) :
    Tendsto (fun n => Var[fun x : ℕ → ℕ => (x n : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n;
        markovChainLaw (dirac 1) ν.gwKernel]) atTop
      (𝓝 (Var[fun k : ℕ => (k : ℝ); ν] /
        ((∫ k : ℕ, (k : ℝ) ∂ν) * ((∫ k : ℕ, (k : ℝ) ∂ν) - 1)))) := by
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hpow : Tendsto (fun n => m⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hm0.le) (inv_lt_one_of_one_lt₀ hm)
  have hlim : Tendsto (fun n => Var[fun k : ℕ => (k : ℝ); ν] / (m * (m - 1)) * (1 - m⁻¹ ^ n))
      atTop (𝓝 (Var[fun k : ℕ => (k : ℝ); ν] / (m * (m - 1)))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
      (Var[fun k : ℕ => (k : ℝ); ν] / (m * (m - 1)))
    rwa [sub_zero, mul_one] at h1
  exact hlim.congr fun n => (isGaltonWatson_coord.variance_div_pow hν hm0.ne' hm.ne' n).symm

/-- **Supercritical Galton–Watson `L²` convergence.** For a supercritical offspring law (`m > 1`)
with a finite second moment, `Z n / m ^ n` converges in `L²` and almost surely to a
square-integrable limit `W` of mean `1` and variance `σ² / (m (m - 1))`, which vanishes with
probability equal to the extinction probability `ν.extinctionProb`. -/
theorem IsGaltonWatson.exists_tendsto_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μ : Measure Ω} (h : IsGaltonWatson ν Z μ)
    (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν) (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν) :
    ∃ W : Ω → ℝ, MemLp W 2 μ ∧
      Tendsto (fun n => eLpNorm (fun ω => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n - W ω) 2 μ)
        atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n) atTop (𝓝 (W ω))) ∧
      ∫ ω, W ω ∂μ = 1 ∧
      Var[W; μ] = Var[fun k : ℕ => (k : ℝ); ν] /
        ((∫ k : ℕ, (k : ℝ) ∂ν) * ((∫ k : ℕ, (k : ℝ) ∂ν) - 1)) ∧
      μ.real {ω | W ω = 0} = ν.extinctionProb := by
  set m := ∫ k : ℕ, (k : ℝ) ∂ν
  obtain ⟨W₀, hW₀_sm, hW₀_lp, htend₀, hae₀⟩ := exists_stronglyMeasurable_limit_coord hν hm
  obtain ⟨hmean₀, hvar_eq₀⟩ := integral_and_variance_of_tendsto_eLpNorm_two
    (isGaltonWatson_coord.memLp_div_pow hν) hW₀_lp htend₀
    (isGaltonWatson_coord.integral_div_pow (zero_lt_one.trans hm).ne')
    (tendsto_variance_div_pow_coord hν hm)
  have hzero₀ := measureReal_eq_zero_coord hW₀_sm hm hae₀ hmean₀
  refine ⟨fun ω => W₀ (fun n => Z n ω), (isGaltonWatson_iff.1 h).memLp_comp hW₀_lp,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine htend₀.congr fun n => ?_
    have hmap := eLpNorm_map_measure (p := 2) (μ := μ) (f := fun ω k => Z k ω)
      (g := fun x : ℕ → ℕ => (x n : ℝ) / m ^ n - W₀ x)
      ((by fun_prop : Measurable fun x : ℕ → ℕ => (x n : ℝ) / m ^ n).sub
        hW₀_sm.measurable).aestronglyMeasurable (isGaltonWatson_iff.1 h).aemeasurable
    rwa [(isGaltonWatson_iff.1 h).map_eq] at hmap
  · exact ae_of_ae_map (isGaltonWatson_iff.1 h).aemeasurable
      (by rwa [(isGaltonWatson_iff.1 h).map_eq])
  · simpa [Function.comp_def] using
      ((isGaltonWatson_iff.1 h).integral_comp hW₀_sm.aestronglyMeasurable).trans hmean₀
  · have hmap := variance_map hW₀_sm.measurable.aemeasurable (isGaltonWatson_iff.1 h).aemeasurable
    rw [(isGaltonWatson_iff.1 h).map_eq, hvar_eq₀] at hmap
    exact hmap.symm
  · exact ((isGaltonWatson_iff.1 h).measureReal_eq
      (measurableSet_eq_fun hW₀_sm.measurable measurable_const)).trans hzero₀

/-- For a supercritical offspring law, any almost-sure limit `W` of `Z n / m ^ n` vanishing with
probability `ν.extinctionProb` is almost surely nonnegative and strictly positive with probability
`1 - ν.extinctionProb > 0`. -/
theorem IsGaltonWatson.measureReal_pos_of_tendsto_div_pow {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μ : Measure Ω} (h : IsGaltonWatson ν Z μ) (hm : 1 < ∫ k : ℕ, (k : ℝ) ∂ν)
    {W : Ω → ℝ} (hW : AEMeasurable W μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => (Z n ω : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n) atTop (𝓝 (W ω)))
    (hzero : μ.real {ω | W ω = 0} = ν.extinctionProb) :
    0 ≤ᵐ[μ] W ∧ μ.real {ω | 0 < W ω} = 1 - ν.extinctionProb ∧ 0 < μ.real {ω | 0 < W ω} := by
  have := h.isProbabilityMeasure
  have hm0 : 0 < ∫ k : ℕ, (k : ℝ) ∂ν := zero_lt_one.trans hm
  have hnonneg : 0 ≤ᵐ[μ] W := by
    filter_upwards [hae] with ω hω
    exact ge_of_tendsto' hω fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm0.le n)
  have hset : ({ω | 0 < W ω} : Set Ω) =ᵐ[μ] {ω | W ω = 0}ᶜ := by
    filter_upwards [hnonneg] with ω hω
    exact ⟨fun hpos => hpos.ne', fun hne => lt_of_le_of_ne hω (Ne.symm hne)⟩
  have hnull : NullMeasurableSet {ω | W ω = 0} μ :=
    hW.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hpos_eq : μ.real {ω | 0 < W ω} = 1 - ν.extinctionProb := by
    rw [measureReal_def, measure_congr hset, ← measureReal_def,
      probReal_compl_eq_one_sub₀ hnull, hzero]
  have hq_lt : ν.extinctionProb < 1 := by
    refine extinctionProb_le_one.lt_of_ne fun hq1 => ?_
    have hle : ν.offspringMean ≤ 1 := (extinctionProb_eq_one_iff.1 hq1).left
    have hmle : ∫ k : ℕ, (k : ℝ) ∂ν ≤ 1 := by
      rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    exact hm.not_ge hmle
  exact ⟨hnonneg, hpos_eq, by linarith⟩

end Supercritical

/-! ### Concrete checks and sharpness counterexamples -/

section Examples

private theorem memLp_two_smul_dirac (c : ℝ≥0∞) (hc : c ≠ ∞) (k : ℕ) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (c • dirac k) := by
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 ?_
  exact Integrable.smul_measure (integrable_dirac (by simp)) hc

private def twoPointLaw (a b : ℝ≥0∞) : Measure ℕ :=
  a • dirac 0 + b • dirac 2

private theorem isProbabilityMeasure_twoPointLaw {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (twoPointLaw a b) :=
  ⟨by simp [twoPointLaw, hab]⟩

private theorem memLp_two_twoPointLaw {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 (twoPointLaw a b) :=
  (memLp_two_smul_dirac a ha 0).add_measure (memLp_two_smul_dirac b hb 2)

private theorem integral_twoPointLaw {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ∫ k : ℕ, (k : ℝ) ∂twoPointLaw a b = 2 * b.toReal := by
  rw [twoPointLaw, integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) ha)
    (Integrable.smul_measure (integrable_dirac (by simp)) hb)]
  simp [mul_comm]

private theorem variance_twoPointLaw {a b : ℝ≥0∞} (hab : a + b = 1) :
    Var[fun k : ℕ => (k : ℝ); twoPointLaw a b] = 4 * b.toReal * (1 - b.toReal) := by
  have ha : a ≠ ∞ := (le_self_add.trans_eq hab |>.trans_lt ENNReal.one_lt_top).ne
  have hb : b ≠ ∞ := (le_add_self.trans_eq hab |>.trans_lt ENNReal.one_lt_top).ne
  have := isProbabilityMeasure_twoPointLaw hab
  have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂twoPointLaw a b = 4 * b.toReal := by
    rw [twoPointLaw, integral_add_measure
      (Integrable.smul_measure (integrable_dirac (by simp)) ha)
      (Integrable.smul_measure (integrable_dirac (by simp)) hb)]
    simp; ring
  rw [variance_eq_sub (memLp_two_twoPointLaw ha hb)]
  simp only [Pi.pow_apply, hsq, integral_twoPointLaw ha hb]
  ring

private theorem pgf_twoPointLaw {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (s : ℝ) :
    pgf id (twoPointLaw a b) s = a.toReal + b.toReal * s ^ 2 := by
  rw [pgf_def, twoPointLaw, integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) ha)
    (Integrable.smul_measure (integrable_dirac (by simp)) hb)]
  simp

private theorem ae_tendsto_div_pow_zero_of_extinctionProb_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hq : ν.extinctionProb = 1) (m : ℝ) :
    ∀ᵐ x ∂markovChainLaw (dirac 1) ν.gwKernel,
      Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0) := by
  set P := markovChainLaw (dirac 1) ν.gwKernel
  have hmeas : MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun n => measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have hfull : P {x : ℕ → ℕ | ∃ n, x n = 0} = 1 := by
    rw [← ofReal_measureReal (measure_ne_top P _), ← extinctionProb_def, hq, ENNReal.ofReal_one]
  have hext : ∀ᵐ x ∂P, ∃ n, x n = 0 :=
    measure_eq_zero_iff_ae_notMem.1 ((prob_compl_eq_zero_iff hmeas).2 hfull)
      |>.mono fun x hx => by simpa using hx
  filter_upwards [hext, Kernel.ae_markovChainLaw_eq_of_le gwKernel_zero (dirac 1)]
    with x ⟨N, hN⟩ habs
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
  rw [habs N n hn hN]
  simp

private theorem ennreal_div_add_div_eq_one {p q d : ℝ≥0∞} (hd0 : d ≠ 0) (hd : d ≠ ∞)
    (h : p + q = d) : p / d + q / d = 1 := by
  rw [← ENNReal.add_div, h, ENNReal.div_self hd0 hd]

private theorem not_exists_l2_limit_of_tendsto_variance_atTop {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : MemLp (fun k : ℕ => (k : ℝ)) 2 ν)
    (htop : Tendsto (fun n => Var[fun x : ℕ → ℕ =>
        (x n : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n; markovChainLaw (dirac 1) ν.gwKernel])
      atTop atTop) :
    ¬ ∃ W : (ℕ → ℕ) → ℝ, MemLp W 2 (markovChainLaw (dirac 1) ν.gwKernel) ∧
      Tendsto (fun n => eLpNorm
        (fun x => (x n : ℝ) / (∫ k : ℕ, (k : ℝ) ∂ν) ^ n - W x)
        2 (markovChainLaw (dirac 1) ν.gwKernel)) atTop (𝓝 0) := by
  rintro ⟨W, hW_lp, htend⟩
  exact not_tendsto_nhds_of_tendsto_atTop htop _
    (tendsto_variance_of_tendsto_eLpNorm_sub hW_lp (isGaltonWatson_coord.memLp_div_pow hν) htend)

/-- Deterministic supercritical check (`ν = δ_2`): `m = 2`, `σ² = 0`, `Var(W) = 0`, `P(W = 0) = 0`,
and `W = 1` almost everywhere. -/
example {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
    (h : IsGaltonWatson (dirac 2) Z μ) :
    ∃ W : Ω → ℝ, MemLp W 2 μ ∧ W =ᵐ[μ] 1 ∧
      Var[W; μ] = 0 ∧ μ.real {ω | W ω = 0} = 0 := by
  have := h.isProbabilityMeasure
  have hν : MemLp (fun k : ℕ => (k : ℝ)) 2 (dirac 2) := memLp_dirac (by simp)
  have hm : ∫ k : ℕ, (k : ℝ) ∂dirac 2 = 2 := by simp
  obtain ⟨W, hW_lp, -, -, hmean, hvar, hzero⟩ :=
    h.exists_tendsto_eLpNorm_two hν (by rw [hm]; norm_num)
  have hvar0 : Var[W; μ] = 0 := by rw [hvar, variance_dirac, zero_div]
  have hW_ae : W =ᵐ[μ] 1 := by
    have hev_lt : evariance W μ < ∞ :=
      (evariance_lt_top_iff_memLp hW_lp.aestronglyMeasurable).2 hW_lp
    have hev0 : evariance W μ = 0 := by
      rwa [variance, ENNReal.toReal_eq_zero_iff, or_iff_left hev_lt.ne] at hvar0
    filter_upwards [(evariance_eq_zero_iff hW_lp.aemeasurable).1 hev0] with ω hω
    simpa [hmean] using hω
  have hq0 : (dirac 2 : Measure ℕ).extinctionProb = 0 :=
    isLeast_extinctionProb.unique ⟨⟨le_rfl, zero_le_one, by simp⟩, fun _ hs => hs.left⟩
  exact ⟨W, hW_lp, hW_ae, hvar0, hzero.trans hq0⟩

/-- Non-degenerate supercritical check (`ν = (1/3) δ_0 + (2/3) δ_2`): `m = 4/3 > 1`, `σ² = 8/9`,
`Var(W) = 2`, and `P(W = 0) = 1/2`. -/
example :
    have : IsProbabilityMeasure (twoPointLaw (1 / 3) (2 / 3)) :=
      isProbabilityMeasure_twoPointLaw (ennreal_div_add_div_eq_one (by norm_num) (by simp)
        (by norm_num))
    let P := markovChainLaw (dirac 1) (twoPointLaw (1 / 3) (2 / 3)).gwKernel
    ∃ W : (ℕ → ℕ) → ℝ, MemLp W 2 P ∧ ∫ x, W x ∂P = 1 ∧ Var[W; P] = 2 ∧
      P.real {x | W x = 0} = 1 / 2 := by
  have hab := ennreal_div_add_div_eq_one (p := 1) (q := 2) (d := 3) (by norm_num) (by simp)
    (by norm_num)
  intro _ P
  have := isProbabilityMeasure_twoPointLaw hab
  have hν := memLp_two_twoPointLaw (a := 1 / 3) (b := 2 / 3) (by simp) (by simp)
  have hm : ∫ k : ℕ, (k : ℝ) ∂twoPointLaw (1 / 3) (2 / 3) = 4 / 3 := by
    rw [integral_twoPointLaw (by simp) (by simp)]; simp [ENNReal.toReal_div]; norm_num
  have hvar_ν : Var[fun k : ℕ => (k : ℝ); twoPointLaw (1 / 3) (2 / 3)] = 8 / 9 := by
    rw [variance_twoPointLaw hab]; simp [ENNReal.toReal_div]; norm_num
  have hq : (twoPointLaw (1 / 3) (2 / 3)).extinctionProb = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈
        {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ pgf id (twoPointLaw (1 / 3) (2 / 3)) s = s} := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [pgf_twoPointLaw (by simp) (by simp)]; simp [ENNReal.toReal_div]; norm_num
    rw [setOf_pgf_eq_self_eq_pair _ (by simp [twoPointLaw]) isLeast_extinctionProb] at hmem
    rcases hmem with h | h
    · exact h.symm
    · norm_num at h
  obtain ⟨W, hW_lp, -, -, hmean, hvar, hzero⟩ :=
    isGaltonWatson_coord.exists_tendsto_eLpNorm_two hν (by rw [hm]; norm_num)
  exact ⟨W, hW_lp, hmean, by rw [hvar, hvar_ν, hm]; norm_num, hzero.trans hq⟩

/-- Sharpness of `1 < m` at criticality (`m = 1`): for `ν = (1/2) δ_0 + (1/2) δ_2`, the offspring
law has a second moment with `m = 1` and `σ² = 1`, yet `Var(W n) = n → ∞` so `W n` has no `L²`
limit, and `W n → 0` almost surely so its almost-sure limit has mean `0 ≠ 1`. -/
example :
    have : IsProbabilityMeasure (twoPointLaw (1 / 2) (1 / 2)) :=
      isProbabilityMeasure_twoPointLaw (ennreal_div_add_div_eq_one (by norm_num) (by simp)
        (by norm_num))
    let P := markovChainLaw (dirac 1) (twoPointLaw (1 / 2) (1 / 2)).gwKernel
    let m := ∫ k : ℕ, (k : ℝ) ∂twoPointLaw (1 / 2) (1 / 2)
    MemLp (fun k : ℕ => (k : ℝ)) 2 (twoPointLaw (1 / 2) (1 / 2)) ∧ m = 1 ∧
      (∀ n, Var[fun x : ℕ → ℕ => (x n : ℝ) / m ^ n; P] = n) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)) ∧
      ¬ ∃ W : (ℕ → ℕ) → ℝ, MemLp W 2 P ∧
        Tendsto (fun n => eLpNorm (fun x => (x n : ℝ) / m ^ n - W x) 2 P) atTop (𝓝 0) := by
  have hab := ennreal_div_add_div_eq_one (p := 1) (q := 1) (d := 2) (by norm_num) (by simp)
    (by norm_num)
  intro _ P m
  have := isProbabilityMeasure_twoPointLaw hab
  have hν := memLp_two_twoPointLaw (a := 1 / 2) (b := 1 / 2) (by simp) (by simp)
  have hm : ∫ k : ℕ, (k : ℝ) ∂twoPointLaw (1 / 2) (1 / 2) = 1 := by
    rw [integral_twoPointLaw (by simp) (by simp)]; simp
  have hvar_ν : Var[fun k : ℕ => (k : ℝ); twoPointLaw (1 / 2) (1 / 2)] = 1 := by
    rw [variance_twoPointLaw hab]; simp; norm_num
  have hvar_n (n : ℕ) : Var[fun x : ℕ → ℕ => (x n : ℝ) / m ^ n; P] = n := by
    dsimp only [m, P]; simp only [hm, one_pow, div_one]
    rw [isGaltonWatson_coord.variance_eq_of_eq_one hν hm n, hvar_ν, mul_one]
  have hq : (twoPointLaw (1 / 2) (1 / 2)).extinctionProb = 1 := by
    refine extinctionProb_eq_one_iff.2 ⟨?_, by simp [twoPointLaw]⟩
    rw [offspringMean_eq_ofReal_integral (hν.integrable one_le_two), hm, ENNReal.ofReal_one]
  refine ⟨hν, hm, hvar_n, ae_tendsto_div_pow_zero_of_extinctionProb_eq_one hq _,
    not_exists_l2_limit_of_tendsto_variance_atTop hν
      (tendsto_natCast_atTop_atTop.congr fun n => (hvar_n n).symm)⟩

/-- Sharpness of `1 < m` in the subcritical regime (`0 < m < 1`): for
`ν = (3/4) δ_0 + (1/4) δ_2`, we have `m = 1/2`, `σ² = 3/4`, `Var(W n) = 3 (2 ^ n - 1) → ∞`, so
no `L²` limit exists, and `W n → 0` almost surely. -/
example :
    have : IsProbabilityMeasure (twoPointLaw (3 / 4) (1 / 4)) :=
      isProbabilityMeasure_twoPointLaw (ennreal_div_add_div_eq_one (by norm_num) (by simp)
        (by norm_num))
    let P := markovChainLaw (dirac 1) (twoPointLaw (3 / 4) (1 / 4)).gwKernel
    let m := ∫ k : ℕ, (k : ℝ) ∂twoPointLaw (3 / 4) (1 / 4)
    MemLp (fun k : ℕ => (k : ℝ)) 2 (twoPointLaw (3 / 4) (1 / 4)) ∧ m = 1 / 2 ∧
      (∀ n, Var[fun x : ℕ → ℕ => (x n : ℝ) / m ^ n; P] = 3 * ((2 : ℝ) ^ n - 1)) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => (x n : ℝ) / m ^ n) atTop (𝓝 0)) ∧
      ¬ ∃ W : (ℕ → ℕ) → ℝ, MemLp W 2 P ∧
        Tendsto (fun n => eLpNorm (fun x => (x n : ℝ) / m ^ n - W x) 2 P) atTop (𝓝 0) := by
  have hab := ennreal_div_add_div_eq_one (p := 3) (q := 1) (d := 4) (by norm_num) (by simp)
    (by norm_num)
  intro _ P m
  have := isProbabilityMeasure_twoPointLaw hab
  have hν := memLp_two_twoPointLaw (a := 3 / 4) (b := 1 / 4) (by simp) (by simp)
  have hm : ∫ k : ℕ, (k : ℝ) ∂twoPointLaw (3 / 4) (1 / 4) = 1 / 2 := by
    rw [integral_twoPointLaw (by simp) (by simp)]; simp; norm_num
  have hvar_ν : Var[fun k : ℕ => (k : ℝ); twoPointLaw (3 / 4) (1 / 4)] = 3 / 4 := by
    rw [variance_twoPointLaw hab]; simp; norm_num
  have hvar_n (n : ℕ) : Var[fun x : ℕ → ℕ => (x n : ℝ) / m ^ n; P] = 3 * ((2 : ℝ) ^ n - 1) := by
    dsimp only [m, P]
    rw [isGaltonWatson_coord.variance_div_pow hν (by rw [hm]; norm_num) (by rw [hm]; norm_num) n,
      hvar_ν, hm]; ring
  have hq : (twoPointLaw (3 / 4) (1 / 4)).extinctionProb = 1 := by
    refine extinctionProb_eq_one_iff.2 ⟨?_, by simp [twoPointLaw]⟩
    rw [offspringMean_eq_ofReal_integral (hν.integrable one_le_two), hm]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have hatTop : Tendsto (fun n : ℕ => 3 * ((2 : ℝ) ^ n - 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_add
      tendsto_const_nhds).const_mul_atTop (by norm_num)
  exact ⟨hν, hm, hvar_n, ae_tendsto_div_pow_zero_of_extinctionProb_eq_one hq _,
    not_exists_l2_limit_of_tendsto_variance_atTop hν (hatTop.congr fun n => (hvar_n n).symm)⟩

end Examples

end MeasureTheory.Measure
