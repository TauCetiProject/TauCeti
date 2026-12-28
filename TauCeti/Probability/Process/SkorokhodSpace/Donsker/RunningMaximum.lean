/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.Algebra.Order.GroupWithZero.PartialSups
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.FirstPassage
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Process.SkorokhodSpace.Donsker
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Modification

/-!
# Running maxima and first-passage times of random walks

Let `ξ 0, ξ 1, …` be independent identically distributed square-integrable real variables with mean
`m` and variance `σ²`, and let `S j = ξ 0 + ⋯ + ξ (j - 1) - j m` be the centred random walk.
Donsker's theorem (`ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_brownian`) says that
the paths `t ↦ S ⌊n t⌋ / √n` converge in law to `σ B`, where `B` is a Brownian motion, for the J1
topology. This file applies the mapping theorem to two functionals of the path.

* The *running supremum* is continuous. So the paths `t ↦ max_{j ≤ ⌊n t⌋} S j / √n` converge in law
  to the running supremum of `σ B`. Jointly with the walk, they converge in law at any finite set of
  times, as the paths of `B` are almost surely continuous. At time `1`, where the law of the limit
  is known by the reflection principle, `max_{j ≤ n} S j / √n` converges in law to `|Z|`, with `Z` a
  centred normal variable of variance `σ²`. This is a theorem of Erdős and Kac.
* The *first-passage time* above a level `a` is almost surely continuous at `σ B`, unless
  `σ = a = 0`. So `T n / n` converges in law to the first-passage time of `σ B` above `a`, where
  `T n` is the first `j` with `S j / √n > a`, or `∞`. In the excluded case, almost surely the
  walk and the limit stay at `0` and both times are `∞`, so the statement holds for all `σ` and `a`.
  For `σ ≠ 0` and `a > 0`, the limit has the Lévy law of scale `(a / σ) ^ 2`
  (`ProbabilityTheory.IsBrownianReal.hasLaw_toReal_firstPassage`).

## Main results

In the namespace `ProbabilityTheory.iIndepFun`:

* `tendstoInDistribution_stepPath_partialSups_brownian`: convergence in law of the running maxima,
  as càdlàg paths.
* `tendstoInDistribution_inv_sqrt_mul_prodMk_partialSups`: joint convergence in law of the walk and
  of its running maximum at finitely many times.
* `tendstoInDistribution_inv_sqrt_mul_partialSups`: the theorem of Erdős and Kac.
* `tendstoInDistribution_firstPassage_brownian`: convergence in law of the first-passage times.

## References

* P. Erdős and M. Kac, *On certain limit theorems of the theory of probability*, Bulletin of the
  American Mathematical Society 52 (1946), 292–302.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §8 and §9,
  for functionals of random walks and of Brownian motion through Donsker's theorem.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ}

/-- **Convergence in law of the running maximum of a random walk, as a path.** Let `ξ` be
independent identically distributed square-integrable real variables, and let `S j` be the centred
sum `∑ i < j, ξ i - j 𝔼[ξ 0]`. Then the paths `t ↦ max_{j ≤ ⌊n t⌋} S j / √n` converge in
distribution, for the J1 topology, to the running supremum of `σ B`, where `σ²` is the variance of
`ξ 0` and `B` is a pre-Brownian motion. As in Donsker's theorem, the limit `σ B` is given as a
random càdlàg path `Z` with `Z t = σ B t` almost surely for each time `t`. -/
theorem tendstoInDistribution_stepPath_partialSups_brownian {B : ℝ≥0 → Ω' → ℝ} {Z : Ω' → Cadlag ℝ}
    (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P)
    (hB : IsPreBrownianReal B P') (hZ : ∀ t, ∀ᵐ ω ∂P', Z ω t = √(Var[ξ 0; P]) * B t ω) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Cadlag.stepPath n
        (partialSups fun j ↦ (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0]))) atTop
      (fun ω ↦ (Z ω).runningSup) (fun _ ↦ P) P' := by
  simpa only [Function.comp_def, Cadlag.runningSup_stepPath] using
    (hξ.tendstoInDistribution_stepPath_brownian hident hL2 hB hZ).continuous_comp
      Cadlag.continuous_runningSup

/-- **Joint limit of a random walk and of its running maximum at finitely many times.** Let `ξ` be
independent identically distributed square-integrable real variables, and let `S j` be the centred
sum `∑ i < j, ξ i - j 𝔼[ξ 0]`. For every finite set of times `t`, the pairs of `S ⌊n t⌋ / √n` and
`max_{j ≤ ⌊n t⌋} S j / √n` converge jointly in distribution to the pairs of `σ B t` and
`σ sup_{s ≤ t} B s`, where `σ²` is the variance of `ξ 0` and `B` is a Brownian motion. The paths of
`B` must be almost surely continuous, as the limit involves their suprema. If the variance is `0`,
both components of the limit are `0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_prodMk_partialSups {B : ℝ≥0 → Ω' → ℝ}
    (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P)
    (hB : IsBrownianReal B P') (J : Finset ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω (t : J) ↦
        ((√n)⁻¹ * (∑ i ∈ Finset.range ⌊n * (t : ℝ≥0)⌋₊, ξ i ω - ⌊n * (t : ℝ≥0)⌋₊ * P[ξ 0]),
          (√n)⁻¹ * partialSups (fun j ↦ ∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])
            ⌊n * (t : ℝ≥0)⌋₊)) atTop
      (fun ω (t : J) ↦
        (√(Var[ξ 0; P]) * B t ω, √(Var[ξ 0; P]) * ⨆ s : Iic (t : ℝ≥0), B s ω))
      (fun _ ↦ P) P' := by
  obtain ⟨W, -, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  let Z (ω : Ω') : Cadlag ℝ := .ofContinuous ⟨fun t ↦ √(Var[ξ 0; P]) * W t ω, by fun_prop⟩
  have h := (hξ.tendstoInDistribution_stepPath_brownian hident hL2 hW.toIsPreBrownianReal (Z := Z)
    fun _ ↦ .of_forall fun _ ↦ by simp [Z]).cadlag_eval_prodMk_runningSup (J := J) fun t _ ↦
      .of_forall fun ω ↦ (Cadlag.mem_range_ofContinuous.1 (mem_range_self _)).continuousAt
  refine h.congr (fun n ↦ .of_forall fun ω ↦ funext fun t ↦ ?_) ?_
  · simp [partialSups_const_mul₀]
  · filter_upwards [hWB] with ω hω
    ext t : 1
    simp [Z, Cadlag.runningSup_apply, sSup_image', hω, Real.mul_iSup_of_nonneg]

/-- **Erdős–Kac theorem for the maximum of a random walk.** Let `ξ` be independent identically
distributed square-integrable real variables, and let `S j` be the centred sum
`∑ i < j, ξ i - j 𝔼[ξ 0]`. Then `max_{j ≤ n} S j / √n` converges in distribution to `|Z|`, where `Z`
is a centred normal variable with the variance of `ξ 0`, on any probability space. If the variance
is `0`, the limit is almost surely `0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_partialSups {Z : Ω' → ℝ} (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P)
    (hZ : HasLaw Z (gaussianReal 0 Var[ξ 0; P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ *
        partialSups (fun j ↦ ∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0]) n) atTop
      (fun ω ↦ |Z ω|) (fun _ ↦ P) P' := by
  -- Apply Donsker's theorem with the limit on Wiener space, at time `1`.
  have h := (hξ.tendstoInDistribution_stepPath_brownian hident hL2
    isPreBrownianReal_eval_wienerMeasure (Z := fun ω ↦ Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω))
    fun _ ↦ .of_forall fun _ ↦ by simp).cadlag_runningSup_apply (t := 1)
      (.of_forall fun ω ↦ (Cadlag.mem_range_ofContinuous.1 (mem_range_self _)).continuousAt)
  have hmax (n : ℕ) (ω : Ω) : (Cadlag.stepPath n fun j ↦
      (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])).runningSup 1 =
        (√n)⁻¹ * partialSups (fun j ↦ ∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0]) n := by
    simp [partialSups_const_mul₀]
  simp only [hmax] at h
  -- By the reflection principle, both limits have the law of `|σ N|` with `N` standard normal.
  have hlim := isBrownianReal_eval_wienerMeasure.hasLaw_runningSup_apply (σ := √(Var[ξ 0; P]))
    (Z := fun ω ↦ Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω)) (.of_forall fun ω t ↦ by simp) 1
  have hσ : HasLaw (√(Var[ξ 0; P]) * ·) (gaussianReal 0 Var[ξ 0; P].toNNReal) (gaussianReal 0 1) :=
    ⟨by fun_prop, Probability.gaussianReal_zero_one_map_const_mul _
      (by simp [Real.sq_sqrt, variance_nonneg])⟩
  have habs : HasLaw (fun ω ↦ |Z ω|) ((gaussianReal 0 1).map fun x ↦ |√(Var[ξ 0; P]) * x|) P' :=
    .comp_of_hasLaw_comp (f := fun x : ℝ ↦ |x|) (by fun_prop) hσ hZ (hasLaw_map (by fun_prop))
  exact h.congr_map h.forall_aemeasurable habs.aemeasurable (.of_forall fun _ ↦ rfl)
    (hlim.map_eq.trans habs.map_eq.symm)

/-- **Convergence in law of the first-passage times of a random walk.** Let `ξ` be independent
identically distributed square-integrable real variables, and let `S j` be the centred sum
`∑ i < j, ξ i - j 𝔼[ξ 0]`. For every real level `a`, the first `j` with `a < S j / √n`, divided by
`n`, converges in distribution in `[0, ∞]` to the first-passage time above `a` of `σ B`, where `σ²`
is the variance of `ξ 0` and `B` is a pre-Brownian motion. The time is `∞` if there is no such `j`.
As in Donsker's theorem, the limit `σ B` is given as a random càdlàg path `Z` with `Z t = σ B t`
almost surely for each time `t`. -/
theorem tendstoInDistribution_firstPassage_brownian {B : ℝ≥0 → Ω' → ℝ} {Z : Ω' → Cadlag ℝ}
    (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P)
    (hB : IsPreBrownianReal B P') (hZ : ∀ t, ∀ᵐ ω ∂P', Z ω t = √(Var[ξ 0; P]) * B t ω) (a : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ⨅ (j : ℕ) (_ : a < (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])), (j / n : ℝ≥0∞))
      atTop (fun ω ↦ (Z ω).firstPassage a) (fun _ ↦ P) P' := by
  have hD := hξ.tendstoInDistribution_stepPath_brownian hident hL2 hB hZ
  -- Almost surely, `Z` is the path of a multiple of a Brownian motion `W` with continuous paths.
  obtain ⟨W, -, hWc, hW, hWB⟩ := hB.exists_continuous_modification
  have hZW : ∀ᵐ ω ∂P', ∀ t, Z ω t = √(Var[ξ 0; P]) * W t ω := by
    have h : Z =ᵐ[P'] fun ω ↦ Cadlag.ofContinuous ⟨fun t ↦ √(Var[ξ 0; P]) * W t ω, by fun_prop⟩ :=
      dense_univ.cadlag_ae_eq fun t _ ↦ by
        filter_upwards [hZ t, hWB t] with ω h1 h2
        simp [h1, h2]
    filter_upwards [h] with ω hω t
    simp [hω]
  suffices h : TendstoInDistribution (fun (n : ℕ) ω ↦ (Cadlag.stepPath n fun j ↦
      (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])).firstPassage a) atTop
      (fun ω ↦ (Z ω).firstPassage a) (fun _ ↦ P) P' by
    simpa only [Cadlag.firstPassage_stepPath, ENNReal.coe_natCast] using h
  by_cases hσ : Var[ξ 0; P] = 0
  · -- The steps are almost surely constant, so the paths are almost surely the zero path.
    have hzero : ∀ᵐ ω ∂P, ∀ i, ξ i ω = P[ξ 0] := ae_all_iff.2 fun i ↦ by
      have := ae_eq_integral_of_variance_eq_zero ((hident i).memLp_iff.2 hL2)
        ((hident i).variance_eq.trans hσ)
      simpa only [(hident i).integral_eq] using this
    refine (TendstoInDistribution.const_const (c := Cadlag.firstPassage a (.const 0))).congr
      (fun n ↦ ?_) ?_
    · filter_upwards [hzero] with ω hω
      simp [hω]
    · filter_upwards [hZW] with ω hω
      rw [show Z ω = .const 0 from Cadlag.ext fun t ↦ by simp [hω t, hσ]]
  · exact hW.tendstoInDistribution_firstPassage
      (.inl (Real.sqrt_ne_zero'.2 ((variance_nonneg _ _).lt_of_ne' hσ))) hZW hD

end ProbabilityTheory.iIndepFun
