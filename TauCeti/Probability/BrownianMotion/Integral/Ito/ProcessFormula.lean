/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.QuadraticSums.TimeDependent
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.QuadraticVariation
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Itô's formula for an Itô process

Let `W` be a pre-Brownian motion relative to a filtration, and let `X` be an adapted process with
almost surely `X t = X 0 + ∫₀ᵗ β s ds + I t` for all `t`, where `I` is an Itô integral of `H` and
almost every path of `β` is integrable on finite horizons. Let `f t x` be of class `C¹` in `(t, x)`
and of class `C²` in `x`, with a jointly continuous second derivative in `x`. Then almost surely,
for all `t`,

`f t (X t) = f 0 (X 0)`
`  + ∫₀ᵗ (∂f/∂t + β s ∂f/∂x + 1/2 (H s)² ∂²f/∂x²) (s, X s) ds + J t`,

where `J` is an Itô integral of a predictable version of `∂f/∂x (s, X s) H s`. No moments and no
bounds on the derivatives of `f` are assumed, and the filtration need not satisfy the usual
conditions.

At a fixed time, the pathwise Taylor expansion along fine grids
(`ContinuousOn.tendsto_sub_sum_deriv_mul_sub_sum_iteratedDeriv_mul_sq`) reduces the formula to the
limits of two kinds of sums over the increments of `I`. The sums weighted with `∂f/∂x` converge in
probability to `J` (`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub_of_mul`), and
the sums of the squared increments weighted with `∂²f/∂x²` converge in probability to
`∫₀ᵗ ∂²f/∂x² (s, X s) (H s)² ds`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub_sq`). Both sides have continuous
paths, so the formula holds at all times outside one null set.

## Main results

* `TauCeti.Probability.IsItoIntegral.exists_ito_formula_of_eq_add_integral`: the formula with the
  existence of `J`. Since `∂f/∂x (s, X s) H s` need not be predictable, `J` is an Itô integral of a
  predictable version.
* `TauCeti.Probability.IsItoIntegral.ito_formula_of_eq_add_integral`: the formula for a given Itô
  integral `J` of any predictable version of `∂f/∂x (s, X s) H s`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 3.3.6.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I J X β : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ → ℝ}

/-- The drift in Itô's formula is integrable along every path along which its data are. -/
private theorem integrable_ito_drift (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hf₂ : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t))) {x b h : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hx : Continuous x) (hb : Integrable b (timeMeasure T))
    (hh : Integrable (fun s ↦ h s ^ 2) (timeMeasure T)) :
    Integrable (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s) +
      1 / 2 * h s ^ 2 * iteratedDeriv 2 (f s) (x s)) (timeMeasure T) ∧
    Integrable (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s))
      (timeMeasure T) ∧
    Integrable (fun s : ℝ≥0 ↦ iteratedDeriv 2 (f s) (x s) * h s ^ 2) (timeMeasure T) := by
  have hp : Continuous fun s : ℝ≥0 ↦ ((s : ℝ), x s) := NNReal.continuous_coe.prodMk hx
  have hmul {u v : ℝ≥0 → ℝ} (hu : Integrable u (timeMeasure T)) (hv : Continuous v) :
      Integrable (fun s ↦ u s * v s) (timeMeasure T) := by
    rw [integrable_timeMeasure_iff] at hu ⊢
    exact hu.mul_continuousOn (hv.comp continuous_real_toNNReal).continuousOn
  have h₁ := (memLp_one_iff_integrable.1
    (((continuous_deriv_slice_left hf).comp hp).memLp_timeMeasure 1 T)).add
      (hmul hb ((continuous_deriv_slice_right hf).comp hp))
  have h₂ := hmul hh (hf₂.comp hp)
  exact ⟨(h₁.add (h₂.const_mul (1 / 2))).congr (.of_forall fun s ↦ by
    simp only [Pi.add_apply, Function.comp_apply, Function.uncurry_apply_pair, mul_assoc]),
    h₁, h₂.congr (.of_forall fun _ ↦ mul_comm _ _)⟩

/-- The pathwise part of Itô's formula: along one path, the limits of the three sums over the
increments of `y` give the formula at the time `t`. -/
private theorem eq_add_integral_add_of_tendsto (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hf₂ : ∀ t, ContDiff ℝ 2 (f t))
    (hf₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t)))
    {x y b h : ℝ≥0 → ℝ} {t : ℝ≥0} {j q : ℝ} (hy : Continuous y) (hxc : Continuous x)
    (hb : Integrable b (timeMeasure t)) (hh : Integrable (fun s ↦ h s ^ 2) (timeMeasure t))
    (hx : ∀ s, x s = x 0 + ∫ r, b r ∂timeMeasure s + y s) {n : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0}
    {δ : ℕ → ℝ} (hgrid : ∀ k, MonotoneOn (grid k) (Iic (n k))) (hzero : ∀ k, grid k 0 = 0)
    (hlast : ∀ k, grid k (n k) = t)
    (hmesh : ∀ k i, i < n k → (grid k (i + 1) : ℝ) - grid k i ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (h₁ : Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      deriv (f (grid k i)) (x (grid k i)) * (y (grid k (i + 1)) - y (grid k i))) atTop (𝓝 j))
    (h₂ : Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      iteratedDeriv 2 (f (grid k i)) (x (grid k i)) * (y (grid k (i + 1)) - y (grid k i)) ^ 2)
      atTop (𝓝 (∫ s, iteratedDeriv 2 (f s) (x s) * h s ^ 2 ∂timeMeasure t)))
    (h₃ : Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), (y (grid k (i + 1)) - y (grid k i)) ^ 2)
      atTop (𝓝 q)) :
    f t (x t) = f 0 (x 0) + ∫ s, (deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s) +
      1 / 2 * h s ^ 2 * iteratedDeriv 2 (f s) (x s)) ∂timeMeasure t + j := by
  have hy0 : y 0 = 0 := by simpa using hx 0
  have hxs (s : ℝ≥0) : x 0 + (∫ r in (0 : ℝ)..s, b r.toNNReal) + y s = x s := by
    rw [hx s, integral_timeMeasure]
  have hT := ContinuousOn.tendsto_sub_sum_deriv_mul_sub_sum_iteratedDeriv_mul_sq (f := f)
    (l := atTop) (y := fun u ↦ y u.toNNReal) (β := fun u ↦ b u.toNNReal)
    (A := fun u ↦ x 0 + ∫ r in (0 : ℝ)..u, b r.toNNReal) (a := 0) (b := t)
    (τ := fun k i ↦ (grid k i : ℝ)) (hy.comp continuous_real_toNNReal).continuousOn hf hf₂ hf₂c
    (integrable_timeMeasure_iff.1 hb) (by simp) (fun k ↦ NNReal.coe_mono.comp_monotoneOn (hgrid k))
    (fun k ↦ congrArg NNReal.toReal (hzero k)) (fun k ↦ congrArg NNReal.toReal (hlast k)) hmesh hδ
    (C := q + 1) (by simpa using h₃.eventually_le_const (lt_add_one q))
  simp only [hxs, Real.toNNReal_coe, Real.toNNReal_zero, intervalIntegral.integral_same, hy0,
    add_zero] at hT
  have huniq := tendsto_nhds_unique hT ((tendsto_const_nhds.sub h₁).sub (h₂.const_mul (1 / 2)))
  have hdrift : ∫ u in (0 : ℝ)..t, (deriv (fun r ↦ f r (x 0 + (∫ r in (0 : ℝ)..u, b r.toNNReal) +
      y u.toNNReal)) u + b u.toNNReal * deriv (f u) (x 0 + (∫ r in (0 : ℝ)..u, b r.toNNReal) +
        y u.toNNReal)) =
      ∫ s, (deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s)) ∂timeMeasure t := by
    rw [integral_timeMeasure]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    lift u to ℝ≥0 using hu.1
    simp only [Real.toNNReal_coe, hxs]
  rw [hdrift] at huniq
  obtain ⟨-, hi₁, hi₂⟩ := integrable_ito_drift hf hf₂c hxc hb hh
  have hsplit : ∫ s, (deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s) +
      1 / 2 * h s ^ 2 * iteratedDeriv 2 (f s) (x s)) ∂timeMeasure t =
      ∫ s, (deriv (fun r ↦ f r (x s)) s + b s * deriv (f s) (x s)) ∂timeMeasure t +
        1 / 2 * ∫ s, iteratedDeriv 2 (f s) (x s) * h s ^ 2 ∂timeMeasure t := by
    rw [← integral_const_mul, ← integral_add hi₁ (hi₂.const_mul _)]
    exact integral_congr_ae (.of_forall fun s ↦ by ring)
  rw [hsplit, huniq]
  ring

/-- Itô's formula at a fixed time, for a predictable process. -/
private theorem ito_formula_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hXp : IsStronglyPredictable ℱ X)
    (hβ : ∀ᵐ ω ∂P, ∀ T, Integrable (β · ω) (timeMeasure T))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hf₂ : ∀ t, ContDiff ℝ 2 (f t))
    (hf₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t)))
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ deriv (f t) (X t ω) * H t ω) J) (t : ℝ≥0) :
    (fun ω ↦ f t (X t ω)) =ᵐ[P] fun ω ↦ f 0 (X 0 ω) +
      ∫ s, (deriv (fun r ↦ f r (X s ω)) s + β s ω * deriv (f s) (X s ω) +
        1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω)) ∂timeMeasure t + J t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨grid, δ, hgrid, hzero, hlast, hmesh, hδ⟩ :=
    NNReal.exists_seq_monotone_grid (zero_le (a := t))
  have hmesh' (k j : ℕ) (_ : j < k + 1) := hmesh k j
  have hgrid' (k : ℕ) := (hgrid k).monotoneOn (Iic (k + 1))
  have hc {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
      ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ g t (X t ω) :=
    hXc.mono fun ω h ↦ hg.comp (NNReal.continuous_coe.prodMk h)
  have hpred {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
      IsStronglyPredictable ℱ fun (t : ℝ≥0) ω ↦ g t (X t ω) :=
    hXp.continuous_comp_time (g := fun (t : ℝ≥0) x ↦ g t x)
      (hg.comp (NNReal.continuous_coe.prodMap continuous_id))
  have hd : Continuous (Function.uncurry fun t ↦ deriv (f t)) := continuous_deriv_slice_right hf
  -- The limits in probability of the three sums over the increments of `I`.
  have h1 := hI.tendstoInMeasure_sum_mul_sub_of_mul hW
    (hpred hd) hJ hgrid' hzero hlast hmesh' hδ
    ((hc hd).mono fun _ h _ _ ↦ h.continuousWithinAt)
    ((hc hd).mono fun _ h ↦
      isCompact_Icc.bddAbove_image h.norm.continuousOn)
  have h2 := hI.tendstoInMeasure_sum_mul_sub_sq hW (hpred hf₂c).stronglyAdapted
    (hc hf₂c) hgrid' hzero hlast hmesh' hδ
  have h3 := hI.tendstoInMeasure_sum_range_sub_sq hW hgrid' hzero hlast hmesh' hδ
  obtain ⟨ns, hns, hlim⟩ := (h1.prodMk (h2.prodMk h3)).exists_seq_tendsto_ae
  filter_upwards [hlim, hβ, hX, hXc, hI.ae_continuous,
    hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω hβω hXω hXcω hIω hHω
  exact eq_add_integral_add_of_tendsto hf hf₂ hf₂c hIω hXcω (hβω t) (hHω t).integrable_sq hXω
    (fun k ↦ hgrid' (ns k)) (fun k ↦ hzero _) (fun k ↦ hlast _) (fun k ↦ hmesh' (ns k))
    (hδ.comp hns.tendsto_atTop) hω.fst_nhds hω.snd_nhds.fst_nhds hω.snd_nhds.snd_nhds

/-- An Itô process has almost surely continuous paths. -/
private theorem ae_continuous_of_eq_add_integral (hI : IsItoIntegral ℱ P W H I)
    (hβ : ∀ᵐ ω ∂P, ∀ T, Integrable (β · ω) (timeMeasure T))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω) :
    ∀ᵐ ω ∂P, Continuous (X · ω) := by
  filter_upwards [hX, hβ, hI.ae_continuous] with ω h1 h2 h3
  exact (((continuous_integral_timeMeasure h2).const_add (X 0 ω)).add h3).congr
    fun t ↦ (h1 t).symm

/-- **Existence form of Itô's formula for an Itô process.** Let `X` be an adapted process with
almost surely `X t = X 0 + ∫₀ᵗ β s ds + I t` for all `t`, where almost every path of `β` is
integrable on every finite horizon and `I` is an Itô integral of `H` against a pre-Brownian motion
relative to the filtration. Let `f t x` be of class `C¹` in `(t, x)` and of class `C²` in `x`, with
a jointly continuous second derivative in `x`. There are a predictable version `G` of
`∂f/∂x (s, X s) H s` and a progressive Itô integral `J` of `G` such that almost surely for all `t`,
`f t (X t)` is the sum of `f 0 (X 0)`, of
`∫₀ᵗ (∂f/∂t + β s ∂f/∂x + 1/2 (H s)² ∂²f/∂x²) (s, X s) ds` and of `J t`. The process `J` is a local
martingale, and the drift of `f t (X t)` is integrable on finite horizons along almost every path,
so that `f t (X t)` is again an Itô process. -/
theorem exists_ito_formula_of_eq_add_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hXa : StronglyAdapted ℱ X)
    (hβ : ∀ᵐ ω ∂P, ∀ T, Integrable (β · ω) (timeMeasure T))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hf₂ : ∀ t, ContDiff ℝ 2 (f t))
    (hf₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t))) :
    ∃ G J : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W G J ∧ IsStronglyProgressive ℱ J ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ J P ∧
      (∀ T, Function.uncurry (fun (t : ℝ≥0) ω ↦ deriv (f t) (X t ω) * H t ω)
        =ᵐ[(timeMeasure T).prod P] Function.uncurry G) ∧
      (∀ᵐ ω ∂P, ∀ T, Integrable (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (X s ω)) s +
        β s ω * deriv (f s) (X s ω) + 1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω))
        (timeMeasure T)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f t (X t ω) = f 0 (X 0 ω) +
        ∫ s, (deriv (fun r ↦ f r (X s ω)) s + β s ω * deriv (f s) (X s ω) +
          1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω)) ∂timeMeasure t + J t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hXc := hI.ae_continuous_of_eq_add_integral hβ hX
  have hdrift : ∀ᵐ ω ∂P, ∀ T, Integrable (fun s : ℝ≥0 ↦ deriv (fun r ↦ f r (X s ω)) s +
      β s ω * deriv (f s) (X s ω) + 1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω))
      (timeMeasure T) := by
    filter_upwards [hXc, hβ, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h1 h2 h3 T
    exact (integrable_ito_drift hf hf₂c h1 (h2 T) (h3 T).integrable_sq).1
  -- Replace `X` by a predictable version.
  obtain ⟨V, hVp, hVc, hVX⟩ := hXa.exists_isStronglyPredictable_indist_of_ae_continuous hXc
  have hc : Continuous (Function.uncurry fun (t : ℝ≥0) x ↦ deriv (f t) x) :=
    (continuous_deriv_slice_right hf).comp (NNReal.continuous_coe.prodMap continuous_id)
  obtain ⟨J, hJ, hJp, hJm⟩ := (hI.locallyBrownianIntegrable.mul_of_ae_continuous
    (hVp.continuous_comp_time hc) (hVc.mono fun ω h ↦
      hc.comp (continuous_id.prodMk h))).exists_isItoIntegral hW
  simp only [mul_comm (H _ _)] at hJ
  have hV : ∀ᵐ ω ∂P, ∀ t, V t ω = V 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω := by
    filter_upwards [hX, hVX] with ω h1 h2 t
    rw [h2, h2, h1]
  refine ⟨_, J, hJ, hJp, hJm, fun T ↦ ?_, hdrift, ?_⟩
  · filter_upwards [hVX.uncurry_ae_eq_prod (timeMeasure T)] with p hp
    simp only [Function.uncurry] at hp ⊢
    rw [hp]
  · refine indist_of_forall_ae_eq (hXc.mono fun ω h ↦
      hf.continuous.comp (NNReal.continuous_coe.prodMk h)) ?_ fun t ↦ ?_
    · filter_upwards [hdrift, hJ.ae_continuous] with ω h1 h2
      exact ((continuous_integral_timeMeasure h1).const_add _).add h2
    · filter_upwards [ito_formula_ae_eq hW hI hVp hβ hV hVc hf hf₂ hf₂c hJ t, hVX] with ω h1 h2
      simpa only [h2] using h1

/-- **Itô's formula for an Itô process.** Let `X` be an adapted process with almost surely
`X t = X 0 + ∫₀ᵗ β s ds + I t` for all `t`, where almost every path of `β` is integrable on every
finite horizon and `I` is an Itô integral of `H` against a pre-Brownian motion relative to the
filtration. Let `f t x` be of class `C¹` in `(t, x)` and of class `C²` in `x`, with a jointly
continuous second derivative in `x`. Let `J` be an Itô integral of a version `G` of
`∂f/∂x (s, X s) H s`, that is, of a predictable process equal to it almost everywhere on every
finite horizon. Then almost surely for all `t`, `f t (X t)` is the sum of `f 0 (X 0)`, of
`∫₀ᵗ (∂f/∂t + β s ∂f/∂x + 1/2 (H s)² ∂²f/∂x²) (s, X s) ds` and of `J t`. -/
theorem ito_formula_of_eq_add_integral {G : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hXa : StronglyAdapted ℱ X)
    (hβ : ∀ᵐ ω ∂P, ∀ T, Integrable (β · ω) (timeMeasure T))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hf₂ : ∀ t, ContDiff ℝ 2 (f t))
    (hf₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (f t)))
    (hG : ∀ T, Function.uncurry (fun (t : ℝ≥0) ω ↦ deriv (f t) (X t ω) * H t ω)
      =ᵐ[(timeMeasure T).prod P] Function.uncurry G) (hJ : IsItoIntegral ℱ P W G J) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f t (X t ω) = f 0 (X 0 ω) +
      ∫ s, (deriv (fun r ↦ f r (X s ω)) s + β s ω * deriv (f s) (X s ω) +
        1 / 2 * H s ω ^ 2 * iteratedDeriv 2 (f s) (X s ω)) ∂timeMeasure t + J t ω := by
  obtain ⟨G', J', hJ', -, -, hG', -, hform⟩ :=
    hI.exists_ito_formula_of_eq_add_integral hW hXa hβ hX hf hf₂ hf₂c
  filter_upwards [hform, indist_of_ae_eq hW (fun T ↦ (hG T).symm.trans (hG' T)) hJ hJ']
    with ω h1 h2 t
  rw [h1, h2]

end TauCeti.Probability.IsItoIntegral
