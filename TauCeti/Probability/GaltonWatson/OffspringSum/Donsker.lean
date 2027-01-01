/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.BrownianMotion.Bridge.Stopped
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Combinatorics.Tree.Plane.FirstPassage
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.Donsker
import TauCeti.Probability.CentralLimitTheorem.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# The Łukasiewicz path of independent offspring numbers converges to Brownian motion

Let `ν` be an offspring law on `ℕ` with mean `1` and finite variance `σ² > 0`, and let
`W k = (x 0 - 1) + ⋯ + (x (k - 1) - 1)` be the Łukasiewicz path of independent offspring numbers of
law `ν`. By Donsker's theorem the path `k ↦ W k / (σ √n)`, `k ≤ n`, linearly interpolated at speed
`n`, converges in distribution to a Brownian motion on `[0, 1]`, in the space `C([0, 1], ℝ)`.

Before a time `a < 1`, the Brownian bridge has the density `p_{1-a}(B a, 0) / p_1(0, 0)` with
respect to Brownian motion `B`, where `p_t(x, y)` is Mathlib's `gaussianPDFReal x t y`. This file
proves that, for every bounded continuous `F`, the mean of `F` of the free path stopped at `a`,
weighted by this density at the value of the path at `a`, converges to the mean of `F` of the bridge
stopped at `a`. No conditioned path is studied here. When moreover `ν` has span `1`, this gives the
limit, before time `a`, of the path of offspring numbers conditioned on adding up to `n - 1`: see
`MeasureTheory.Measure.tendsto_integral_stopAt_interpolate_lukasiewiczPath_cond`.

## Main results

* `MeasureTheory.Measure.tendstoInDistribution_forestWalk_div_sqrt`: the central limit theorem for
  the walk of an infinite sequence of independent offspring numbers.
* `MeasureTheory.Measure.tendstoInDistribution_interpolate_forestWalk`: the limit of the walk of an
  infinite sequence of independent offspring numbers.
* `MeasureTheory.Measure.tendstoInDistribution_interpolate_lukasiewiczPath`: the limit of the
  Łukasiewicz path of a word of `n` independent letters.
* `MeasureTheory.Measure.tendsto_integral_stopAt_interpolate_lukasiewiczPath_mul`: the limit of the
  weighted means of a bounded continuous function of the path stopped at a time `a < 1`.

## References

* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570. Theorem 4, p. 564, deduces the invariance principle for
  conditioned sums, in `D[0, 1]`, from the one for free sums and a local limit theorem.
-/

public section

open Filter ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : Ω → C(I, ℝ)}

/-- **The central limit theorem for the walk of independent offspring numbers.** Let `ν` be a
probability measure on `ℕ` of mean `1` and finite second moment, of variance `σ²`. The Łukasiewicz
walk `W n` of an infinite sequence of independent numbers of law `ν`, divided by `√n`, converges in
distribution to `N(0, σ²)`, the point mass at `0` if `σ² = 0`. -/
theorem tendstoInDistribution_forestWalk_div_sqrt (hmean : ν.offspringMean = 1)
    (hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦ (forestWalk x n : ℝ) / √(n : ℝ)) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) (gaussianReal 0 Var[fun k : ℕ ↦ (k : ℝ); ν].toNNReal) := by
  have h := hL2.tendstoInDistribution_sum_comp_eval_infinitePi
  rw [integral_natCast_eq_one_of_offspringMean_eq_one hmean] at h
  simpa [forestWalk_eq_sum, Finset.sum_sub_distrib] using h

/-- **The walk of independent offspring numbers converges to Brownian motion.** Let `ν` be a
probability measure on `ℕ` of mean `1` and finite variance `σ² > 0`. The Łukasiewicz walk of an
infinite sequence of independent numbers of law `ν`, divided by `σ √n` and interpolated on `[0, 1]`
at speed `n`, converges in distribution to Brownian motion in `C(I, ℝ)`. A variance `Var[·; ν]` that
is infinite is `0` by convention, so `hvar` contains the finiteness. -/
theorem tendstoInDistribution_interpolate_forestWalk (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦ interpolate n fun j ↦
        (forestWalk x j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))) atTop B
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  set s := √(Var[fun k : ℕ ↦ (k : ℝ); ν])
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := memLp_two_of_variance_ne_zero .of_discrete hvar.ne'
  have hmean' : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hmean, ENNReal.toReal_one]
  have h0 : MeasurePreserving (fun x : ℕ → ℕ ↦ x 0) (infinitePi fun _ ↦ ν) ν :=
    measurePreserving_eval_infinitePi _ 0
  -- Apply Donsker's theorem to the numbers `x i / σ`, of mean `1 / σ` and variance `1`.
  have hD := iIndepFun.tendstoInDistribution_interpolate_brownian (P := infinitePi fun _ : ℕ ↦ ν)
    (ξ := fun i x ↦ (x i : ℝ) / s)
    ((Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).comp (fun _ k ↦ (k : ℝ) / s)
      fun _ ↦ .of_discrete)
    (fun i ↦ (identDistrib_eval_infinitePi ν i 0).comp (u := fun k : ℕ ↦ (k : ℝ) / s) .of_discrete)
    (by simpa only [div_eq_inv_mul, Function.comp_def] using
      (hL2.comp_measurePreserving h0).const_mul s⁻¹) hB
  have h1 : ∫ x : ℕ → ℕ, (x 0 : ℝ) / s ∂infinitePi (fun _ ↦ ν) = 1 / s := by
    rw [← hmean', ← integral_div]
    exact h0.hasLaw.integral_comp (f := fun k : ℕ ↦ (k : ℝ) / s) .of_discrete
  have hs2 : s ^ 2 = Var[fun k : ℕ ↦ (k : ℝ); ν] := Real.sq_sqrt hvar.le
  have h2 : Var[fun x : ℕ → ℕ ↦ (x 0 : ℝ) / s; infinitePi fun _ ↦ ν] = 1 := by
    simp only [div_eq_inv_mul]
    rw [h0.variance_fun_comp (f := fun k : ℕ ↦ s⁻¹ * (k : ℝ)) .of_discrete, variance_const_mul,
      inv_pow, hs2, inv_mul_cancel₀ hvar.ne']
  have hW (x : ℕ → ℕ) (j : ℕ) :
      (forestWalk x j : ℝ) = ∑ i ∈ Finset.range j, (x i : ℝ) - j := by
    simp [forestWalk_eq_sum, Finset.sum_sub_distrib]
  simp only [h1, h2, Real.sqrt_one, one_smul] at hD
  convert hD using 5 with n x j
  rw [hW, ← Finset.sum_div]
  ring

/-- **The free Łukasiewicz path converges to Brownian motion.** Let `ν` be a probability measure on
`ℕ` of mean `1` and finite variance `σ² > 0`. The Łukasiewicz path of a word of `n` independent
letters of law `ν`, divided by `σ √n` and interpolated on `[0, 1]` at speed `n`, converges in
distribution to Brownian motion in `C(I, ℝ)`. A variance `Var[·; ν]` that is infinite is `0` by
convention, so `hvar` contains the finiteness. -/
theorem tendstoInDistribution_interpolate_lukasiewiczPath (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℕ) ↦ interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ)))
      atTop B (fun n ↦ Measure.pi fun _ : Fin n ↦ ν) P := by
  refine (tendstoInDistribution_interpolate_forestWalk hmean hvar hB).congr_map
    (fun n ↦ .of_discrete) hB.aemeasurable (.of_forall fun n ↦ ?_) rfl
  -- The first `n` offspring numbers have the law of the word.
  have hfst : MeasurePreserving (fun (x : ℕ → ℕ) (i : Fin n) ↦ x i) (infinitePi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν) :=
    measurePreserving_infinitePi_pi_comp_of_injective (fun _ ↦ ν) Fin.val_injective
  rw [← hfst.map_eq, Measure.map_map .of_discrete hfst.measurable]
  congr 1
  ext1 x
  refine interpolate_congr fun j hj ↦ ?_
  rw [lukasiewiczPath_eq_forestWalk (PiNat.mem_wordCylinder_ofFn_iff.2 rfl)
    (by simpa using hj)]

/-- **The weighted free path converges to the bridge before time `a < 1`.** Let `ν` be a probability
measure on `ℕ` of mean `1` and finite variance `σ² > 0`, let `X x` be the Łukasiewicz path of the
word `x` of length `n`, divided by `σ √n` and interpolated at speed `n`, and let `b` be a Brownian
bridge. For every bounded continuous `F`, the mean of `F (stopAt a (X x))` for independent letters
`x` of law `ν`, weighted by `p_{1-a}(X x a, 0) / p_1(0, 0)`, converges to the mean of
`F (stopAt a b)`, where `p_t(x, y)` is `gaussianPDFReal x t y`. A variance `Var[·; ν]` that is
infinite is `0` by convention, so `hvar` contains the finiteness. -/
theorem tendsto_integral_stopAt_interpolate_lukasiewiczPath_mul (hmean : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {b : Ω' → C(I, ℝ)} (hb : IsBrownianBridge b P') {a : I} (ha : (a : ℝ) < 1)
    (F : C(I, ℝ) →ᵇ ℝ) :
    let X (n : ℕ) (x : Fin n → ℕ) : C(I, ℝ) := interpolate n fun j ↦
      ((List.ofFn x).lukasiewiczPath j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))
    Tendsto (fun n : ℕ ↦ ∫ x, F (stopAt a (X n x)) *
        (gaussianPDFReal (X n x a) (1 - (a : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0)
        ∂Measure.pi fun _ : Fin n ↦ ν) atTop (𝓝 (∫ ω, F (stopAt a (b ω)) ∂P')) := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianOnUnit
  have := hQ.isProbabilityMeasure
  exact (tendstoInDistribution_interpolate_lukasiewiczPath hmean hvar
    hQ).tendsto_integral_stopAt_mul_gaussianPDFReal hQ hb ha F

end MeasureTheory.Measure
