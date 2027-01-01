/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# The product rule for an Itô integral and a process with absolutely continuous paths

Let `W` be a pre-Brownian motion relative to the filtration, and let `I` be an Itô integral of `H`
against `W`. If `a` is predictable and almost surely `a t = a 0 + ∫₀ᵗ a' s ds` for all `t`, with
`a'` integrable on finite horizons, then `a t I t - ∫₀ᵗ a' s I s ds` is an Itô integral of `a H`
(`TauCeti.Probability.IsItoIntegral.mul_sub_integral`). In differential form,
`d(a I) = a dI + I da`, without a covariation term. For `a s = t - s` this exchanges an integral in
time and an Itô integral: `∫₀ᵗ I s ds = ∫₀ᵗ (t - s) H s dW s` almost surely
(`TauCeti.Probability.IsItoIntegral.integral_timeMeasure_ae_eq`).

The Itô integral of `a H` at time `t` is the limit in probability of the left-point sums
`∑ⱼ a(tⱼ) (I(tⱼ₊₁) - I(tⱼ))`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub_of_mul`). Summation by parts
identifies this limit path by path
(`ContinuousOn.tendsto_sum_left_smul_sub_of_eq_add_integral`).

For a process `X t = X 0 + ∫₀ᵗ β s ds + I t` with a drift, the usual product rule gives
`d(a X) = (a' X + a β) dt + a dI`
(`TauCeti.Probability.IsItoIntegral.ae_mul_eq_add_integral_add`). This is how a process is
multiplied with an exponential weight `a t = exp (∫₀ᵗ c s ds)`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2 and §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I J a a' : ℝ≥0 → Ω → ℝ}

/-- The product rule at a fixed time. -/
private theorem ae_eq_mul_sub_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (ha : IsStronglyPredictable ℱ a)
    (hac : ∀ᵐ ω ∂P, Continuous (a · ω))
    (hint : ∀ᵐ ω ∂P, ∀ T, Integrable (a' · ω) (timeMeasure T))
    (heq : ∀ᵐ ω ∂P, ∀ t, a t ω = a 0 ω + ∫ s, a' s ω ∂timeMeasure t)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ a t ω * H t ω) J) (t : ℝ≥0) :
    J t =ᵐ[P] fun ω ↦ a t ω * I t ω - ∫ s, a' s ω * I s ω ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  choose grid hgrid hzero hlast hmesh using fun k : ℕ ↦
    NNReal.exists_monotone_grid 0 t zero_le (k + 1) k.succ_pos
  have hmesh' (k j : ℕ) (_ : j < k + 1) :
      (grid k (j + 1) : ℝ) - grid k j ≤ t * (1 / ((k : ℝ) + 1)) := by
    refine (le_abs_self _).trans ((NNReal.dist_eq _ _).symm.trans_le ((hmesh k j).trans_eq ?_))
    simp [div_eq_mul_inv]
  have hδ : Tendsto (fun k : ℕ ↦ (t : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  refine tendstoInMeasure_ae_unique (hI.tendstoInMeasure_sum_mul_sub_of_mul hW ha hJ
    (N := fun k ↦ k + 1) (fun k ↦ (hgrid k).monotoneOn _) hzero hlast hmesh' hδ
    (hac.mono fun _ h _ _ ↦ h.continuousWithinAt)
    (hac.mono fun _ h ↦ isCompact_Icc.bddAbove_image h.norm.continuousOn))
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((ha.stronglyAdapted _).mono (ℱ.le _)).aestronglyMeasurable.mul
        ((hI.aestronglyMeasurable hW.adapted _).sub (hI.aestronglyMeasurable hW.adapted _))
  · filter_upwards [hI.ae_continuous, hI.eval_zero_ae_eq_zero, hint, heq] with ω hω h0 hi he
    have h := ContinuousOn.tendsto_sum_left_smul_sub_of_eq_add_integral
      (f := fun u ↦ I u.toNNReal ω) (g := fun u ↦ a u.toNNReal ω) (g' := fun u ↦ a' u.toNNReal ω)
      (a := 0) (b := t) (τ := fun k j ↦ (grid k j : ℝ)) (n := fun k ↦ k + 1)
      (hω.comp continuous_real_toNNReal).continuousOn (integrable_timeMeasure_iff.1 (hi t))
      (fun x hx ↦ by simpa [integral_timeMeasure, hx.1] using he x.toNNReal)
      (fun k ↦ (NNReal.coe_mono.comp (hgrid k)).monotoneOn _) (by simpa using hzero)
      (by simpa using hlast) hmesh' hδ
    simpa [h0, integral_timeMeasure] using h

/-- **Product rule for an Itô integral and a process with absolutely continuous paths.** Let `I` be
an Itô integral of `H` against a pre-Brownian motion relative to the filtration. Let `a` be
predictable and almost surely `a t = a 0 + ∫₀ᵗ a' s ds` for all `t`, where almost every path of `a'`
is integrable on every finite horizon. Then `a t I t - ∫₀ᵗ a' s I s ds` is an Itô integral of
`a H`. -/
theorem mul_sub_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (ha : IsStronglyPredictable ℱ a)
    (hint : ∀ᵐ ω ∂P, ∀ T, Integrable (a' · ω) (timeMeasure T))
    (heq : ∀ᵐ ω ∂P, ∀ t, a t ω = a 0 ω + ∫ s, a' s ω ∂timeMeasure t) :
    IsItoIntegral ℱ P W (fun t ω ↦ a t ω * H t ω) fun t ω ↦
      a t ω * I t ω - ∫ s, a' s ω * I s ω ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hac : ∀ᵐ ω ∂P, Continuous (a · ω) := by
    filter_upwards [hint, heq] with ω hi he
    simpa only [← he] using (continuous_integral_timeMeasure hi).const_add (a 0 ω)
  have hloc : LocallyBrownianIntegrable ℱ P fun (t : ℝ≥0) ω ↦ a t ω * H t ω := by
    simpa only [mul_comm] using hI.locallyBrownianIntegrable.mul_of_ae_continuous ha hac
  obtain ⟨J, hJ, -, -⟩ := hloc.exists_isItoIntegral hW
  refine hJ.congr (indist_of_forall_ae_eq hJ.ae_continuous ?_ fun t ↦
    ae_eq_mul_sub_integral hW hI ha hac hint heq hJ t)
  filter_upwards [hI.ae_continuous, hac, hint] with ω hω hacω hi
  refine (hacω.mul hω).sub (continuous_integral_timeMeasure fun T ↦ ?_)
  rw [integrable_timeMeasure_iff]
  exact (integrable_timeMeasure_iff.1 (hi T)).mul_continuousOn
    (hω.comp continuous_real_toNNReal).continuousOn

/-- The product of two primitives, for time integrals. -/
private theorem mul_eq_add_integral_timeMeasure {a a' d d' : ℝ≥0 → ℝ}
    (ha' : ∀ T, Integrable a' (timeMeasure T)) (hd' : ∀ T, Integrable d' (timeMeasure T))
    (ha : ∀ t, a t = a 0 + ∫ s, a' s ∂timeMeasure t)
    (hd : ∀ t, d t = d 0 + ∫ s, d' s ∂timeMeasure t) (t : ℝ≥0) :
    a t * d t = a 0 * d 0 + ∫ s, (a' s * d s + a s * d' s) ∂timeMeasure t := by
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) t := left_mem_uIcc
  -- On `[0, t]` each of the two functions is a constant plus an interval integral.
  have heq {f f' : ℝ≥0 → ℝ} (hf : ∀ t, f t = f 0 + ∫ s, f' s ∂timeMeasure t) {x : ℝ}
      (hx : x ∈ uIcc (0 : ℝ) t) : f 0 + ∫ r in (0 : ℝ)..x, f' r.toNNReal = f x.toNNReal := by
    rw [uIcc_of_le t.coe_nonneg] at hx
    rw [hf x.toNNReal, integral_timeMeasure, Real.coe_toNNReal x hx.1]
  have hac {f' : ℝ≥0 → ℝ} (hi : ∀ T, Integrable f' (timeMeasure T)) (c : ℝ) :
      AbsolutelyContinuousOnInterval (fun x ↦ c + ∫ r in (0 : ℝ)..x, f' r.toNNReal) 0 t :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      ((integrable_timeMeasure_iff.1 (hi t)).absolutelyContinuousOnInterval_intervalIntegral' h0)
  have hder {f' : ℝ≥0 → ℝ} (hi : ∀ T, Integrable f' (timeMeasure T)) (c : ℝ) :
      ∀ᵐ x, x ∈ uIoc (0 : ℝ) t →
        HasDerivAt (fun x ↦ c + ∫ r in (0 : ℝ)..x, f' r.toNNReal) (f' x.toNNReal) x := by
    filter_upwards [(integrable_timeMeasure_iff.1 (hi t)).ae_hasDerivAt_integral] with x hx hmem
    exact (hx (uIoc_subset_uIcc hmem) 0 h0).const_add c
  have h := ((hac ha' (a 0)).fun_mul (hac hd' (d 0))).integral_eq_sub_of_ae_hasDerivAt (by
    filter_upwards [hder ha' (a 0), hder hd' (d 0)] with x h1 h2 hmem
    exact (h1 hmem).fun_mul (h2 hmem))
  simp only [heq ha right_mem_uIcc, heq hd right_mem_uIcc, intervalIntegral.integral_same,
    add_zero, Real.toNNReal_coe] at h
  rw [integral_timeMeasure, ← sub_eq_iff_eq_add', ← h]
  exact intervalIntegral.integral_congr fun x hx ↦ by simp only [heq ha hx, heq hd hx]

/-- **Product rule for an Itô process and a process with absolutely continuous paths.** Let almost
surely `X t = X 0 + ∫₀ᵗ β s ds + I t` for all `t`, with an Itô integral `I` of `H`, and let `a` be
predictable with almost surely `a t = a 0 + ∫₀ᵗ a' s ds` for all `t`. For every Itô integral `L` of
`a H`, almost surely `a t X t = a 0 X 0 + ∫₀ᵗ (a' s X s + a s β s) ds + L t` for all `t`. -/
theorem ae_mul_eq_add_integral_add {X β L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hβ : ∀ᵐ ω ∂P, ∀ T, Integrable (β · ω) (timeMeasure T))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s, β s ω ∂timeMeasure t + I t ω)
    (ha : IsStronglyPredictable ℱ a) (hint : ∀ᵐ ω ∂P, ∀ T, Integrable (a' · ω) (timeMeasure T))
    (heq : ∀ᵐ ω ∂P, ∀ t, a t ω = a 0 ω + ∫ s, a' s ω ∂timeMeasure t)
    (hL : IsItoIntegral ℱ P W (fun t ω ↦ a t ω * H t ω) L) :
    ∀ᵐ ω ∂P, ∀ t, a t ω * X t ω =
      a 0 ω * X 0 ω + ∫ s, (a' s ω * X s ω + a s ω * β s ω) ∂timeMeasure t + L t ω := by
  filter_upwards [isItoIntegral_unique hW hL (hI.mul_sub_integral hW ha hint heq), hβ, hX, hint,
    heq, hI.ae_continuous] with ω hLω hβω hXω hi hω hc t
  have hac : Continuous (a · ω) := by
    simpa only [← hω] using (continuous_integral_timeMeasure hi).const_add (a 0 ω)
  have hdc : Continuous fun t ↦ X 0 ω + ∫ s, β s ω ∂timeMeasure t :=
    (continuous_integral_timeMeasure hβω).const_add _
  have hmul {f g : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure t)) (hg : Continuous g) :
      Integrable (fun s ↦ f s * g s) (timeMeasure t) := by
    rw [integrable_timeMeasure_iff] at hf ⊢
    exact hf.mul_continuousOn (hg.comp continuous_real_toNNReal).continuousOn
  have h := mul_eq_add_integral_timeMeasure (d := fun t ↦ X 0 ω + ∫ s, β s ω ∂timeMeasure t) hi hβω
    hω (fun t ↦ by simp) t
  have hsplit : ∫ s, (a' s ω * X s ω + a s ω * β s ω) ∂timeMeasure t =
      (∫ s, (a' s ω * (X 0 ω + ∫ r, β r ω ∂timeMeasure s) + a s ω * β s ω) ∂timeMeasure t) +
        ∫ s, a' s ω * I s ω ∂timeMeasure t := by
    have h1 := (hmul (hi t) hdc).add ((hmul (hβω t) hac).congr (.of_forall fun _ ↦ mul_comm _ _))
    refine Eq.trans (integral_congr_ae (.of_forall fun s ↦ ?_)) (integral_add h1 (hmul (hi t) hc))
    simp only [hXω s]
    ring
  rw [hsplit, hLω t, hXω t]
  simp only [timeMeasure_zero, integral_zero_measure, add_zero] at h
  linear_combination h

/-- **The time integral of an Itô integral.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration, and `J` an Itô integral of `s ↦ (t - s) H s`, for
a fixed time `t`. Then `∫₀ᵗ I s ds = J t` almost surely. This is the stochastic Fubini theorem for
the kernel that is `H s` for `s ≤ u ≤ t` and `0` otherwise. -/
theorem integral_timeMeasure_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0}
    (hJ : IsItoIntegral ℱ P W (fun s ω ↦ (t - s) * H s ω) J) :
    (fun ω ↦ ∫ s, I s ω ∂timeMeasure t) =ᵐ[P] J t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h := hI.mul_sub_integral hW
    (a := fun s _ ↦ (t : ℝ) - s) (a' := fun _ _ ↦ -1)
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ by fun_prop) (.of_forall fun _ _ ↦ integrable_const _)
    (.of_forall fun _ s ↦ by simp [Measure.real, sub_eq_add_neg])
  filter_upwards [isItoIntegral_unique hW hJ h] with ω hω
  simp [hω t, integral_neg]

end TauCeti.Probability.IsItoIntegral
