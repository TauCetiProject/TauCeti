/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.StochasticOrder.Map
public import TauCeti.Probability.StochasticOrder.UpperSets
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Algebra.Order.Rearrangement
import TauCeti.Analysis.Convolution.Density
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio

/-!
# Convolution and the usual stochastic, likelihood ratio and hazard rate orders

Convolution preserves the usual stochastic order in both arguments
(`TauCeti.StochasticLE.conv`).

If `μ ≤lr ν` and `ρ` has a log-concave Lebesgue density `k`, then `μ ∗ ρ ≤lr ν ∗ ρ`
(`TauCeti.LikelihoodRatioLE.conv_withDensity`). The laws `μ` and `ν` need not have densities.

The convolution `μ ∗ ρ` has the Lebesgue density `p_μ(x) = ∫⁻ y, k (x - y) ∂μ`
(`MeasureTheory.conv_withDensity_eq_withDensity_lintegral`), so it suffices that
`p_μ(x') p_ν(x) ≤ p_μ(x) p_ν(x')` for `x ≤ x'`. Log-concavity of `k` makes the kernel
`(x, y) ↦ k (x - y)` totally positive of order two (`TauCeti.LogConcave.mul_le_mul_add_sub`), and
the basic composition formula for such kernels against a pair of laws in the likelihood ratio
order is `TauCeti.LikelihoodRatioLE.lintegral_mul_lintegral_le`: for functions `K, L ≥ 0` with
`K y₁ L y₂ ≤ L y₁ K y₂` whenever `y₁ ≤ y₂`,
`(∫⁻ K dμ) (∫⁻ L dν) ≤ (∫⁻ L dμ) (∫⁻ K dν)`. It is proved by writing `μ` and `ν` with densities
`f, g` with respect to `μ + ν`, for which the order says `f y₂ g y₁ ≤ f y₁ g y₂` almost
everywhere on `y₁ ≤ y₂`, and symmetrising the double integral under the swap of coordinates:
pointwise, this is the rearrangement inequality.

Convolution with a law of increasing failure rate (IFR), meaning that its survival function is
log-concave, preserves the hazard rate order. The summands may have atoms. The survival function
of `μ ∗ ρ` is `x ↦ ∫⁻ y, ρ (Ioi (x - y)) ∂μ`, so the corresponding composition inequality
applies to two translates of the survival function of `ρ`.

## Main results

* `TauCeti.StochasticLE.conv`, `TauCeti.StochasticLE.convolutionPower`: convolutions and
  convolution powers of stochastically ordered measures are stochastically ordered.
* `TauCeti.LikelihoodRatioLE.lintegral_mul_lintegral_le`: the composition inequality above.
* `TauCeti.LikelihoodRatioLE.conv_withDensity`: convolution with a log-concave density preserves
  the likelihood ratio order.
* `TauCeti.HazardRateLE.stochasticLE_withDensity` compares two laws after weighting both by
  the same increasing function and cross-multiplying by their new masses.
* `TauCeti.HazardRateLE.lintegral_mul_lintegral_le` compares integrals of a pair of functions
  with increasing ratio when the denominator is increasing.
* `TauCeti.HazardRateLE.conv` applies this to two translates of the survival function.
  Log-concavity gives the ratio comparison by `TauCeti.LogConcave.mul_le_mul_add_sub`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  Lemma 1.B.3 and Theorem 1.B.4, pp. 18–19, and Theorem 1.C.9, p. 46.
* S. Karlin, *Total Positivity*, Vol. I, Stanford University Press, 1968, Chapter 3, Lemma 3.1.1
  (the basic composition formula).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### The usual stochastic order -/

section StochasticLE

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α] [Preorder α]
  [AddLeftMono α] [AddRightMono α] {μ ν : Measure α}

/-- Convolution preserves the usual stochastic order in both arguments. -/
theorem StochasticLE.conv {μ₂ ν₂ : Measure α} [SFinite ν₂] (h : StochasticLE μ ν)
    (h₂ : StochasticLE μ₂ ν₂) : StochasticLE (μ ∗ μ₂) (ν ∗ ν₂) :=
  (h.prod h₂).map measurable_add fun _ _ hxy ↦ add_le_add hxy.1 hxy.2

/-- Convolution powers preserve the usual stochastic order. -/
theorem StochasticLE.convolutionPower [SFinite ν] (h : StochasticLE μ ν) (n : ℕ) :
    StochasticLE (μ.convolutionPower n) (ν.convolutionPower n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa using ih.conv h

end StochasticLE

variable {μ ν : Measure ℝ}

/-! ### The likelihood ratio order -/

/-- **Composition with a totally positive pair.** If `μ ≤lr ν` for finite measures, and
`K, L : ℝ → ℝ≥0∞` satisfy `K y₁ L y₂ ≤ L y₁ K y₂` whenever `y₁ ≤ y₂`, then
`(∫⁻ K dμ) (∫⁻ L dν) ≤ (∫⁻ L dμ) (∫⁻ K dν)`. -/
theorem LikelihoodRatioLE.lintegral_mul_lintegral_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LikelihoodRatioLE μ ν) {K L : ℝ → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L)
    (hKL : ∀ ⦃y₁ y₂⦄, y₁ ≤ y₂ → K y₁ * L y₂ ≤ L y₁ * K y₂) :
    (∫⁻ y, K y ∂μ) * (∫⁻ y, L y ∂ν) ≤ (∫⁻ y, L y ∂μ) * (∫⁻ y, K y ∂ν) := by
  -- Densities `f, g` of `μ, ν` with respect to `π = μ + ν`.
  set π := μ + ν
  set f := μ.rnDeriv π
  set g := ν.rnDeriv π
  have hf : Measurable f := Measure.measurable_rnDeriv μ π
  have hg : Measurable g := Measure.measurable_rnDeriv ν π
  have hμ : μ = π.withDensity f :=
    (Measure.withDensity_rnDeriv_eq μ π (Measure.AbsolutelyContinuous.rfl.add_right ν)).symm
  have hν : ν = π.withDensity g :=
    (Measure.withDensity_rnDeriv_eq ν π (Measure.AbsolutelyContinuous.rfl.add_right' μ)).symm
  have hfg := (likelihoodRatioLE_withDensity_iff hf.aemeasurable hg.aemeasurable hμ hν).1 h
  have hfg' : ∀ᵐ z ∂(π.prod π), z.2 ≤ z.1 → f z.1 * g z.2 ≤ f z.2 * g z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  -- Both products are integrals over `π ⊗ π`.
  have hprod (P Q : ℝ → ℝ≥0∞) (hP : Measurable P) (hQ : Measurable Q) :
      (∫⁻ y, P y ∂μ) * (∫⁻ y, Q y ∂ν) = ∫⁻ z, P z.1 * f z.1 * (Q z.2 * g z.2) ∂(π.prod π) := by
    rw [hμ, hν, lintegral_withDensity_eq_lintegral_mul _ hf hP,
      lintegral_withDensity_eq_lintegral_mul _ hg hQ,
      ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    simp only [Pi.mul_apply, mul_comm (f _), mul_comm (g _)]
  rw [hprod K L hK hL, hprod L K hL hK]
  set A : ℝ × ℝ → ℝ≥0∞ := fun z ↦ K z.1 * f z.1 * (L z.2 * g z.2)
  set B : ℝ × ℝ → ℝ≥0∞ := fun z ↦ L z.1 * f z.1 * (K z.2 * g z.2)
  have hA : Measurable A := by fun_prop
  have hB : Measurable B := by fun_prop
  -- Symmetrising under the swap reduces the claim to the rearrangement inequality.
  have hle : ∫⁻ z, A z + A z.swap ∂(π.prod π) ≤ ∫⁻ z, B z + B z.swap ∂(π.prod π) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hfg, hfg'] with z h₁ h₂
    simp only [A, B, Prod.fst_swap, Prod.snd_swap]
    rcases le_total z.1 z.2 with hz | hz
    · calc _ = K z.1 * L z.2 * (f z.1 * g z.2) + L z.1 * K z.2 * (f z.2 * g z.1) := by ring
        _ ≤ K z.1 * L z.2 * (f z.2 * g z.1) + L z.1 * K z.2 * (f z.1 * g z.2) :=
          mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (hKL hz) (h₁ hz)
        _ = _ := by ring
    · calc _ = L z.1 * K z.2 * (f z.2 * g z.1) + K z.1 * L z.2 * (f z.1 * g z.2) := by ring
        _ ≤ L z.1 * K z.2 * (f z.1 * g z.2) + K z.1 * L z.2 * (f z.2 * g z.1) :=
          mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd
            ((mul_comm _ _).trans_le ((hKL hz).trans_eq (mul_comm _ _))) (h₂ hz)
        _ = _ := by ring
  have htwo (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ z, F z + F z.swap ∂(π.prod π) = 2 * ∫⁻ z, F z ∂(π.prod π) := by
    rw [lintegral_add_left hF, lintegral_prod_swap F, two_mul]
  rw [htwo A hA, htwo B hB] at hle
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hle

/-- **Log-concave convolution.** If `μ ≤lr ν` for finite measures and the finite measure `ρ` has
a log-concave Lebesgue density `k`, then `μ ∗ ρ ≤lr ν ∗ ρ`. -/
theorem LikelihoodRatioLE.conv_withDensity [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LikelihoodRatioLE μ ν) {ρ : Measure ℝ} [IsFiniteMeasure ρ] {k : ℝ → ℝ≥0∞}
    (hlc : LogConcave k) (hρ : ρ = volume.withDensity k) :
    LikelihoodRatioLE (μ ∗ ρ) (ν ∗ ρ) := by
  have hk := hlc.measurable
  have hμρ := conv_withDensity_eq_withDensity_lintegral (μ := volume) μ hk.aemeasurable
  have hνρ := conv_withDensity_eq_withDensity_lintegral (μ := volume) ν hk.aemeasurable
  subst hρ
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ∫⁻ y, k (x - y) ∂μ) := hμρ ▸ inferInstance
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ∫⁻ y, k (x - y) ∂ν) := hνρ ▸ inferInstance
  rw [hμρ, hνρ]
  refine likelihoodRatioLE_withDensity_of_forall
    (hk.lintegral_sub_left (ν := μ)).aemeasurable
    (hk.lintegral_sub_left (ν := ν)).aemeasurable rfl rfl fun x x' hxx' ↦
    h.lintegral_mul_lintegral_le (by fun_prop) (by fun_prop) fun y₁ y₂ hy ↦ ?_
  -- Total positivity of `(x, y) ↦ k (x - y)`, with `x - y₂ ≤ x - y₁ ≤ x' - y₁`.
  have := hlc.mul_le_mul_add_sub (s := x - y₂) (u := x - y₁) (t := x' - y₁) (by linarith)
    (by linarith)
  rw [show x - y₂ + (x' - y₁) - (x - y₁) = x' - y₂ by ring, mul_comm] at this
  exact this

/-! ### The hazard rate order -/

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Across a cut at an upper set `U`, rescaling by the opposite tail mass orders the
restrictions above the cut and gives the reverse comparison below the cut. -/
private theorem HazardRateLE.stochasticLE_restrict_and_compl (h : HazardRateLE μ ν)
    {U : Set ℝ} (hU : IsUpperSet U) :
    StochasticLE (ν U • μ.restrict U) (μ U • ν.restrict U) ∧
      StochasticLE (μ U • ν.restrict Uᶜ) (ν U • μ.restrict Uᶜ) := by
  have tail {A B : Set ℝ} (hA : IsUpperSet A) (hB : IsUpperSet B) (hBA : B ⊆ A) :
      ν A * μ B ≤ μ A * ν B := by
    rw [mul_comm (ν A), ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    exact h.measureReal_mul_le_of_isUpperSet hA hB hBA
  constructor
  · refine (stochasticLE_def _ _).mpr fun V hVm hV ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hVm]
    exact tail hU (hV.inter hU) inter_subset_right
  · refine (stochasticLE_def _ _).mpr fun V hVm hV ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hVm, ← Set.sdiff_eq]
    rcases hV.total hU with hVU | hUV
    · simp [sdiff_eq_empty.mpr hVU]
    -- Subtract the common contribution of U from the comparison for V ⊇ U.
    have hm := hU.ordConnected.measurableSet
    rw [measure_sdiff hUV hm.nullMeasurableSet (measure_ne_top ν U),
      measure_sdiff hUV hm.nullMeasurableSet (measure_ne_top μ U),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top μ U),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top ν U)]
    exact tsub_le_tsub (by simpa only [mul_comm] using tail hV hU hUV) (mul_comm _ _).le

/-- Weighting two finite measures in hazard rate order by a common nondecreasing function
gives stochastic order after cross-multiplication by the weighted masses. This formulation
also covers zero and infinite weighted masses. -/
theorem HazardRateLE.stochasticLE_withDensity (h : HazardRateLE μ ν) {f : ℝ → ℝ≥0∞}
    (hf : Monotone f) :
    StochasticLE ((∫⁻ x, f x ∂ν) • μ.withDensity f) ((∫⁻ x, f x ∂μ) • ν.withDensity f) := by
  refine (stochasticLE_def _ _).mpr fun U hm hU ↦ ?_
  simp only [smul_apply, smul_eq_mul, withDensity_apply f hm]
  by_cases hzero : μ U = 0
  · simp [Measure.restrict_eq_zero.mpr hzero]
  obtain ⟨ha, hb⟩ := h.stochasticLE_restrict_and_compl hU
  have h₁ := ha.lintegral_le hf.measurable hf
  have h₂ := hb.lintegral_le hf.measurable hf
  simp only [lintegral_smul_measure, smul_eq_mul] at h₁ h₂
  -- The products of the two upper tails agree. Compare the remaining cross terms
  -- by multiplying through by the positive, finite mass μ U.
  rw [← lintegral_add_compl f hm (μ := ν), ← lintegral_add_compl f hm (μ := μ),
    add_mul, add_mul, mul_comm (∫⁻ x in U, f x ∂ν)]
  refine add_le_add le_rfl ((ENNReal.mul_le_mul_iff_right hzero (measure_ne_top μ U)).mp ?_)
  calc
    _ = (μ U * ∫⁻ x in Uᶜ, f x ∂ν) * ∫⁻ x in U, f x ∂μ := by rw [mul_assoc]
    _ ≤ (ν U * ∫⁻ x in Uᶜ, f x ∂μ) * ∫⁻ x in U, f x ∂μ := by gcongr
    _ = (∫⁻ x in Uᶜ, f x ∂μ) * (ν U * ∫⁻ x in U, f x ∂μ) := by ac_rfl
    _ ≤ (∫⁻ x in Uᶜ, f x ∂μ) * (μ U * ∫⁻ x in U, f x ∂ν) := by gcongr
    _ = _ := by ac_rfl

/-- For finite measures in hazard rate order, a nondecreasing finite-valued weight `L`
and a nondecreasing ratio `K / L` give an ordered ratio of integrals. Both ratio comparisons
are cross-multiplied, so no positivity or integrability assumptions are needed. -/
theorem HazardRateLE.lintegral_mul_lintegral_le (h : HazardRateLE μ ν) {K L : ℝ → ℝ≥0∞}
    (hL : Monotone L) (hfin : ∀ x, L x ≠ ∞)
    (hKL : ∀ ⦃a b⦄, a ≤ b → K a * L b ≤ L a * K b) :
    (∫⁻ x, K x ∂μ) * (∫⁻ x, L x ∂ν) ≤ (∫⁻ x, L x ∂μ) * (∫⁻ x, K x ∂ν) := by
  by_cases hzero : ∀ x, L x = 0
  · simp [hzero]
  obtain ⟨b, hb⟩ := not_forall.mp hzero
  -- A zero of L is also a zero of K, by comparison with any point where L is positive.
  have hz (x : ℝ) (hx : L x = 0) : K x = 0 := by
    have hxb : x ≤ b := le_of_not_ge fun hbx ↦ hb (nonpos_iff_eq_zero.mp (hx ▸ hL hbx))
    have hle := hKL hxb
    rw [hx, zero_mul, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_right hb
  have hr : Monotone fun x ↦ K x / L x := by
    intro x y hxy
    by_cases hx : L x = 0
    · simp [hz x hx]
    have hy := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hx) (hL hxy))
    exact (ENNReal.div_le_div_iff hx (hfin x) hy (hfin y)).mpr
      ((hKL hxy).trans_eq (mul_comm _ _))
  have heq (x : ℝ) : L x * (K x / L x) = K x :=
    ENNReal.mul_div_cancel' (hz x) fun ht ↦ (hfin x ht).elim
  have hle := (h.stochasticLE_withDensity hL).lintegral_le hr.measurable hr
  rw [mul_comm]
  simpa only [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hL.measurable hr.measurable, Pi.mul_apply, heq]
    using hle

/-- **IFR convolution.** Convolution with a finite measure whose survival function is
log-concave preserves the hazard rate order. -/
theorem HazardRateLE.conv (h : HazardRateLE μ ν) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hlc : LogConcave fun x : ℝ ↦ ρ (Ioi x)) : HazardRateLE (μ ∗ ρ) (ν ∗ ρ) := by
  have htail (σ : Measure ℝ) (t : ℝ) : (σ ∗ ρ) (Ioi t) = ∫⁻ a, ρ (Ioi (t - a)) ∂σ := by
    rw [Measure.conv_apply_eq_lintegral_left measurableSet_Ioi]
    simp only [Ioi, mem_ofPred_eq, sub_lt_iff_lt_add']
  refine hazardRateLE_def.mpr fun x y hxy ↦ ?_
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  simp only [htail]
  refine h.lintegral_mul_lintegral_le (fun a b hab ↦
    measure_mono (Ioi_subset_Ioi (sub_le_sub_left hab x))) (fun _ ↦ measure_ne_top _ _) ?_
  intro a b hab
  have htp := hlc.mul_le_mul_add_sub (s := x - b) (u := x - a) (t := y - a)
    (sub_le_sub_left hab x) (sub_le_sub_right hxy a)
  rw [show x - b + (y - a) - (x - a) = y - b by ring, mul_comm] at htp
  exact htp

end TauCeti
