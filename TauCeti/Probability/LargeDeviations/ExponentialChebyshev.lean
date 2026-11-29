/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.Filter.ENNReal
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm

/-!
# The exponential Chebyshev upper bound

Let `μ i` be measures on a topological space `X`, indexed along a filter `l`, with an inverse
speed `ε i > 0` tending to `0`. For a measurable `f : X → ℝ` and a real `a`, Markov's inequality
for `exp (f / ε)` gives `μ {a ≤ f} ≤ exp (-a / ε) ∫⁻ exp (f / ε) dμ`, hence

`limsup ε log μ {a ≤ f} ≤ -a + limsup ε log ∫⁻ exp (f / ε) dμ`.

Applied to a family of continuous functions `F j` with exponential-moment bounds
`limsup ε log ∫⁻ exp (F j / ε) dμ ≤ Λ j`, and combined with a finite cover and the principle of
the largest term, this gives the upper bound of a large deviation principle on compact sets:

`limsup ε log μ(K) ≤ -inf_{x ∈ K} sup_j (F j x - Λ j)`.

This is the abstract form of the upper bound in Cramér's theorem in `ℝᵈ`, the Gärtner–Ellis
theorem and Sanov's theorem, where `F j` runs over the continuous linear functionals.

## Main results

* `TauCeti.Probability.limsup_coe_mul_log_measure_le_of_lintegral_exp`: the one-set bound.
* `TauCeti.Probability.exists_isOpen_limsup_coe_mul_log_measure_le`: the local bound on an open
  neighbourhood of a point.
* `TauCeti.Probability.limsup_coe_mul_log_measure_le_of_isCompact`: the bound on compact sets at
  an inverse speed `ε` along `l`.
* `TauCeti.Probability.limsup_log_measure_le_of_lintegral_exp`: the same at a speed `a n → ∞`.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 4.5.3 (b).
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}

/-- **The exponential Chebyshev bound** for one set: at an eventually positive inverse speed `ε`,
`limsup ε log μ {a ≤ f} ≤ -a + limsup ε log ∫⁻ exp (f / ε) dμ` for a measurable `f`. -/
theorem limsup_coe_mul_log_measure_le_of_lintegral_exp (hpos : ∀ᶠ i in l, 0 < ε i)
    {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | a ≤ f x})) l ≤
      ((-a : ℝ) : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l := by
  rw [ENNReal.limsup_coe_mul_log, ENNReal.limsup_coe_mul_log, ← EReal.log_exp ((-a : ℝ) : EReal),
    EReal.exp_coe, ← ENNReal.log_mul_add,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine ENNReal.log_monotone (limsup_le_limsup ?_)
  filter_upwards [hpos] with i hi
  have hε : (0 : ℝ) < ε i := hi
  set I := ∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i
  -- Markov's inequality for `exp (f / ε)` at the level `exp (a / ε)`.
  have hmarkov : ENNReal.ofReal (Real.exp (a / ε i)) * μ i {x | a ≤ f x} ≤ I := by
    refine le_trans ?_
      (mul_meas_ge_le_lintegral₀ (by fun_prop) (ENNReal.ofReal (Real.exp (a / ε i))))
    refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hx hε.le))
  have hμ : μ i {x | a ≤ f x} ≤ ENNReal.ofReal (Real.exp (-a / ε i)) * I := by
    calc μ i {x | a ≤ f x}
        = ENNReal.ofReal (Real.exp (-a / ε i)) *
            (ENNReal.ofReal (Real.exp (a / ε i)) * μ i {x | a ≤ f x}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_div,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  calc μ i {x | a ≤ f x} ^ (ε i : ℝ)
      ≤ (ENNReal.ofReal (Real.exp (-a / ε i)) * I) ^ (ε i : ℝ) :=
        ENNReal.rpow_le_rpow hμ hε.le
    _ = ENNReal.ofReal (Real.exp (-a)) * I ^ (ε i : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hε.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hε.le, ← Real.exp_mul,
          div_mul_cancel₀ _ hε.ne']

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The local step of the exponential Chebyshev bound: if `c < F j x - Λ j` for a continuous
`F j` whose exponential moments have rate at most `Λ j`, then some open neighbourhood `U` of `x`
has `limsup ε log μ(U) ≤ -c`. -/
theorem exists_isOpen_limsup_coe_mul_log_measure_le (hpos : ∀ᶠ i in l, 0 < ε i) {F : X → ℝ}
    (hF : Continuous F) {Λ : EReal}
    (hΛ : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i)) l ≤ Λ)
    {x : X} {c : ℝ} (hc : (c : EReal) < F x - Λ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l ≤ ((-c : ℝ) : EReal) := by
  -- `Λ < F x - c`, so some real `b` lies between them; take `U = {b + c < F}`.
  have hΛc : Λ < ((F x - c : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), add_comm]
    exact (EReal.lt_sub_iff_add_lt (.inr (EReal.coe_ne_top c)) (.inr (EReal.coe_ne_bot c))).1 hc
  obtain ⟨b, hΛb, hb⟩ := EReal.exists_between_coe_real hΛc
  rw [EReal.coe_lt_coe_iff] at hb
  refine ⟨{y | b + c < F y}, isOpen_lt continuous_const hF, by simp only [mem_ofPred_eq]; linarith,
    ?_⟩
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {y | b + c < F y})) l
      ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {y | b + c ≤ F y})) l :=
        ENNReal.limsup_coe_mul_log_mono
          (.of_forall fun i ↦ measure_mono (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt))
    _ ≤ ((-(b + c) : ℝ) : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i)) l :=
        limsup_coe_mul_log_measure_le_of_lintegral_exp hpos hF.measurable _
    _ ≤ ((-(b + c) : ℝ) : EReal) + b := add_le_add le_rfl (hΛ.trans hΛb.le)
    _ = ((-c : ℝ) : EReal) := by rw [← EReal.coe_add]; ring_nf

/-- **The exponential Chebyshev upper bound on compact sets**: at an inverse speed `ε` tending to
`0` and eventually positive, let `F j`, `j ∈ J`, be continuous real functions with exponential
moments of rate `limsup ε log ∫⁻ exp (F j / ε) dμ ≤ Λ j`. Then every compact `K` satisfies
`limsup ε log μ(K) ≤ -inf_{x ∈ K} sup_j (F j x - Λ j)`. -/
theorem limsup_coe_mul_log_measure_le_of_isCompact (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i) {J : Type*} (F : J → X → ℝ) (hF : ∀ j, Continuous (F j))
    (Λ : J → EReal)
    (hΛ : ∀ j, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F j x / ε i)) ∂μ i)) l ≤ Λ j)
    {K : Set X} (hK : IsCompact K) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(⨅ x ∈ K, ⨆ j, ((F j x : EReal) - Λ j)) := by
  set R := ⨅ x ∈ K, ⨆ j, ((F j x : EReal) - Λ j)
  -- It suffices to bound the rate by `-c` for every real `c < R`.
  suffices h : ∀ c : ℝ, (c : EReal) < R →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤ ((-c : ℝ) : EReal) by
    rw [EReal.le_neg]
    by_contra hlt
    obtain ⟨c, hc₁, hc₂⟩ := EReal.exists_between_coe_real (not_le.1 hlt)
    have := (h c hc₂).trans_lt (by rwa [EReal.coe_neg, EReal.neg_lt_comm])
    exact lt_irrefl _ this
  intro c hc
  have hx : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l ≤ ((-c : ℝ) : EReal) := by
    intro x hxK
    obtain ⟨j, hj⟩ := lt_iSup_iff.1 (hc.trans_le (biInf_le _ hxK))
    exact exists_isOpen_limsup_coe_mul_log_measure_le hpos (hF j) (hΛ j) hj
  choose U hUo hxU hU using hx
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U fun x hx ↦ (hUo x hx).mem_nhds (hxU x hx)
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l
      ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (∑ x ∈ t, μ i (U x x.property))) l :=
        ENNReal.limsup_coe_mul_log_mono (.of_forall fun i ↦
          (measure_mono ht).trans (measure_biUnion_finset_le _ _))
    _ = ⨆ x ∈ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (U x x.property))) l :=
        ENNReal.limsup_coe_mul_log_sum (fun (x : K) i ↦ μ i (U x x.property)) t hε fun _ ↦ hpos
    _ ≤ ((-c : ℝ) : EReal) := iSup₂_le fun x _ ↦ hU x x.property

/-- **The exponential Chebyshev upper bound on compact sets**, at a speed `a n → ∞`: if
continuous `F j` have exponential moments with
`limsup (a n)⁻¹ log ∫⁻ exp (a n F j) dμₙ ≤ Λ j`, then every compact `K` satisfies
`limsup (a n)⁻¹ log μₙ(K) ≤ -inf_{x ∈ K} sup_j (F j x - Λ j)`. -/
theorem limsup_log_measure_le_of_lintegral_exp {μ : ℕ → Measure X} {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) {J : Type*} (F : J → X → ℝ) (hF : ∀ j, Continuous (F j))
    (Λ : J → EReal)
    (hΛ : ∀ j, limsup (fun n ↦ ((a n)⁻¹ : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (a n * F j x)) ∂μ n)) atTop ≤ Λ j)
    {K : Set X} (hK : IsCompact K) :
    limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n K)) atTop ≤
      -(⨅ x ∈ K, ⨆ j, ((F j x : EReal) - Λ j)) := by
  -- Pass to the inverse speed `ε n = (a n)⁻¹`, which agrees with it once `a n > 0`.
  have hapos : ∀ᶠ n in atTop, 0 < a n := ha.eventually_gt_atTop 0
  set ε : ℕ → ℝ≥0 := fun n ↦ ((a n)⁻¹).toNNReal
  have hεa : ∀ᶠ n in atTop, ((ε n : ℝ)) = (a n)⁻¹ :=
    hapos.mono fun n hn ↦ Real.coe_toNNReal _ (inv_nonneg.2 hn.le)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (continuous_real_toNNReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ha)
    rwa [Real.toNNReal_zero] at h
  have hpos : ∀ᶠ n in atTop, 0 < ε n :=
    hapos.mono fun n hn ↦ Real.toNNReal_pos.2 (inv_pos.2 hn)
  have hlim (A : Set X) : limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n A)) atTop =
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n A)) atTop :=
    limsup_congr (hεa.mono fun n hn ↦ by rw [hn])
  rw [hlim]
  refine limsup_coe_mul_log_measure_le_of_isCompact hε hpos F hF Λ (fun j ↦ ?_) hK
  refine (le_of_eq (limsup_congr ?_)).trans (hΛ j)
  filter_upwards [hεa] with n hn
  simp only [hn, div_inv_eq_mul, mul_comm (a n)]

end TauCeti.Probability
