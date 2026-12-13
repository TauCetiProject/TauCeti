/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Probability.LargeDeviations.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.MeasureTheory.Integral.Lebesgue.ExponentialBound
import TauCeti.MeasureTheory.Integral.Lebesgue.Slabs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Probability.LargeDeviations.RateFunction
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Instances.EReal

/-!
# Varadhan's lemma and the Laplace principle

A family of measures `μ i`, indexed along a filter `l`, satisfies the *Laplace principle* with
inverse speed `ε` and rate function `I` when, for every bounded continuous `f`, the normalized
logarithms of the exponential moments `ε i * log ∫⁻ exp (f / ε i) dμ i` tend to
`sup_x (f x - I x)` in `EReal`.

Varadhan's lemma says that a large deviation principle implies the Laplace principle with the
same rate, at an inverse speed tending to `0`. The lower bound holds for every lower
semicontinuous `f`: near a point `x` the integrand exceeds `exp ((f x - δ) / ε i)` on the open
set `{f > f x - δ}`, whose rate is bounded below by the principle. The upper bound holds for
every upper semicontinuous `f` bounded above. For bounded `f` it splits the range of `f` into
finitely many closed slabs of width `δ` (`TauCeti.lintegral_ofReal_exp_div_le_sum_slabs`) and
combines the upper bound of the principle on each slab with the principle of the largest term; a
function bounded only above is compared with its bounded truncation `max f r` for real `r` above
`sup_x (f x - I x)`. Neither goodness of the rate function nor total mass `1` is needed. Both
bounds also hold for the exponential moment restricted to a set, with the supremum taken over the
set: the lower bound on open sets and the upper bound on closed measurable sets; exponential
tilting (`TauCeti.Probability.HasLDP.tilted`) uses them.

For an unbounded continuous `φ` the lemma holds under the *tail condition*: the rate of the
exponential moment of `φ` restricted to `{M ≤ φ}` tends to `-∞` as `M → ∞`. The upper bound
splits the integral at `{M ≤ φ}`; below the level `M` the integrand is that of the truncation
`min φ M`, which is bounded above, and the principle of the largest term combines the two parts.
Again no goodness of the rate function is needed. The *moment condition* is a criterion for the
tail condition: if the exponential moments of `γ * φ` have finite limsup rate for some `γ > 1`,
the tail condition holds, so Varadhan's lemma applies to `φ`.

Conversely, on a pseudo-extended-metric space and at an inverse speed tending to `0`, the Laplace
principle with a good rate function implies the large deviation principle, so the two principles
are equivalent. The lower bound holds on every completely regular space and needs neither
goodness nor total mass `1`: for `x` in an open set `G` and a level `z < -I x`, a continuous
`g : X → [0, 1]` with `g x = 0` and `g = 1` off `G` gives the test function `z * g`, whose
exponential moment splits into the measure of `G` and an error of rate at most `z`, which the
principle of the largest term absorbs. For the upper bound on a closed set `F`, the test function
`c * (1 - thickenedIndicator δ F)` with a level `c ≤ 0` vanishes on `F` and equals `c` off the
`δ`-thickening of `F`, so it bounds the measure of `F` by its exponential moment; goodness lets
the thickening shrink to `F`.

## Main definitions

* `TauCeti.Probability.LaplacePrinciple l ε μ I`: the Laplace principle.

## Main results

* `TauCeti.Probability.LaplacePrinciple.eventually_pos`,
  `TauCeti.Probability.LaplacePrinciple.congr`: under the Laplace principle the inverse speed is
  eventually positive, and the principle only depends on the measures eventually along `l`.
* `TauCeti.Probability.LaplacePrinciple.tendsto_log_measure_univ`: under the Laplace principle the
  total masses have rate `-inf I`.
* `TauCeti.Probability.HasLDP.le_liminf_coe_mul_log_setLIntegral_exp`,
  `TauCeti.Probability.HasLDP.le_liminf_coe_mul_log_lintegral_exp`: the lower bound of
  Varadhan's lemma, for every lower semicontinuous function, over an open set and over the whole
  space.
* `TauCeti.Probability.HasLDP.limsup_coe_mul_log_setLIntegral_exp_le`,
  `TauCeti.Probability.HasLDP.limsup_coe_mul_log_lintegral_exp_le`: the upper bound of
  Varadhan's lemma, for upper semicontinuous functions bounded above, over a closed set and over
  the whole space.
* `TauCeti.Probability.HasLDP.laplacePrinciple`: Varadhan's lemma for bounded continuous
  functions.
* `TauCeti.Probability.le_liminf_coe_mul_log_measure_of_le_liminf_lintegral_exp`: on a
  completely regular space, at an inverse speed tending to `0` and with total-mass limsup rate
  strictly below `⊤`, lower bounds for the exponential moments of the bounded continuous functions
  give the lower bound of the large deviation principle on open sets.
* `TauCeti.Probability.LaplacePrinciple.le_liminf_coe_mul_log_measure`,
  `TauCeti.Probability.LaplacePrinciple.limsup_coe_mul_log_measure_le`: the lower bound of the
  large deviation principle on open sets, and for a good rate function the upper bound on closed
  sets, from the Laplace principle.
* `TauCeti.Probability.LaplacePrinciple.hasLDP`, `TauCeti.Probability.laplacePrinciple_iff_hasLDP`:
  for a good rate function the Laplace principle implies the large deviation principle, and the
  two are equivalent.
* `TauCeti.Probability.tendsto_limsup_log_setLIntegral_exp_of_moment`: the moment condition
  implies the tail condition.
* `TauCeti.Probability.HasLDP.limsup_coe_mul_log_lintegral_exp_le_of_tail`: the upper bound of
  Varadhan's lemma for upper semicontinuous functions under the tail condition.
* `TauCeti.Probability.HasLDP.tendsto_coe_mul_log_lintegral_exp`: Varadhan's lemma for continuous
  functions under the tail condition.
* `TauCeti.Probability.HasLDP.tendsto_coe_mul_log_lintegral_exp_of_moment`: Varadhan's lemma for
  continuous functions under the moment condition.

## Implementation notes

As for `TauCeti.Probability.HasLDP`, the results are stated at an inverse speed `ε i ≥ 0` along
an arbitrary filter. A family indexed by `n` at a speed `a n → ∞` is covered by taking
`ε n = (a n)⁻¹`, which tends to `0`; the exponent `a n * f x` then reads `f x / ε n`, and the
normalized logarithm `(a n)⁻¹ * log ∫⁻ exp (a n * f) dμ n` reads `ε n * log ∫⁻ exp (f / ε n) dμ n`.

The proof of `HasLDP.laplacePrinciple` follows `CKMA.varadhan` in lean-CKMA
(`CKMA/Probability/LargeDeviations.lean`), adapted from real Bochner integrals at speed `n + 1`
to lower integrals at a general inverse speed.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 4.3.1, (4.3.2) and (4.3.3), Lemmas 4.3.6 and 4.3.8.
* P. Dupuis, R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley (1997), Definition 1.2.2 and Theorems 1.2.1 and 1.2.3.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

section Laplace

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The family `μ i`, `i` along the filter `l`, satisfies the *Laplace principle* with inverse
speed `ε` and rate function `I`: for every bounded continuous `f`,
`ε i * log ∫⁻ exp (f / ε i) dμ i` tends to `sup_x (f x - I x)` in `EReal` (Dupuis–Ellis,
Definition 1.2.2, with the sign of `f` reversed). -/
def LaplacePrinciple (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l
    (𝓝 (⨆ x, ((f x : EReal) - I x)))

variable {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}

/-- Unfolding of `LaplacePrinciple`. -/
theorem laplacePrinciple_def : LaplacePrinciple l ε μ I ↔ ∀ f : X →ᵇ ℝ,
    Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l
    (𝓝 (⨆ x, ((f x : EReal) - I x))) :=
  Iff.rfl

/-- Under the Laplace principle, the normalized logarithms of the exponential moments of a
bounded continuous `f` tend to `sup_x (f x - I x)`. -/
theorem LaplacePrinciple.tendsto (h : LaplacePrinciple l ε μ I) (f : X →ᵇ ℝ) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l
    (𝓝 (⨆ x, ((f x : EReal) - I x))) :=
  h f

/-- Under the Laplace principle the inverse speed is eventually positive: at `ε i = 0` every
normalized logarithm is `0`, while the limits for the constant functions `0` and `1` cannot both
be `0`. -/
theorem LaplacePrinciple.eventually_pos (h : LaplacePrinciple l ε μ I) : ∀ᶠ i in l, 0 < ε i := by
  by_contra hne
  have hzero : ∃ᶠ i in l, ε i = 0 :=
    (not_eventually.1 hne).mono fun i hi => nonpos_iff_eq_zero.1 (not_lt.1 hi)
  -- Along the indices with `ε i = 0` the normalized logarithms vanish, so every limit is `0`.
  have hlim (f : X →ᵇ ℝ) : ⨆ x, ((f x : EReal) - I x) = 0 :=
    tendsto_nhds_unique_of_frequently_eq (h f) tendsto_const_nhds
      (hzero.mono fun i hi => by simp [hi])
  have h0 := hlim 0
  have h1 := hlim (BoundedContinuousFunction.const X 1)
  simp only [FunLike.coe_zero, Pi.zero_apply, EReal.coe_zero, zero_sub,
    BoundedContinuousFunction.const_apply, EReal.coe_one] at h0 h1
  -- Some `x` has `I x < 1`, and then `1 - I x > 0`.
  obtain ⟨x, hx⟩ := lt_iSup_iff.1 (h0 ▸ (show (-1 : EReal) < 0 by norm_num))
  have hx1 : (I x : EReal) < 1 := EReal.neg_lt_neg_iff.1 hx
  exact (h1 ▸ le_iSup (fun x => (1 : EReal) - I x) x).not_gt (EReal.sub_pos.2 hx1)

/-- The Laplace principle only depends on the measures eventually along `l`. -/
theorem LaplacePrinciple.congr {ν : ι → Measure X} (h : LaplacePrinciple l ε μ I)
    (hμν : μ =ᶠ[l] ν) : LaplacePrinciple l ε ν I := fun f =>
  (h f).congr' (hμν.mono fun i hi => by rw [hi])

/-- Under the Laplace principle the total masses have rate `-inf I`: this is the principle for the
function `0`. -/
theorem LaplacePrinciple.tendsto_log_measure_univ (h : LaplacePrinciple l ε μ I) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l
      (𝓝 (-((⨅ x, I x : ℝ≥0∞) : EReal))) := by
  have h0 := h 0
  simp only [FunLike.coe_zero, Pi.zero_apply, zero_div, Real.exp_zero, ENNReal.ofReal_one,
    lintegral_one, EReal.coe_zero, zero_sub] at h0
  convert h0 using 2
  rw [EReal.coe_ennreal_iInf]
  simpa using EReal.sub_iInf 0 (fun x => (I x : EReal))

/-- **Lower bound of Varadhan's lemma on an open set.** Under a large deviation principle, every
lower semicontinuous `f` and open set `G` satisfy
`sup_{x ∈ G} (f x - I x) ≤ liminf ε i * log ∫⁻_G exp (f / ε i) dμ i`. -/
theorem HasLDP.le_liminf_coe_mul_log_setLIntegral_exp [OpensMeasurableSpace X]
    (h : HasLDP l ε μ I) {f : X → ℝ} (hf : LowerSemicontinuous f) {G : Set X} (hG : IsOpen G) :
    ⨆ x ∈ G, ((f x : EReal) - I x) ≤ liminf (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l := by
  set L := liminf (fun i => ((ε i : ℝ) : EReal) *
    ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l
  -- Every level `c < f x` at `x ∈ G` gives `c - I x ≤ L`, through the open set `{c < f} ∩ G`.
  have hc (x : X) (hx : x ∈ G) (c : ℝ) (hcx : c < f x) : (c : EReal) - I x ≤ L := by
    set U := {y | c < f y} ∩ G
    have hU : IsOpen U := (hf.isOpen_preimage c).inter hG
    have hle (i : ι) (hi : 0 < ε i) : (c : EReal) + ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) ≤
        ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x in G, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i) := by
      rw [← ENNReal.coe_mul_log_ofReal_exp_div_mul hi]
      refine ENNReal.coe_mul_log_monotone _ ?_
      calc ENNReal.ofReal (Real.exp (c / ε i)) * μ i U
          = ∫⁻ _ in U, ENNReal.ofReal (Real.exp (c / ε i)) ∂μ i := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in U, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i :=
            setLIntegral_mono' hU.measurableSet fun y hy => ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hy.1.le (ε i).coe_nonneg))
        _ ≤ _ := lintegral_mono_set Set.inter_subset_right
    calc (c : EReal) - I x ≤ (c : EReal) + -((⨅ y ∈ U, I y : ℝ≥0∞) : EReal) :=
          -- `x ∈ U` unfolds to `c < f x` and `x ∈ G`.
          TauCeti.EReal.add_neg_coe_ennreal_biInf_le_iff.1 le_rfl x ⟨hcx, hx⟩
      _ ≤ (c : EReal) + liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l :=
          add_le_add le_rfl (h.lower_bound U hU)
      _ ≤ L := by
          rw [← EReal.liminf_coe_add]
          exact liminf_le_liminf (h.eventually_pos.mono hle)
  refine iSup₂_le fun x hx => TauCeti.EReal.coe_sub_coe_ennreal_le_of_coe_sub_toReal_le fun hI => ?_
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' := hc x hx (z + (I x).toReal) (by linarith [EReal.coe_lt_coe_iff.1 hz])
  rwa [TauCeti.EReal.coe_sub_coe_ennreal_of_ne_top hI, add_sub_cancel_right] at hz'

/-- **Lower bound of Varadhan's lemma.** Under a large deviation principle, every lower
semicontinuous `f` satisfies `sup_x (f x - I x) ≤ liminf ε i * log ∫⁻ exp (f / ε i) dμ i`. -/
theorem HasLDP.le_liminf_coe_mul_log_lintegral_exp [OpensMeasurableSpace X]
    (h : HasLDP l ε μ I) {f : X → ℝ} (hf : LowerSemicontinuous f) :
    ⨆ x, ((f x : EReal) - I x) ≤ liminf (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l := by
  simpa using h.le_liminf_coe_mul_log_setLIntegral_exp hf isOpen_univ

/-- The upper bound of Varadhan's lemma on a closed set for an upper semicontinuous `f` with
`m ≤ f ≤ M`; the public form `HasLDP.limsup_coe_mul_log_setLIntegral_exp_le` needs only `f ≤ M`. -/
private theorem HasLDP.limsup_coe_mul_log_setLIntegral_exp_le_of_le_of_le (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {f : X → ℝ} (hf : UpperSemicontinuous f) {m M : ℝ}
    (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) {C : Set X} (hC : IsClosed C)
    (hCm : MeasurableSet C) :
    limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤
      ⨆ x ∈ C, ((f x : EReal) - I x) := by
  set S := ⨆ x ∈ C, ((f x : EReal) - I x)
  -- By the slab bound and the principle of the largest term, the limsup is at most `S + δ`.
  have hδ (δ : ℝ) (hδ : 0 < δ) : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤ S + δ := by
    set F : ℕ → Set X := fun k => {x | m + k * δ ≤ f x}
    refine (ENNReal.limsup_coe_mul_log_mono (Eventually.of_forall fun i =>
      lintegral_ofReal_exp_div_le_sum_slabs hm hM hδ (ε i) ((μ i).restrict C))).trans ?_
    simp only [Measure.restrict_apply' hCm]
    rw [ENNReal.limsup_coe_mul_log_sum _ _ hε fun h0 =>
      absurd (Finset.range_eq_empty_iff.1 h0) (Nat.add_one_ne_zero _)]
    refine iSup₂_le fun k _ => ?_
    -- The closed set `F k ∩ C` has rate at most `S + δ`, since `f ≥ m + k δ` on it.
    rw [limsup_congr (h.eventually_pos.mono fun i hi =>
      ENNReal.coe_mul_log_ofReal_exp_div_mul hi _ (μ i (F k ∩ C))), EReal.limsup_coe_add]
    refine (add_le_add le_rfl
      (h.upper_bound _ ((hf.isClosed_preimage _).inter hC))).trans ?_
    refine TauCeti.EReal.add_neg_coe_ennreal_biInf_le_iff.2 fun x hx => ?_
    rw [EReal.coe_add, sub_eq_add_neg, add_right_comm]
    exact add_le_add ((add_le_add (EReal.coe_le_coe_iff.2 hx.1) le_rfl).trans
      (le_iSup₂ (f := fun y _ => (f y : EReal) - I y) x hx.2)) le_rfl
  exact EReal.le_of_forall_pos_le_add hδ

/-- **Upper bound of Varadhan's lemma on a closed set.** Under a large deviation principle at an
inverse speed tending to `0`, every upper semicontinuous `f` bounded above, `f ≤ M`, and every
closed measurable set `C` satisfy
`limsup ε i * log ∫⁻_C exp (f / ε i) dμ i ≤ sup_{x ∈ C} (f x - I x)`. -/
theorem HasLDP.limsup_coe_mul_log_setLIntegral_exp_le (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {f : X → ℝ} (hf : UpperSemicontinuous f) {M : ℝ}
    (hM : ∀ x, f x ≤ M) {C : Set X} (hC : IsClosed C) (hCm : MeasurableSet C) :
    limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in C, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤
      ⨆ x ∈ C, ((f x : EReal) - I x) := by
  set S := ⨆ x ∈ C, ((f x : EReal) - I x)
  -- For a real `r` above `S`, the bounded truncation `max f r` gives the bound `r`.
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  obtain ⟨r, hSr, hrz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  calc _ ≤ limsup (fun i => ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in C, ENNReal.ofReal (Real.exp (max (f x) r / ε i)) ∂μ i)) l :=
        ENNReal.limsup_coe_mul_log_mono (Eventually.of_forall fun i => lintegral_mono fun x =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (div_le_div_of_nonneg_right (le_max_left _ _) (ε i).coe_nonneg)))
    _ ≤ ⨆ x ∈ C, ((max (f x) r : ℝ) - I x : EReal) :=
        h.limsup_coe_mul_log_setLIntegral_exp_le_of_le_of_le hε
          (hf.sup upperSemicontinuous_const) (fun x => le_max_right (f x) r)
          (fun x => max_le_max_right r (hM x)) hC hCm
    _ ≤ r := iSup₂_le fun x hx => by
        rcases le_total (f x) r with hfr | hrf
        · rw [max_eq_right hfr]
          exact TauCeti.EReal.coe_sub_coe_ennreal_le_of_coe_sub_toReal_le fun _ =>
            EReal.coe_le_coe_iff.2 (sub_le_self r ENNReal.toReal_nonneg)
        · rw [max_eq_left hrf]
          exact (le_iSup₂ (f := fun y _ => ((f y : EReal) - I y)) x hx).trans hSr.le
    _ ≤ z := hrz.le

/-- **Upper bound of Varadhan's lemma.** Under a large deviation principle at an inverse speed
tending to `0`, every upper semicontinuous `f` bounded above, `f ≤ M`, satisfies
`limsup ε i * log ∫⁻ exp (f / ε i) dμ i ≤ sup_x (f x - I x)`. -/
theorem HasLDP.limsup_coe_mul_log_lintegral_exp_le (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {f : X → ℝ} (hf : UpperSemicontinuous f) {M : ℝ}
    (hM : ∀ x, f x ≤ M) :
    limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤
      ⨆ x, ((f x : EReal) - I x) := by
  simpa using h.limsup_coe_mul_log_setLIntegral_exp_le hε hf hM isClosed_univ MeasurableSet.univ

/-- **Varadhan's lemma** for bounded continuous functions: at an inverse speed tending to `0`, a
large deviation principle implies the Laplace principle with the same rate (Dupuis–Ellis,
Theorem 1.2.1; Dembo–Zeitouni, Theorem 4.3.1). -/
theorem HasLDP.laplacePrinciple [OpensMeasurableSpace X] (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) : LaplacePrinciple l ε μ I := fun f =>
  tendsto_of_le_liminf_of_limsup_le
    (h.le_liminf_coe_mul_log_lintegral_exp f.continuous.lowerSemicontinuous)
    (h.limsup_coe_mul_log_lintegral_exp_le hε f.continuous.upperSemicontinuous f.apply_le_norm)

end Laplace

section Converse

open Metric

variable {ι X : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {I : X → ℝ≥0∞}

/-- **Lower bound from exponential moments.** On a completely regular space, at an inverse speed
tending to `0`, suppose that the total masses have limsup rate below `⊤` and that
`f x - I x ≤ liminf ε i * log ∫⁻ exp (f / ε i) dμ i` for every bounded continuous `f` and every
point `x`. Then the lower bound of the large deviation principle holds on every open set `G`:
`-(⨅ x ∈ G, I x) ≤ liminf ε i * log (μ i G)`. -/
theorem le_liminf_coe_mul_log_measure_of_le_liminf_lintegral_exp [TopologicalSpace X]
    [CompletelyRegularSpace X] [MeasurableSpace X] {μ : ι → Measure X}
    (hε : Tendsto ε l (𝓝 0))
    (hmass : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l < ⊤)
    (h : ∀ (f : X →ᵇ ℝ) (x : X), (f x : EReal) - I x ≤ liminf (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i)) l)
    {G : Set X} (hG : IsOpen G) :
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx => ?_
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  by_cases hpos : ∀ᶠ i in l, 0 < ε i
  swap
  · -- If `ε i = 0` frequently, every liminf is at most `0`, so `-z - I x ≤ 0`: impossible.
    have hzero : ∃ᶠ i in l, ε i = 0 :=
      (not_eventually.1 hpos).mono fun i hi => nonpos_iff_eq_zero.1 (not_lt.1 hi)
    have hle := (h (BoundedContinuousFunction.const X (-z)) x).trans
      (liminf_le_of_frequently_le' (x := 0) (hzero.mono fun i hi => by simp [hi]))
    rw [BoundedContinuousFunction.const_apply, EReal.coe_neg] at hle
    exact absurd (EReal.sub_pos.2 (EReal.lt_neg_comm.1 hz)) hle.not_gt
  have hz0 : z ≤ 0 :=
    EReal.coe_nonpos.1 (hz.le.trans (EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _)))
  -- The total masses have limsup rate at most some real `M ≥ 0`.
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
      limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ (M : EReal) := by
    obtain ⟨M, hM, -⟩ := EReal.exists_between_coe_real hmass
    exact ⟨max M 0, le_max_right _ _, hM.le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))⟩
  -- For `x ∈ G` and a level `z < -I x`, a continuous `g : X → [0, 1]` with `g x = 0` and `g = 1`
  -- off `G` gives the test function `(z - M) * g`, which vanishes at `x`, is nonpositive, and
  -- equals `z - M` off `G`. Its exponential moment is at most `μ i G` plus an error of rate at
  -- most `z`, and the principle of the largest term bounds the rate of `μ i G` below by `z`.
  obtain ⟨g, hg, hgx, hgG⟩ := CompletelyRegularSpace.completely_regular_isOpen x G hG hx
  obtain ⟨f, hf⟩ : ∃ f : X →ᵇ ℝ, ∀ y, f y = (z - M) * g y :=
    ⟨(z - M) • (BoundedContinuousFunction.mkOfCompact ⟨((↑) : unitInterval → ℝ),
      continuous_subtypeVal⟩).compContinuous ⟨g, hg⟩, fun _ => rfl⟩
  have hint (i : ι) : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i ≤
      μ i G + ENNReal.ofReal (Real.exp ((z - M) / ε i)) * μ i Set.univ :=
    (μ i).lintegral_ofReal_exp_div_le_measure_add (ε i)
      (fun y => hf y ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) (unitInterval.nonneg (g y)))
      (fun y hy => by rw [hf y, hgG hy, Pi.one_apply, Set.Icc.coe_one, mul_one])
  -- The error term has limsup rate at most `z`, since the total masses have rate at most `M`.
  have herr : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp ((z - M) / ε i)) * μ i Set.univ)) l ≤ z := by
    rw [limsup_congr (hpos.mono fun i hi =>
      ENNReal.coe_mul_log_ofReal_exp_div_mul hi (z - M) (μ i Set.univ)), EReal.limsup_coe_add]
    refine (add_le_add (le_refl ((z - M : ℝ) : EReal)) hM).trans_eq ?_
    rw [← EReal.coe_add, sub_add_cancel]
  have hlt :=
    calc (z : EReal) < (f x : EReal) - I x := by
          rwa [hf x, hgx, Set.Icc.coe_zero, mul_zero, EReal.coe_zero, zero_sub]
      _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i)) l := h f x
      _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log
          (μ i G + ENNReal.ofReal (Real.exp ((z - M) / ε i)) * μ i Set.univ)) l :=
          ENNReal.liminf_coe_mul_log_mono (.of_forall hint)
      _ ≤ _ := ENNReal.liminf_coe_mul_log_add_le _ _ hε
  exact ((lt_max_iff.1 hlt).resolve_right herr.not_gt).le

/-- **Lower bound from the Laplace principle.** On a completely regular space, at an inverse speed
tending to `0`, the Laplace principle implies the lower bound of the large deviation principle on
every open set `G`: `-(⨅ x ∈ G, I x) ≤ liminf ε i * log (μ i G)`. Neither total mass `1` nor a
good rate function is needed, and the rate function need not be lower semicontinuous. -/
theorem LaplacePrinciple.le_liminf_coe_mul_log_measure [TopologicalSpace X]
    [CompletelyRegularSpace X] [MeasurableSpace X] {μ : ι → Measure X}
    (h : LaplacePrinciple l ε μ I) (hε : Tendsto ε l (𝓝 0)) {G : Set X} (hG : IsOpen G) :
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  exact le_liminf_coe_mul_log_measure_of_le_liminf_lintegral_exp hε
    ((h.tendsto_log_measure_univ.limsup_eq.trans_le
      (EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _))).trans_lt EReal.zero_lt_top)
    (fun f x => (le_iSup (fun y => (f y : EReal) - I y) x).trans_eq (h f).liminf_eq.symm) hG

variable [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ι → Measure X}

/-- **Upper bound from the Laplace principle.** On a pseudo-extended-metric space, for a good rate
function, the Laplace principle implies the upper bound of the large deviation principle on every
closed set `F`: `limsup ε i * log (μ i F) ≤ -(⨅ x ∈ F, I x)`. No condition on the inverse speed
and no total mass `1` is needed. -/
theorem LaplacePrinciple.limsup_coe_mul_log_measure_le (h : LaplacePrinciple l ε μ I)
    (hI : IsGoodRateFunction I) {F : Set X} (hF : IsClosed F) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  -- Goodness gives a `δ`-thickening of `F` over which the negated infimum of `I` is below `z`.
  obtain ⟨δ, hδ, hδz⟩ := hI.exists_neg_coe_biInf_cthickening_lt hF hz
  -- At the level `c = min z 0`, the test function `c * (1 - thickenedIndicator δ F)` vanishes on
  -- `F` and equals `c` off the thickening, so it bounds the measure of `F` by its exponential
  -- moment, whose rate is at most the larger of `c` and the negated infimum of `I` over the
  -- thickening.
  set c := min z 0
  have hg (y : X) : (0 : ℝ) ≤ 1 - thickenedIndicator hδ F y :=
    sub_nonneg.2 (NNReal.coe_le_one.2 (thickenedIndicator_le_one hδ F y))
  obtain ⟨f, hf⟩ : ∃ f : X →ᵇ ℝ, ∀ y, f y = c * (1 - thickenedIndicator hδ F y) :=
    ⟨c • (1 - (thickenedIndicator hδ F).comp _ NNReal.isometry_coe.lipschitzWith), fun _ => rfl⟩
  calc limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l
      ≤ limsup (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i)) l := by
        refine ENNReal.limsup_coe_mul_log_mono (.of_forall fun i => ?_)
        rw [← lintegral_indicator_one hF.measurableSet]
        exact lintegral_mono (Set.indicator_le fun y hy => by
          simp [hf y, thickenedIndicator_one hδ F hy])
    _ = ⨆ y, ((f y : EReal) - I y) := (h f).limsup_eq
    _ ≤ z := iSup_le fun y => ?_
  by_cases hy : y ∈ thickening δ F
  -- On the thickening, `f y - I y ≤ -I y`, at most the negated infimum over the thickening.
  · have hfy : f y ≤ 0 :=
      (hf y).le.trans (mul_nonpos_of_nonpos_of_nonneg (min_le_right z 0) (hg y))
    calc (f y : EReal) - I y ≤ ((0 : ℝ) : EReal) - I y :=
          EReal.sub_le_sub (EReal.coe_le_coe_iff.2 hfy) le_rfl
      _ = -(I y : EReal) := by rw [EReal.coe_zero, zero_sub]
      _ ≤ -((⨅ x ∈ cthickening δ F, I x : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
            (biInf_le I (thickening_subset_cthickening δ F hy)))
      _ ≤ z := hδz.le
  -- Off the thickening, `f y - I y ≤ min z 0 ≤ z`.
  · rw [hf y, thickenedIndicator_zero hδ F hy, NNReal.coe_zero, sub_zero, mul_one]
    exact TauCeti.EReal.coe_sub_coe_ennreal_le_of_coe_sub_toReal_le fun _ =>
      EReal.coe_le_coe_iff.2 ((sub_le_self _ ENNReal.toReal_nonneg).trans (min_le_left z 0))

/-- **Converse of Varadhan's lemma.** On a pseudo-extended-metric space, at an inverse speed
tending to `0`, the Laplace principle with a good rate function implies the large deviation
principle with the same rate (Dupuis–Ellis, Theorem 1.2.3). -/
theorem LaplacePrinciple.hasLDP (h : LaplacePrinciple l ε μ I) (hε : Tendsto ε l (𝓝 0))
    (hI : IsGoodRateFunction I) : HasLDP l ε μ I :=
  ⟨hI.lowerSemicontinuous, fun _ hG => h.le_liminf_coe_mul_log_measure hε hG,
    fun _ hF => h.limsup_coe_mul_log_measure_le hI hF⟩

/-- **The Laplace principle is equivalent to the large deviation principle** for a good rate
function, on a pseudo-extended-metric space and at an inverse speed tending to `0`
(Dupuis–Ellis, Theorems 1.2.1 and 1.2.3). -/
theorem laplacePrinciple_iff_hasLDP (hε : Tendsto ε l (𝓝 0)) (hI : IsGoodRateFunction I) :
    LaplacePrinciple l ε μ I ↔ HasLDP l ε μ I :=
  ⟨fun h => h.hasLDP hε hI, fun h => h.laplacePrinciple hε⟩

end Converse

section Moment

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}

/-- **The moment condition.** At an eventually positive inverse speed, if `φ` is eventually
almost everywhere measurable and for some `γ > 1` the exponential moments of `γ * φ` have
limsup rate `< ⊤`, then the exponential moments of `φ` restricted to `{M ≤ φ}` have limsup rate
tending to `⊥` as `M → ∞`: this is the tail condition of Varadhan's lemma (Dembo–Zeitouni,
(4.3.3)). -/
theorem tendsto_limsup_log_setLIntegral_exp_of_moment (hε : ∀ᶠ i in l, 0 < ε i) {φ : X → ℝ}
    (hφ : ∀ᶠ i in l, AEMeasurable φ (μ i)) {γ : ℝ} (hγ : 1 < γ)
    (hmom : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / ε i)) ∂μ i)) l < ⊤) :
    Tendsto (fun M : ℝ => limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l)
      atTop (𝓝 ⊥) := by
  set C := limsup (fun i => ((ε i : ℝ) : EReal) *
    ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / ε i)) ∂μ i)) l
  -- On `{M ≤ φ}`, `exp (φ / ε) ≤ exp ((1 - γ) M / ε) * exp (γ φ / ε)`.
  have hbound (M : ℝ) : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l ≤
      (((1 - γ) * M : ℝ) : EReal) + C := by
    rw [← EReal.limsup_coe_add]
    refine limsup_le_limsup ((hε.and hφ).mono fun i ⟨hi, hφi⟩ => ?_)
    rw [← ENNReal.coe_mul_log_ofReal_exp_div_mul hi]
    refine ENNReal.coe_mul_log_monotone _ ?_
    calc ∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i
        ≤ ∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp ((1 - γ) * M / ε i)) *
            ENNReal.ofReal (Real.exp (γ * φ x / ε i)) ∂μ i := by
          refine setLIntegral_mono_ae
            (by have := hφi.restrict (s := {x | M ≤ φ x}); fun_prop) (.of_forall fun x hx => ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← add_div]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
            (div_le_div_of_nonneg_right ?_ (ε i).coe_nonneg))
          nlinarith [mul_nonneg (sub_nonneg.2 hγ.le) (sub_nonneg.2 (Set.mem_ofPred.1 hx))]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((1 - γ) * M / ε i)) *
            ENNReal.ofReal (Real.exp (γ * φ x / ε i)) ∂μ i :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- The bound `(1 - γ) M + C` tends to `⊥`, since `C < ⊤`.
  have hlim : Tendsto (fun M : ℝ => (((1 - γ) * M : ℝ) : EReal) + C) atTop (𝓝 ⊥) := by
    have h1 : Tendsto (fun M : ℝ => (((1 - γ) * M : ℝ) : EReal)) atTop (𝓝 ⊥) :=
      EReal.tendsto_coe_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have h2 := (EReal.continuousAt_add (p := (⊥, C)) (.inl bot_ne_top)
      (.inr hmom.ne)).tendsto.comp (h1.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def, EReal.bot_add] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbound

end Moment

section Tail

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}

/-- **Upper bound of Varadhan's lemma under the tail condition.** Under a large deviation
principle at an inverse speed tending to `0`, let `φ` be upper semicontinuous and satisfy the tail
condition: the limsup rate of `∫⁻ x in {M ≤ φ}, exp (φ x / ε i) ∂μ i` tends to `⊥` as `M → ∞`.
Then `limsup ε i * log ∫⁻ exp (φ / ε i) dμ i ≤ sup_x (φ x - I x)`. -/
theorem HasLDP.limsup_coe_mul_log_lintegral_exp_le_of_tail (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {φ : X → ℝ} (hφ : UpperSemicontinuous φ)
    (htail : Tendsto (fun M : ℝ => limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l)
      atTop (𝓝 ⊥)) :
    limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l ≤
      ⨆ x, ((φ x : EReal) - I x) := by
  set S := ⨆ x, ((φ x : EReal) - I x)
  set T := fun M : ℝ => limsup (fun i => ((ε i : ℝ) : EReal) *
    ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l
  -- For every level `M`, split the integral at `{M ≤ φ}`: below `M` the integrand is that of the
  -- truncation `min φ M`, bounded above, and above `M` the tail condition applies.
  have hM (M : ℝ) : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l ≤ max S (T M) := by
    have hs : MeasurableSet {x | M ≤ φ x} := (hφ.isClosed_preimage M).measurableSet
    have hsplit (i : ι) : ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (min (φ x) M / ε i)) ∂μ i +
          ∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i := by
      rw [← lintegral_add_compl _ hs, add_comm]
      refine add_le_add ((setLIntegral_mono' hs.compl fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)) le_rfl
      rw [min_eq_left (le_of_lt (not_le.1 hx))]
    refine (ENNReal.limsup_coe_mul_log_mono (.of_forall hsplit)).trans ?_
    rw [ENNReal.limsup_coe_mul_log_add _ _ hε]
    refine max_le_max ?_ le_rfl
    refine (h.limsup_coe_mul_log_lintegral_exp_le hε (hφ.inf upperSemicontinuous_const)
      fun x => min_le_right (φ x) M).trans (iSup_mono fun x => ?_)
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (min_le_left _ _)) le_rfl
  -- Letting `M → ∞`, the bounds `max S (T M)` tend to `max S ⊥ = S`.
  simpa using ge_of_tendsto' (tendsto_const_nhds.max htail) hM

/-- **Varadhan's lemma, tail form.** Under a large deviation principle at an inverse speed tending
to `0`, every continuous `φ` satisfying the tail condition (the limsup rate of
`∫⁻ x in {M ≤ φ}, exp (φ x / ε i) ∂μ i` tends to `⊥` as `M → ∞`) has
`ε i * log ∫⁻ exp (φ / ε i) dμ i → sup_x (φ x - I x)` (Dembo–Zeitouni, Theorem 4.3.1). -/
theorem HasLDP.tendsto_coe_mul_log_lintegral_exp (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0))
    {φ : X → ℝ} (hφ : Continuous φ)
    (htail : Tendsto (fun M : ℝ => limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l)
      atTop (𝓝 ⊥)) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l
      (𝓝 (⨆ x, ((φ x : EReal) - I x))) :=
  tendsto_of_le_liminf_of_limsup_le (h.le_liminf_coe_mul_log_lintegral_exp hφ.lowerSemicontinuous)
    (h.limsup_coe_mul_log_lintegral_exp_le_of_tail hε hφ.upperSemicontinuous htail)

/-- **Varadhan's lemma under the moment condition.** Under a large deviation principle at an
inverse speed tending to `0`, if `φ` is continuous and for some `γ > 1` the exponential moments of
`γ * φ` have limsup rate `< ⊤`, then `ε i * log ∫⁻ exp (φ / ε i) dμ i → sup_x (φ x - I x)`
(Dembo–Zeitouni, Theorem 4.3.1 with (4.3.3)). -/
theorem HasLDP.tendsto_coe_mul_log_lintegral_exp_of_moment (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {φ : X → ℝ} (hφ : Continuous φ) {γ : ℝ} (hγ : 1 < γ)
    (hmom : limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / ε i)) ∂μ i)) l < ⊤) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / ε i)) ∂μ i)) l
      (𝓝 (⨆ x, ((φ x : EReal) - I x))) :=
  h.tendsto_coe_mul_log_lintegral_exp hε hφ <| tendsto_limsup_log_setLIntegral_exp_of_moment
    h.eventually_pos (.of_forall fun _ => hφ.measurable.aemeasurable) hγ hmom

end Tail

end TauCeti.Probability
