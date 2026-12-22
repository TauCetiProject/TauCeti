/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.ExtendedLog
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Local entropy

Let `ν` be a measure on a pseudometric space `X` and `T : X → X` a map. The Bowen ball
`B_n(x, ε)` is the set of `y` with `dist (T^[k] x) (T^[k] y) < ε` for all `k < n`, the ball about
`x` of Mathlib's dynamical entourage `Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n`
(`TauCeti.ball_dynEntourage_eq_setOf_forall_dist_lt`). The local
entropies at `x` are the exponential rates of decay of `ν (B_n(x, ε))`, as `n → ∞` and then
`ε → 0`:

* `TauCeti.lowerLocalEntropy ν T x = sup_{ε > 0} liminf_n I(ν (B_n(x, ε))) / n`,
* `TauCeti.upperLocalEntropy ν T x = sup_{ε > 0} limsup_n I(ν (B_n(x, ε))) / n`,

where `I = TauCeti.atomInformation` is the information `I(p) = -log p`, with `I(0) = ∞`; it is the
truncation `(-ENNReal.log p).toENNReal` of the extended logarithm
(`TauCeti.atomInformation_eq_toENNReal_neg_log`). Both take
values in `[0, ∞]`. The rates increase as `ε` decreases, so the suprema are limits as `ε → 0`, and
they may be computed along `ε = 1 / (m + 1)`.

The Brin–Katok theorem, in `TauCeti.Dynamics.Ergodic.MeasureEntropy.BrinKatok`, compares these
functions with the Kolmogorov–Sinai entropy of `T`.

## Main results

* `TauCeti.lowerLocalEntropy_le_upperLocalEntropy`.
* `TauCeti.lowerLocalEntropy_eq_iSup_nat`, `TauCeti.upperLocalEntropy_eq_iSup_nat`: the suprema
  along `ε = 1 / (m + 1)`.
* `TauCeti.tendsto_atomInformation_measure_ball_div_atTop_zero`: with balls in place of Bowen
  balls the rates of decay are `0` on the support of `ν`, for every map.
* `LipschitzWith.lowerLocalEntropy_eq_zero`, `LipschitzWith.upperLocalEntropy_eq_zero`: a map that
  does not increase distances has local entropies zero on the support of `ν`.
* `TauCeti.measurable_lowerLocalEntropy`, `TauCeti.measurable_upperLocalEntropy`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {mX : MeasurableSpace X}

/-- The lower local entropy of `T` at `x` for the measure `ν`: the supremum over `ε > 0` of
`liminf_n I(ν (B_n(x, ε))) / n`, where `B_n(x, ε)` is the Bowen ball. -/
noncomputable def lowerLocalEntropy (ν : Measure X) (T : X → X) (x : X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), liminf (fun n : ℕ ↦
    atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n) atTop

/-- The upper local entropy of `T` at `x` for the measure `ν`: the supremum over `ε > 0` of
`limsup_n I(ν (B_n(x, ε))) / n`, where `B_n(x, ε)` is the Bowen ball. -/
noncomputable def upperLocalEntropy (ν : Measure X) (T : X → X) (x : X) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ ↦
    atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n) atTop

omit mX in
/-- The Bowen ball `B_n(x, ε)` is the ball about `x` of the dynamical entourage of the strict
`ε`-neighbourhood of the diagonal. -/
theorem ball_dynEntourage_eq_setOf_forall_dist_lt (T : X → X) (x : X) (ε : ℝ) (n : ℕ) :
    (Dynamics.dynEntourage T {p : X × X | dist p.1 p.2 < ε} n).ball x =
      {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε} := by
  ext y
  rw [Dynamics.mem_ball_dynEntourage]
  simp [dist_comm]

variable (ν : Measure X) (T : X → X) (x : X)

theorem lowerLocalEntropy_def :
    lowerLocalEntropy ν T x = ⨆ (ε : ℝ) (_ : 0 < ε), liminf (fun n : ℕ ↦
      atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n) atTop :=
  (rfl)

theorem upperLocalEntropy_def :
    upperLocalEntropy ν T x = ⨆ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ ↦
      atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n) atTop :=
  (rfl)

/-- The lower local entropy is at most the upper local entropy, at every point. -/
theorem lowerLocalEntropy_le_upperLocalEntropy :
    lowerLocalEntropy ν T x ≤ upperLocalEntropy ν T x :=
  iSup₂_mono fun _ _ ↦ liminf_le_limsup

variable {ν T x}

/-- The information of the Bowen balls decreases as the radius increases. -/
theorem atomInformation_bowenBall_div_anti {ε ε' : ℝ} (h : ε ≤ ε') (n : ℕ) :
    atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε'}) / n ≤
      atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n :=
  ENNReal.div_le_div_right (antitone_atomInformation
    (measure_mono fun _ hy ↦ fun k hk ↦ (hy k hk).trans_le h)) _

variable (ν T x)

/-- The lower local entropy is the supremum of the lower rates at the radii `1 / (m + 1)`. -/
theorem lowerLocalEntropy_eq_iSup_nat :
    lowerLocalEntropy ν T x = ⨆ m : ℕ, liminf (fun n : ℕ ↦
      atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < 1 / (m + 1)}) / n) atTop :=
  Antitone.iSup_pos_eq_iSup_one_div fun _ _ h ↦
    liminf_le_liminf (.of_forall fun n ↦ atomInformation_bowenBall_div_anti h n)

/-- The upper local entropy is the supremum of the upper rates at the radii `1 / (m + 1)`. -/
theorem upperLocalEntropy_eq_iSup_nat :
    upperLocalEntropy ν T x = ⨆ m : ℕ, limsup (fun n : ℕ ↦
      atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < 1 / (m + 1)}) / n) atTop :=
  Antitone.iSup_pos_eq_iSup_one_div fun _ _ h ↦
    limsup_le_limsup (.of_forall fun n ↦ atomInformation_bowenBall_div_anti h n)

variable {x} in
/-- A point outside the support of `ν` has infinite lower local entropy. -/
theorem lowerLocalEntropy_eq_top_of_measure_ball_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h : ν (Metric.ball x ε) = 0) : lowerLocalEntropy ν T x = ∞ := by
  refine top_le_iff.1 (le_iSup₂_of_le ε hε (le_liminf_of_le (by isBoundedDefault) ?_))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε} = 0 :=
    measure_mono_null (fun y hy ↦ Metric.mem_ball'.2 (hy 0 hn)) h
  rw [h0, atomInformation_zero, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

variable {x} in
/-- A point outside the support of `ν` has infinite upper local entropy. -/
theorem upperLocalEntropy_eq_top_of_measure_ball_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h : ν (Metric.ball x ε) = 0) : upperLocalEntropy ν T x = ∞ :=
  top_le_iff.1 ((lowerLocalEntropy_eq_top_of_measure_ball_eq_zero ν T hε h).symm.trans_le
    (lowerLocalEntropy_le_upperLocalEntropy ν T x))

variable {ν x} in
/-- With balls in place of Bowen balls the rates of decay vanish: at a point `x` of the support of
`ν`, `I(ν (B(x, ε))) / n` tends to `0` for every `ε > 0`. -/
theorem tendsto_atomInformation_measure_ball_div_atTop_zero (hx : x ∈ ν.support) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ atomInformation (ν (Metric.ball x ε)) / n) atTop (𝓝 0) :=
  tendsto_atomInformation_div_atTop_zero
    (Measure.mem_support_iff_forall x |>.1 hx _ (Metric.ball_mem_nhds x hε)).ne'

variable {ν T x} in
/-- A map that does not increase distances, for instance an isometry, has upper local entropy zero
at every point of the support of `ν`: its Bowen balls are balls. -/
theorem _root_.LipschitzWith.upperLocalEntropy_eq_zero (hT : LipschitzWith 1 T)
    (hx : x ∈ ν.support) : upperLocalEntropy ν T x = 0 := by
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun ε hε ↦ ?_)
  rw [← (tendsto_atomInformation_measure_ball_div_atTop_zero hx hε).limsup_eq]
  refine limsup_le_limsup (.of_forall fun n ↦
    ENNReal.div_le_div_right (antitone_atomInformation (measure_mono fun y hy ↦ fun k _ ↦ ?_)) _)
  have h := (hT.iterate k).dist_le_mul x y
  rw [one_pow, NNReal.coe_one, one_mul] at h
  exact h.trans_lt (Metric.mem_ball'.1 hy)

variable {ν T x} in
/-- A map that does not increase distances, for instance an isometry, has lower local entropy zero
at every point of the support of `ν`. -/
theorem _root_.LipschitzWith.lowerLocalEntropy_eq_zero (hT : LipschitzWith 1 T)
    (hx : x ∈ ν.support) : lowerLocalEntropy ν T x = 0 :=
  nonpos_iff_eq_zero.1 ((lowerLocalEntropy_le_upperLocalEntropy ν T x).trans_eq
    (hT.upperLocalEntropy_eq_zero hx))

section Measurable

variable {ν T} [SecondCountableTopology X] [OpensMeasurableSpace X] [SFinite ν]

/-- The information of the Bowen ball `B_n(x, ε)` is a measurable function of `x`. -/
theorem measurable_atomInformation_bowenBall (hT : Measurable T) (n : ℕ) (ε : ℝ) :
    Measurable fun x ↦ atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) := by
  have hset : MeasurableSet {p : X × X | ∀ k < n, dist (T^[k] p.1) (T^[k] p.2) < ε} := by
    simp only [ofPred_forall]
    exact .iInter fun k ↦ .iInter fun _ ↦ measurableSet_lt
      (((hT.iterate k).comp measurable_fst).dist ((hT.iterate k).comp measurable_snd))
      measurable_const
  exact measurable_atomInformation.comp (measurable_measure_prodMk_left hset)

/-- The lower local entropy is measurable. -/
theorem measurable_lowerLocalEntropy (hT : Measurable T) : Measurable (lowerLocalEntropy ν T) := by
  rw [funext (lowerLocalEntropy_eq_iSup_nat ν T)]
  exact .iSup fun m ↦ .liminf fun n ↦
    (measurable_atomInformation_bowenBall hT n _).div_const _

/-- The upper local entropy is measurable. -/
theorem measurable_upperLocalEntropy (hT : Measurable T) : Measurable (upperLocalEntropy ν T) := by
  rw [funext (upperLocalEntropy_eq_iSup_nat ν T)]
  exact .iSup fun m ↦ .limsup fun n ↦
    (measurable_atomInformation_bowenBall hT n _).div_const _

end Measurable

end TauCeti
