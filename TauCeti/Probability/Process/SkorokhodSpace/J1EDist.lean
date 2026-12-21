/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope
public import TauCeti.Topology.EMetricSpace.Truncated

import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Topology.Order.Cadlag

/-!
# The Ethier–Kurtz J1 distance on càdlàg paths

Skorokhod's J1 topology on the space `D([0,∞); E)` of càdlàg paths makes two paths close when a
small deformation of time makes them uniformly close on compact time intervals. Following Ethier
and Kurtz, we measure this with

`d(x, y) = inf_λ max (γ(λ), ∫_0^∞ e^{-u} d(x, y, λ, u) du)`,

where `λ` runs over the time changes `ℝ≥0 ≃o ℝ≥0`, `γ(λ)` is the log-slope
`OrderIso.logSlope`, and

`d(x, y, λ, u) = sup_{t ≥ 0} min (1, ρ(x(t ∧ u), y(λ t ∧ u)))`

compares `x` stopped at `u` with `y` stopped at `u` and time-changed by `λ`. This distance is
defined for paths valued in any (pseudo-e)metric space `E`.

We prove that `d` is a pseudo-emetric with values in `[0, 1]`, and that `j1EDist x y = 0` forces
`x` and `y` to be at distance zero at every time: first at the continuity times of `y`, which are
dense because its jump times are countable, then everywhere by right-continuity. Hence `d` separates
paths valued in an extended metric space. On constant paths `d` is the truncated distance of the
values.

## Main declarations

* `TauCeti.Cadlag.stoppedEDist`: the truncated uniform distance `d(x, y, λ, u)` between `x` and
  the time change of `y` by `λ`, both stopped at `u`.
* `TauCeti.Cadlag.ae_continuousAt_toNNReal`: continuity at `u.toNNReal` for Lebesgue-a.e. real `u`.
* `TauCeti.Cadlag.stoppedEDist_le_of_forall_le`: a bound on `stoppedEDist` from a uniform bound
  before the stopping time, when the time-changed path does not move near it.
* `TauCeti.Cadlag.j1EDist`: the Ethier–Kurtz J1 distance.
* `TauCeti.Cadlag.j1EDist_truncatedPseudoMetricSpace`: computing the J1 distance from the
  bounded pseudometric `TauCeti.PseudoEMetricSpace.truncatedPseudoMetricSpace` gives the same
  value, so results for pseudometric state spaces transfer to extended pseudometric ones.
* `TauCeti.Cadlag.lintegral_exp_neg_mul_stoppedEDist_le`,
  `TauCeti.Cadlag.j1EDist_le_max_of_forall_stoppedEDist_le`: a bound on the integral term of
  `j1EDist`, and on `j1EDist` itself, from a bound on `stoppedEDist` at the stopping times before a
  horizon and outside a measurable set.
* `TauCeti.Cadlag.j1EDist_le_of_forall_edist_le`: if two paths are uniformly within `c` of each
  other, their J1 distance is at most `c`.
* `TauCeti.Cadlag.j1EDist_self`, `TauCeti.Cadlag.j1EDist_comm`,
  `TauCeti.Cadlag.j1EDist_triangle`, `TauCeti.Cadlag.j1EDist_le_one`: `j1EDist` is a
  pseudo-emetric bounded by `1`.
* `TauCeti.Cadlag.edist_eq_zero_of_j1EDist_eq_zero`: paths at `j1EDist` zero are at distance
  zero at every time.
* `TauCeti.Cadlag.j1EDist_eq_zero_iff`: for an extended metric space `E`, `j1EDist` separates
  paths.
* `TauCeti.Cadlag.j1EDist_const_const`: the distance between constant paths at `a` and `b` is
  `min 1 (edist a b)`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, §5, (5.1)–(5.10), pp. 116–118, and Lemma 5.1.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace Cadlag

variable {E : Type*}

/-- For Lebesgue-almost every real `u`, a càdlàg path is continuous at the nonnegative time
`u.toNNReal`. Negative times are sent to `0`, where right continuity gives full continuity. -/
theorem ae_continuousAt_toNNReal [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (x : Cadlag E) :
    ∀ᵐ u : ℝ, ContinuousAt x u.toNNReal := by
  have hbad : (((↑) : ℝ≥0 → ℝ) '' {u | ¬ContinuousAt x u}).Countable :=
    x.countable_setOf_not_continuousAt.image _
  filter_upwards [hbad.ae_notMem volume] with u hu
  by_cases hu0 : 0 ≤ u
  · by_contra hn
    exact hu ⟨u.toNNReal, hn, Real.coe_toNNReal u hu0⟩
  · rw [Real.toNNReal_of_nonpos (not_le.mp hu0).le]
    exact (x.isCadlag.isRightContinuous 0).continuousAt_of_isBot isBot_zero

section PseudoEMetric

variable [PseudoEMetricSpace E] {x y z : Cadlag E} {l m : ℝ≥0 ≃o ℝ≥0} {u : ℝ≥0}

/-- The truncated uniform distance `d(x, y, λ, u) = sup_t min (1, ρ(x(t ∧ u), y(λ t ∧ u)))` between
the path `x` stopped at `u` and the path `y` stopped at `u` and time-changed by `λ`. -/
noncomputable def stoppedEDist (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, min 1 (edist (x (min t u)) (y (min (l t) u)))

/-- Each time contributes at most `stoppedEDist` to it. -/
theorem min_one_edist_le_stoppedEDist (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) (u t : ℝ≥0) :
    min 1 (edist (x (min t u)) (y (min (l t) u))) ≤ stoppedEDist x y l u :=
  le_iSup (fun t ↦ min 1 (edist (x (min t u)) (y (min (l t) u)))) t

/-- `stoppedEDist` is at most `c` iff every time contributes at most `c`. -/
theorem stoppedEDist_le_iff {c : ℝ≥0∞} :
    stoppedEDist x y l u ≤ c ↔ ∀ t, min 1 (edist (x (min t u)) (y (min (l t) u))) ≤ c :=
  iSup_le_iff

/-- `stoppedEDist` is at most `1`. -/
theorem stoppedEDist_le_one (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
    stoppedEDist x y l u ≤ 1 :=
  stoppedEDist_le_iff.2 fun _ ↦ min_le_left _ _

/-- A path is at `stoppedEDist` zero from itself under the identity time change. -/
@[simp] theorem stoppedEDist_self_refl (x : Cadlag E) (u : ℝ≥0) :
    stoppedEDist x x (OrderIso.refl ℝ≥0) u = 0 := by
  simp [stoppedEDist]

/-- Swapping the paths and inverting the time change does not change `stoppedEDist`. -/
@[simp] theorem stoppedEDist_symm (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
    stoppedEDist y x l.symm u = stoppedEDist x y l u := by
  unfold stoppedEDist
  rw [← l.toEquiv.iSup_comp]
  simp [edist_comm]

/-- The triangle inequality for `stoppedEDist`, composing the time changes. -/
theorem stoppedEDist_trans_le (x y z : Cadlag E) (l m : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
    stoppedEDist x z (l.trans m) u ≤ stoppedEDist x y l u + stoppedEDist y z m u :=
  stoppedEDist_le_iff.2 fun t ↦ by
    rw [OrderIso.trans_apply]
    grw [edist_triangle _ (y (min (l t) u)), min_add_distrib, min_le_right,
      min_one_edist_le_stoppedEDist x y l u t, min_one_edist_le_stoppedEDist y z m u (l t)]

/-- For constant paths, `stoppedEDist` is the truncated distance of the values, whatever the time
change and the stopping time. -/
@[simp] theorem stoppedEDist_const_const (a b : E) (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
    stoppedEDist (const a) (const b) l u = min 1 (edist a b) := by
  simp [stoppedEDist]

/-- If `y` is constant between `u` and `λ u`, then `stoppedEDist x y λ u` is at most any bound on
the distances `edist (x s) (y (λ s))` at the times `s ≤ u`: stopping both paths at `u` then only
compares `x` with the time change of `y` before `u`. -/
theorem stoppedEDist_le_of_forall_le {c : ℝ≥0∞} (hy : ∀ r ∈ uIcc u (l u), y r = y u)
    (h : ∀ s ≤ u, edist (x s) (y (l s)) ≤ c) : stoppedEDist x y l u ≤ c :=
  stoppedEDist_le_iff.2 fun t ↦ by
    have hyl : y (min (l t) u) = y (l (min t u)) := by
      rcases le_total t u with htu | hut
      · rw [min_eq_left htu]
        rcases le_total (l t) u with hlt | hlt
        · rw [min_eq_left hlt]
        · rw [min_eq_right hlt, hy (l t) (mem_uIcc.2 (.inl ⟨hlt, l.monotone htu⟩))]
      · rw [min_eq_right hut, hy (l u) right_mem_uIcc]
        rcases le_total (l t) u with hlt | hlt
        · rw [min_eq_left hlt, hy (l t) (mem_uIcc.2 (.inr ⟨l.monotone hut, hlt⟩))]
        · rw [min_eq_right hlt]
    rw [hyl]
    exact (min_le_right _ _).trans (h _ (min_le_right _ _))

/-- `stoppedEDist` is a measurable function of the stopping time. -/
theorem measurable_stoppedEDist (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) :
    Measurable fun u : ℝ ↦ stoppedEDist x y l u.toNNReal := by
  have hrc (z : Cadlag E) (s : ℝ≥0) :
      IsRightContinuous (fun u : ℝ ↦ z (min s u.toNNReal)) :=
    IsRightContinuous.comp_monotone z.isCadlag.isRightContinuous
      (monotone_const.min Real.toNNReal_monotone)
      (continuous_const.min continuous_real_toNNReal).isRightContinuous
  unfold stoppedEDist
  exact measurable_iSup_of_isRightContinuous fun t ↦
    (hrc x t).continuous_comp₂ (φ := fun a b ↦ min 1 (edist a b)) (hrc y (l t))
      (continuous_const.min continuous_edist)

/-- The Ethier–Kurtz J1 distance
`inf_λ max (γ(λ), ∫_0^∞ e^{-u} d(x, y, λ, u) du)` between càdlàg paths, where `λ` runs over the
time changes of the half-line and `γ` is their log-slope. -/
noncomputable def j1EDist (x y : Cadlag E) : ℝ≥0∞ :=
  ⨅ l : ℝ≥0 ≃o ℝ≥0, max l.logSlope
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal)

/-- Unfold `j1EDist` as an infimum over time changes. -/
theorem j1EDist_def (x y : Cadlag E) :
    j1EDist x y = ⨅ l : ℝ≥0 ≃o ℝ≥0, max l.logSlope
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal) := by
  rfl

/-- The J1 distance computed from the bounded pseudometric
`PseudoEMetricSpace.truncatedPseudoMetricSpace E`, which induces the same topology on `E`, equals
the J1 distance of `E`, because `j1EDist` already truncates the state distance at `1`. Thus
results proved for pseudometric state spaces transfer to extended pseudometric ones. -/
theorem j1EDist_truncatedPseudoMetricSpace (x y : Cadlag E) :
    @j1EDist E (PseudoEMetricSpace.truncatedPseudoMetricSpace E).toPseudoEMetricSpace x y =
      j1EDist x y := by
  let tE := PseudoEMetricSpace.truncatedPseudoMetricSpace E
  have hdist (a b : E) :
      @edist E tE.toPseudoEMetricSpace.toEDist a b = min (edist a b) 1 := by
    let _ : PseudoMetricSpace E := tE
    rw [edist_dist, PseudoEMetricSpace.truncatedPseudoMetricSpace_dist,
      ENNReal.ofReal_toReal (by simp)]
  have hmin (d : ℝ≥0∞) : min 1 (min d 1) = min 1 d := by
    rw [min_comm d 1, ← min_assoc, min_self]
  have hstop (l : ℝ≥0 ≃o ℝ≥0) (u : ℝ≥0) :
      @stoppedEDist E tE.toPseudoEMetricSpace x y l u = stoppedEDist x y l u := by
    have heq (t : ℝ≥0) :
        min 1 (@edist E tE.toPseudoEMetricSpace.toEDist (x (min t u)) (y (min (l t) u))) =
          min 1 (edist (x (min t u)) (y (min (l t) u))) := by rw [hdist, hmin]
    apply le_antisymm
    · exact (@stoppedEDist_le_iff E tE.toPseudoEMetricSpace x y l u _).2 fun t ↦
        (heq t).le.trans (min_one_edist_le_stoppedEDist x y l u t)
    · exact (@stoppedEDist_le_iff E ‹PseudoEMetricSpace E› x y l u _).2 fun t ↦
        (heq t).ge.trans (@min_one_edist_le_stoppedEDist E tE.toPseudoEMetricSpace x y l u t)
  simp only [j1EDist_def, hstop]

/-- Each time change bounds `j1EDist` from above. -/
theorem j1EDist_le (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) :
    j1EDist x y ≤ max l.logSlope
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal) :=
  iInf_le _ l

/-- `j1EDist x y < c` iff some time change brings both the log-slope and the integral below
`c`. -/
theorem j1EDist_lt_iff {c : ℝ≥0∞} :
    j1EDist x y < c ↔ ∃ l : ℝ≥0 ≃o ℝ≥0, l.logSlope < c ∧
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal < c := by
  simp only [j1EDist, iInf_lt_iff, max_lt_iff]

/-- The integral term of `j1EDist` is at most `1`. -/
private theorem lintegral_exp_neg_mul_stoppedEDist_le_one (x y : Cadlag E) (l : ℝ≥0 ≃o ℝ≥0) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal ≤ 1 :=
  calc _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) :=
        lintegral_mono fun _ ↦ mul_le_of_le_one_right' (stoppedEDist_le_one x y l _)
    _ = 1 := by simpa using lintegral_Ioi_ofReal_exp_neg_mul one_pos

/-- The integral term of `j1EDist` is at most `c + volume B + exp (-T)` if `stoppedEDist` is at
most `c` at the stopping times `u ∈ (0, T]` outside a measurable set `B`. -/
theorem lintegral_exp_neg_mul_stoppedEDist_le {T : ℝ} {c : ℝ≥0∞} {B : Set ℝ}
    (hB : MeasurableSet B)
    (h : ∀ u : ℝ, 0 < u → u ≤ T → u ∉ B → stoppedEDist x y l u.toNNReal ≤ c) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal ≤
      c + volume B + ENNReal.ofReal (Real.exp (-T)) := by
  set g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-u))
  have hg : Measurable g := by fun_prop
  have hint : ∫⁻ u in Ioi (0 : ℝ), g u = 1 := by
    simpa [g] using lintegral_Ioi_ofReal_exp_neg_mul one_pos
  -- Bound the integrand by `c` away from `B`, by `1` on `B`, and by `exp (-u)` after `T`.
  calc _ ≤ ∫⁻ u in Ioi (0 : ℝ), (c * g u + B.indicator 1 u + (Ioi T).indicator g u) := by
        refine setLIntegral_mono (by fun_prop (disch := measurability)) fun u hu ↦ ?_
        have hg1 : g u ≤ 1 := ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
          (neg_nonpos.2 (le_of_lt hu)))
        by_cases huB : u ∈ B
        · calc g u * _ ≤ 1 := mul_le_one hg1 (stoppedEDist_le_one x y l _)
            _ ≤ _ := by
              rw [indicator_of_mem huB, Pi.one_apply]
              exact le_add_right (le_add_left le_rfl)
        by_cases huT : T < u
        · calc g u * _ ≤ g u := mul_le_of_le_one_right' (stoppedEDist_le_one x y l _)
            _ ≤ _ := by simp [huT]
        · calc g u * _ ≤ g u * c := mul_le_mul_right (h u hu (not_lt.1 huT) huB) _
            _ ≤ _ := by rw [mul_comm]; exact le_self_add.trans le_self_add
    _ ≤ c + volume B + ENNReal.ofReal (Real.exp (-T)) := by
        rw [lintegral_add_left (by fun_prop (disch := measurability)),
          lintegral_add_left (by fun_prop), lintegral_const_mul _ hg]
        gcongr
        · exact mul_le_of_le_one_right' hint.le
        · rw [lintegral_indicator_one hB]
          exact Measure.restrict_apply_le _ _
        · calc _ ≤ ∫⁻ u, (Ioi T).indicator g u := setLIntegral_le_lintegral _ _
            _ = ∫⁻ u in Ioi T, g u := lintegral_indicator measurableSet_Ioi _
            _ = _ := by simpa using lintegral_Ioi_ofReal_exp_mul (a := -1) (by norm_num) T

/-- `j1EDist x y` is at most `max (γ(λ)) (c + volume B + exp (-T))` if, for the time change `λ`,
`stoppedEDist x y λ u` is at most `c` at the stopping times `u ∈ (0, T]` outside a measurable set
`B`. -/
theorem j1EDist_le_max_of_forall_stoppedEDist_le {T : ℝ} {c : ℝ≥0∞} {B : Set ℝ}
    (hB : MeasurableSet B)
    (h : ∀ u : ℝ, 0 < u → u ≤ T → u ∉ B → stoppedEDist x y l u.toNNReal ≤ c) :
    j1EDist x y ≤ max l.logSlope (c + volume B + ENNReal.ofReal (Real.exp (-T))) :=
  (j1EDist_le x y l).trans (max_le_max le_rfl (lintegral_exp_neg_mul_stoppedEDist_le hB h))

/-- `j1EDist` is at most `1`. -/
theorem j1EDist_le_one (x y : Cadlag E) : j1EDist x y ≤ 1 :=
  (j1EDist_le x y (OrderIso.refl ℝ≥0)).trans <| by
    simpa using lintegral_exp_neg_mul_stoppedEDist_le_one x y (OrderIso.refl ℝ≥0)

/-- If two paths are uniformly within `c` of each other, their J1 distance is at most `c`. -/
theorem j1EDist_le_of_forall_edist_le {c : ℝ≥0∞} (h : ∀ t, edist (x t) (y t) ≤ c) :
    j1EDist x y ≤ c := by
  refine (j1EDist_le x y (OrderIso.refl ℝ≥0)).trans (max_le (by simp) ?_)
  calc
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
        stoppedEDist x y (OrderIso.refl ℝ≥0) u.toNNReal) ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * c := by
      apply lintegral_mono
      intro u
      exact mul_le_mul_right
        (stoppedEDist_le_iff.2 fun t ↦ by
          simpa only [OrderIso.refl_apply] using
            (min_le_right _ _).trans (h (min t u.toNNReal))) _
    _ = c := by
      have hnorm : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u))) = 1 := by
        simpa using TauCeti.lintegral_Ioi_ofReal_exp_neg_mul one_pos
      rw [lintegral_mul_const c (by fun_prop), hnorm, one_mul]

/-- A path is at `j1EDist` zero from itself. -/
@[simp] theorem j1EDist_self (x : Cadlag E) : j1EDist x x = 0 :=
  le_antisymm ((j1EDist_le x x (OrderIso.refl ℝ≥0)).trans_eq (by simp)) (zero_le)

/-- `j1EDist` is symmetric. -/
theorem j1EDist_comm (x y : Cadlag E) : j1EDist x y = j1EDist y x := by
  suffices h : ∀ x y : Cadlag E, j1EDist y x ≤ j1EDist x y from le_antisymm (h y x) (h x y)
  intro x y
  refine le_iInf fun l ↦ (j1EDist_le y x l.symm).trans_eq ?_
  simp_rw [OrderIso.logSlope_symm, stoppedEDist_symm]

/-- The triangle inequality for `j1EDist`. -/
theorem j1EDist_triangle (x y z : Cadlag E) : j1EDist x z ≤ j1EDist x y + j1EDist y z := by
  refine ENNReal.le_iInf_add_iInf fun l m ↦ (j1EDist_le x z (l.trans m)).trans <|
    max_le ((OrderIso.logSlope_trans_le l m).trans (add_le_add (le_max_left _ _)
      (le_max_left _ _))) ?_
  calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x z (l.trans m) u.toNNReal
      ≤ ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal +
          ENNReal.ofReal (Real.exp (-u)) * stoppedEDist y z m u.toNNReal) :=
        lintegral_mono fun u ↦ by
          rw [← mul_add]
          exact mul_le_mul_right (stoppedEDist_trans_le x y z l m _) _
    _ = _ := lintegral_add_left
        ((by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u))).mul
          (measurable_stoppedEDist x y l)) _
    _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- The J1 distance between the constant paths at `a` and `b` is `min 1 (edist a b)`. -/
@[simp] theorem j1EDist_const_const (a b : E) :
    j1EDist (const a) (const b) = min 1 (edist a b) := by
  have hint : ∀ l : ℝ≥0 ≃o ℝ≥0, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
      stoppedEDist (const a) (const b) l u.toNNReal = min 1 (edist a b) := fun l ↦ by
    simp only [stoppedEDist_const_const]
    rw [lintegral_mul_const _ (by fun_prop)]
    simpa using congrArg (· * min 1 (edist a b)) (lintegral_Ioi_ofReal_exp_neg_mul one_pos)
  refine le_antisymm ((j1EDist_le _ _ (OrderIso.refl ℝ≥0)).trans_eq ?_)
    (le_iInf fun l ↦ (hint l).symm.trans_le (le_max_right _ _))
  rw [OrderIso.logSlope_refl, hint, max_eq_right (zero_le)]

/-- If the integral term of `j1EDist` is small, then `stoppedEDist` is small at some stopping
time of a given unit interval `(a, a + 1)`, `a ≥ 0`. -/
private theorem exists_mem_Ioo_stoppedEDist_lt {a : ℝ} (ha : 0 ≤ a) {η : ℝ≥0∞}
    (h : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal <
      ENNReal.ofReal (Real.exp (-(a + 1))) * η) :
    ∃ u ∈ Ioo a (a + 1), stoppedEDist x y l u.toNNReal < η := by
  by_contra! hη
  refine h.not_ge ?_
  calc ENNReal.ofReal (Real.exp (-(a + 1))) * η
      = ∫⁻ _ in Ioo a (a + 1), ENNReal.ofReal (Real.exp (-(a + 1))) * η := by
        rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ u in Ioo a (a + 1), ENNReal.ofReal (Real.exp (-u)) * stoppedEDist x y l u.toNNReal :=
        setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul'
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hu.2.le))) (hη u hu)
    _ ≤ _ := lintegral_mono_set fun u hu ↦ mem_Ioi.2 (ha.trans_lt hu.1)

/-- If `j1EDist x y = 0`, then `x` and `y` are at distance zero at every time at which `y` is
continuous. -/
private theorem edist_eq_zero_of_j1EDist_eq_zero_of_continuousAt (h : j1EDist x y = 0) {s : ℝ≥0}
    (hy : ContinuousAt y s) : edist (x s) (y s) = 0 := by
  refine le_antisymm (le_of_forall_gt fun ε hε ↦ ?_) (zero_le)
  -- Times near `s` and before `s + 1` are mapped by `y` near `y s`.
  have hU : {r : ℝ≥0 | edist (y r) (y s) < ε / 2 ∧ r < s + 1} ∈ 𝓝 s :=
    Filter.mem_of_superset (Filter.inter_mem
      (hy.preimage_mem_nhds (Metric.eball_mem_nhds _ (ENNReal.half_pos hε.ne')))
      (Iio_mem_nhds (lt_add_one s))) fun _ hr ↦ ⟨Metric.mem_eball.1 hr.1, hr.2⟩
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem s hU
  -- A time change of small log-slope and small integral term exists.
  set η : ℝ≥0∞ := min 1 (ε / 2)
  have hη : 0 < η := lt_min one_pos (ENNReal.half_pos hε.ne')
  have hK : 0 < min c (ENNReal.ofReal (Real.exp (-((s : ℝ) + 1 + 1))) * η) :=
    lt_min hc (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hη.ne')
  obtain ⟨l, hlc, hlint⟩ := j1EDist_lt_iff.1 (h.trans_lt hK)
  obtain ⟨hyl, hls⟩ := hcU l (hlc.trans_le (min_le_left _ _))
  -- At some stopping time `u > s + 1`, the stopped paths are uniformly `η`-close.
  obtain ⟨u, hu, hηu⟩ := exists_mem_Ioo_stoppedEDist_lt (by positivity)
    (hlint.trans_le (min_le_right _ _))
  have hsu : s ≤ u.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (by linarith [s.coe_nonneg, hu.1])).2 (by linarith [hu.1])
  have hlsu : l s ≤ u.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (by linarith [s.coe_nonneg, hu.1])).2
      (by linarith [NNReal.coe_lt_coe.2 hls, hu.1, NNReal.coe_add s 1, NNReal.coe_one])
  have hxy : min 1 (edist (x s) (y (l s))) < η := by
    simpa [min_eq_left hsu, min_eq_left hlsu] using
      (min_one_edist_le_stoppedEDist x y l u.toNNReal s).trans_lt hηu
  have hxy' : edist (x s) (y (l s)) < ε / 2 := (min_lt_min_right_iff.1 hxy).1
  calc edist (x s) (y s) ≤ edist (x s) (y (l s)) + edist (y (l s)) (y s) := edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hxy' hyl
    _ = ε := ENNReal.add_halves ε

/-- If `j1EDist x y = 0`, then `x` and `y` are at distance zero at every time. -/
theorem edist_eq_zero_of_j1EDist_eq_zero (h : j1EDist x y = 0) (t : ℝ≥0) :
    edist (x t) (y t) = 0 := by
  -- The distance `r ↦ edist (x r) (y r)` is right-continuous and vanishes at the continuity times
  -- of `y`, which are dense.
  have hcont : ContinuousWithinAt (fun r ↦ edist (x r) (y r)) (Ioi t) t :=
    continuous_edist.continuousAt.comp_continuousWithinAt
      ((x.isCadlag.isRightContinuous t).prodMk_nhds (y.isCadlag.isRightContinuous t))
  by_contra hne
  obtain ⟨b, htb, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1
    (hcont.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (pos_iff_ne_zero.2 hne)))
  obtain ⟨r, hr, hrtb⟩ := y.dense_setOf_continuousAt.exists_between htb
  exact (hb hrtb).ne' (edist_eq_zero_of_j1EDist_eq_zero_of_continuousAt h hr)

end PseudoEMetric

/-- For paths valued in an extended metric space, `j1EDist` separates points. -/
@[simp] theorem j1EDist_eq_zero_iff [EMetricSpace E] {x y : Cadlag E} : j1EDist x y = 0 ↔ x = y :=
  ⟨fun h ↦ ext fun t ↦ edist_eq_zero.1 (edist_eq_zero_of_j1EDist_eq_zero h t),
    fun h ↦ h ▸ j1EDist_self x⟩

end Cadlag

end TauCeti
