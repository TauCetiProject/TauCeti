/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Renewal.Excess.LastRenewal
import TauCeti.Probability.Renewal.StrongRenewal
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The local arcsine law

Consider a renewal process whose gaps have a tail `F((x, ∞))` that is regularly varying with index
`-α`, `1/2 < α < 1`, and greatest lattice span `h`. The last renewal `G` at or before a time `n h`
is then a multiple of `h`. By the generalized arcsine law, `G / (n h)` converges in distribution to
the Beta law `B(α, 1 - α)`. This file proves the local form of this limit:

`n P(G = k h) - sin(πα)/π (k / n) ^ (α - 1) (1 - k / n) ^ (-α) → 0`

uniformly over the integers `k` with `ε n ≤ k ≤ (1 - ε) n`, for every `ε > 0`.

The decomposition at the last renewal, `P(G = k h) = U({k h}) F(((n - k) h, ∞))` with `U` the
renewal measure, reduces this to the strong renewal theorem for `U({k h})` and to the uniform
convergence theorem for the regularly varying tail. The reduction does not use `α > 1/2`: it applies
to any index `α` and any `h` for which `n U({n h}) F((n h, ∞))` converges.

## Main results

* `TauCeti.Probability.eventually_abs_mul_measureReal_lastRenewal_eq_sub_le_of_tendsto`: if
  `n U({n h}) F((n h, ∞)) → s`, then the local limit holds with `s` in place of `sin(πα)/π`.
* `TauCeti.Probability.eventually_abs_mul_measureReal_lastRenewal_eq_sub_le`: the local arcsine law.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, for the strong renewal theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Real

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {α : ℝ} {h : ℝ≥0}

/-- The point masses of the last renewal at lattice times, written through the quantities that
converge: the normalized renewal mass at `k h`, and a ratio of tails. -/
private theorem mul_renewalMeasure_real_mul_eq (F : Measure ℝ≥0) {n k : ℕ} (hk : 0 < k)
    (hkn : k ≤ n) (hF : tailFn F (k * h) ≠ 0) :
    n * (F.renewalMeasure.real {(k : ℝ≥0) * h} * F.real (Ioi (n * h - k * h))) =
      n / k * (k * F.renewalMeasure.real {(k : ℝ≥0) * h} * tailFn F (k * h) *
        (tailFn F (k * h * ((n - k) / k)) / tailFn F (k * h))) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have harg : ((n * h - k * h : ℝ≥0) : ℝ) = k * h * ((n - k) / k) := by
    rw [NNReal.coe_sub (by gcongr)]
    push_cast
    field_simp
  rw [← tailFn_coe, harg]
  field_simp

/-- The density of the generalized arcsine law at `k / n`. -/
private theorem div_rpow_mul_one_sub_div_rpow {n k : ℝ} (hk : 0 < k) (hkn : k < n) :
    (k / n) ^ (α - 1) * (1 - k / n) ^ (-α) = n / k * ((n - k) / k) ^ (-α) := by
  have hn := hk.trans hkn
  have hsub := sub_pos.2 hkn
  rw [one_sub_div hn.ne', Real.rpow_sub_one (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.div_rpow hk.le hn.le, Real.div_rpow hsub.le hn.le,
    Real.div_rpow hsub.le hk.le]
  field_simp

/-- On the central range `ε n ≤ k ≤ (1 - ε) n` the ratio `(n - k) / k` is bounded. -/
private theorem central_bounds {ε n k : ℝ} (hε : 0 < ε) (hn : 0 < n) (h1 : ε * n ≤ k)
    (h2 : k ≤ (1 - ε) * n) :
    0 < k ∧ k < n ∧ (n - k) / k ∈ Icc ε ε⁻¹ := by
  have hk : 0 < k := (mul_pos hε hn).trans_le h1
  have hkn : k < n := by nlinarith
  have hnk : n / k ≤ ε⁻¹ := by
    rw [div_le_iff₀ hk, inv_mul_eq_div, le_div_iff₀ hε]
    linarith
  refine ⟨hk, hkn, ⟨(le_div_iff₀ hk).2 (by nlinarith), le_trans ?_ hnk⟩⟩
  gcongr
  linarith

/-- The uniform limit behind the local arcsine law, for a sequence `u k → s` and a regularly varying
function `G`: the convergence `G(k h (n - k) / k) / G(k h) → ((n - k) / k) ^ (-α)` is uniform over
the central range. -/
private theorem eventually_abs_mul_ratio_sub_le {G : ℝ → ℝ} (hG : IsRegularlyVarying (-α) G)
    (hGm : Measurable G) {u : ℕ → ℝ} {s : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hh : 0 < h) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * n ≤ k → k ≤ (1 - ε) * n →
      |n / k * (u k * (G (k * h * ((n - k) / k)) / G (k * h))) -
        s * (n / k * ((n - k) / k : ℝ) ^ (-α))| ≤ η := by
  have hunif := isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous
    (P := fun p : ℝ × ℝ × ℝ ↦ (1 + p.1) * (p.2.1 * p.2.2)) (by fun_prop)
    (continuousOn_const.prodMk (continuousOn_id.rpow_const fun x hx ↦ .inl (hε.trans_le hx.1).ne'))
    ((hu.tendstoUniformlyOn_const (Icc ε ε⁻¹)).prodMk_same
      ((hG.tendstoUniformlyOn hGm hε).comp_tendsto
        (tendsto_natCast_atTop_atTop.atTop_mul_const (NNReal.coe_pos.2 hh))))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif η hη)
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop
    hε).eventually_ge_atTop (K : ℝ)] with n hn hKn k h1 h2
  obtain ⟨hk, -, hmem⟩ := central_bounds hε (Nat.cast_pos.2 hn) h1 h2
  have hbound := (hK k (Nat.cast_le.1 (hKn.trans h1)) _ hmem).le
  have hnk : 1 + (n - k) / k = (n / k : ℝ) := by
    field_simp
    ring
  rw [dist_comm, Real.dist_eq] at hbound
  simpa only [Function.comp_apply, id, hnk, mul_left_comm s] using hbound

/-- The normalized renewal masses at the points `n h` can converge only if `h > 0`: for `h = 0` they
are `n` times a positive constant. -/
private theorem pos_of_tendsto_mul_renewalMeasure_real_singleton_mul_tailFn {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hF : IsRegularlyVarying (-α) (tailFn F)) {s : ℝ}
    (hU : Tendsto (fun n : ℕ ↦ n * F.renewalMeasure.real {(n : ℝ≥0) * h} * tailFn F (n * h)) atTop
      (𝓝 s)) : 0 < h := by
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have := F.isLocallyFiniteMeasure_renewalMeasure hF.measure_singleton_zero_lt_one
  have hmass : 0 < F.renewalMeasure.real {0} := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_singleton_lt_top (a := 0)).ne
    refine lt_of_lt_of_le ?_ (F.convolutionPower_le_renewalMeasure 0 {0})
    simp [Measure.convolutionPower_zero]
  simp only [h0, NNReal.coe_zero, mul_zero, mul_assoc] at hU
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
    (mul_pos hmass (hF.pos_of_antitone (antitone_tailFn F) 0))) s hU

/-- **The local limit of the last renewal, from the renewal masses.** For independent nonnegative
increments whose common law `F` has a regularly varying tail of index `-α`, let `U` be the renewal
measure and let `G` be the last renewal at or before `n h`. If
`n U({n h}) F((n h, ∞)) → s`, then

`n P(G = k h) - s (k / n) ^ (α - 1) (1 - k / n) ^ (-α) → 0`

as `n → ∞`, uniformly over the integers `k` with `ε n ≤ k ≤ (1 - ε) n`, for every `ε > 0`. -/
theorem eventually_abs_mul_measureReal_lastRenewal_eq_sub_le_of_tendsto (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {s : ℝ}
    (hU : Tendsto (fun n : ℕ ↦ n * (P.map (T 0)).renewalMeasure.real {(n : ℝ≥0) * h} *
      tailFn (P.map (T 0)) (n * h)) atTop (𝓝 s)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * n ≤ k → k ≤ (1 - ε) * n →
      |n * P.real {ω | arrival T (renewalCountNat T (n * h) ω) ω = k * h} -
        s * ((k / n : ℝ) ^ (α - 1) * (1 - k / n) ^ (-α))| ≤ η := by
  have := hindep.isProbabilityMeasure
  have hT := (hid 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hT).2 ‹_›
  have hzero := hF.measure_singleton_zero_lt_one
  rw [Measure.map_apply_of_aemeasurable hT (measurableSet_singleton 0)] at hzero
  have hh := pos_of_tendsto_mul_renewalMeasure_real_singleton_mul_tailFn hF hU
  filter_upwards [eventually_gt_atTop 0,
    eventually_abs_mul_ratio_sub_le hF (measurable_tailFn _) hU hh hε hη] with n hn hbound k h1 h2
  obtain ⟨hk, hkn, -⟩ := central_bounds hε (Nat.cast_pos.2 hn) h1 h2
  have hkn' : k ≤ n := Nat.cast_le.1 hkn.le
  rw [measureReal_lastRenewal_eq hindep hid hzero (by gcongr), mul_renewalMeasure_real_mul_eq _
    (Nat.cast_pos.1 hk) hkn' (hF.pos_of_antitone (antitone_tailFn _) _).ne',
    div_rpow_mul_one_sub_div_rpow hk hkn]
  exact hbound k h1 h2

/-- **The local arcsine law.** For independent nonnegative increments whose common law has a
regularly varying tail of index `-α`, `1/2 < α < 1`, and greatest lattice span `h`, let `G` be the
last renewal at or before `n h`. Then

`n P(G = k h) - sin(πα)/π (k / n) ^ (α - 1) (1 - k / n) ^ (-α) → 0`

as `n → ∞`, uniformly over the integers `k` with `ε n ≤ k ≤ (1 - ε) n`, for every `ε > 0`. -/
theorem eventually_abs_mul_measureReal_lastRenewal_eq_sub_le (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo (1 / 2) 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0))))
    (hh : IsGreatest {b | (P.map (T 0)).IsLatticeSpan b} h) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * n ≤ k → k ≤ (1 - ε) * n →
      |n * P.real {ω | arrival T (renewalCountNat T (n * h) ω) ω = k * h} -
        Real.sin (π * α) / π * ((k / n : ℝ) ^ (α - 1) * (1 - k / n) ^ (-α))| ≤ η := by
  have := hindep.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).2 ‹_›
  exact eventually_abs_mul_measureReal_lastRenewal_eq_sub_le_of_tendsto hindep hid hF
    (Measure.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn _ hα hF hh) hε hη

end TauCeti.Probability
