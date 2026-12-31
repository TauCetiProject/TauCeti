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
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Renewal.Excess.LastRenewal
import TauCeti.Probability.Renewal.StrongRenewal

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
convergence theorem for the regularly varying tail.

## Main results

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

/-- On the central range `ε n ≤ k ≤ (1 - ε) n` the ratios `(n - k) / k` and `n / k` are bounded. -/
private theorem central_bounds {ε n k : ℝ} (hε : 0 < ε) (hn : 0 < n) (h1 : ε * n ≤ k)
    (h2 : k ≤ (1 - ε) * n) :
    0 < k ∧ k < n ∧ (n - k) / k ∈ Icc ε ε⁻¹ ∧ n / k ≤ ε⁻¹ := by
  have hk : 0 < k := (mul_pos hε hn).trans_le h1
  have hkn : k < n := by nlinarith
  have hnk : n / k ≤ ε⁻¹ := by
    rw [div_le_iff₀ hk, inv_mul_eq_div, le_div_iff₀ hε]
    linarith
  refine ⟨hk, hkn, ⟨(le_div_iff₀ hk).2 (by nlinarith), le_trans ?_ hnk⟩, hnk⟩
  gcongr
  linarith

/-- The uniform limit behind the local arcsine law, for a sequence `u k → s` and a regularly varying
function `G`: the convergence `G(k h (n - k) / k) / G(k h) → ((n - k) / k) ^ (-α)` is uniform over
the central range. -/
private theorem eventually_abs_mul_ratio_sub_le {G : ℝ → ℝ} (hG : IsRegularlyVarying (-α) G)
    (hGm : Measurable G) (hα : 0 ≤ α) {u : ℕ → ℝ} {s : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hh : 0 < h) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ε * n ≤ k → k ≤ (1 - ε) * n →
      |n / k * (u k * (G (k * h * ((n - k) / k)) / G (k * h))) -
        s * (n / k * ((n - k) / k : ℝ) ^ (-α))| ≤ η := by
  -- For `γ` small, an error `γ` in both limits gives an error at most `η` in the product.
  have hγ : Tendsto (fun γ : ℝ ↦ ε⁻¹ * ((|s| + γ) * γ + γ * ε ^ (-α))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun γ : ℝ ↦ ε⁻¹ * ((|s| + γ) * γ + γ * ε ^ (-α)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨γ, hγη, (hγ0 : 0 < γ)⟩ := ((hγ.eventually_le_const hη).and self_mem_nhdsWithin).exists
  have hev := (Metric.tendsto_nhds.1 hu γ hγ0).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (NNReal.coe_pos.2 hh)).eventually
      (Metric.tendstoUniformlyOn_iff.1 (hG.tendstoUniformlyOn (b := ε⁻¹) hGm hε) γ hγ0))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop
    hε).eventually_ge_atTop (K : ℝ)] with n hn hKn k h1 h2
  obtain ⟨hk, -, hmem, hnk⟩ := central_bounds hε (Nat.cast_pos.2 hn) h1 h2
  obtain ⟨huk, hrk⟩ := hK k (Nat.cast_le.1 (hKn.trans h1))
  specialize hrk _ hmem
  rw [Real.dist_eq] at huk
  rw [dist_comm, Real.dist_eq] at hrk
  have hρ : |((n - k) / k : ℝ) ^ (-α)| ≤ ε ^ (-α) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hε.le.trans hmem.1) _)]
    exact Real.rpow_le_rpow_of_nonpos hε hmem.1 (by linarith)
  have huk' : |u k| ≤ |s| + γ := by linarith [abs_sub_abs_le_abs_sub (u k) s]
  set r := G (k * h * ((n - k) / k)) / G (k * h)
  set ρ := ((n - k) / k : ℝ) ^ (-α)
  calc
    _ = |(n : ℝ) / k| * |u k * (r - ρ) + (u k - s) * ρ| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ ε⁻¹ * ((|s| + γ) * γ + γ * ε ^ (-α)) := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / k)]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    _ ≤ η := hγη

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
  have hT := (hid 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hT).2 ‹_›
  have hzero := hF.measure_singleton_zero_lt_one
  rw [Measure.map_apply_of_aemeasurable hT (measurableSet_singleton 0)] at hzero
  filter_upwards [eventually_gt_atTop 0, eventually_abs_mul_ratio_sub_le hF (measurable_tailFn _)
    (one_half_pos.trans hα.1).le (Measure.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn _ hα
      hF hh) hh.1.pos hε hη] with n hn hbound k h1 h2
  obtain ⟨hk, hkn, -⟩ := central_bounds hε (Nat.cast_pos.2 hn) h1 h2
  have hkn' : k ≤ n := Nat.cast_le.1 hkn.le
  rw [measureReal_lastRenewal_eq hindep hid hzero (by gcongr), mul_renewalMeasure_real_mul_eq _
    (Nat.cast_pos.1 hk) hkn' (hF.pos_of_antitone (antitone_tailFn _) _).ne',
    div_rpow_mul_one_sub_div_rpow hk hkn]
  exact hbound k h1 h2

end TauCeti.Probability
