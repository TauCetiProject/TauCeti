/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Ruin.AdjustmentCoefficient

/-!
# The shape of the Laplace exponent and its right inverse

Let `μ` be a probability measure on `ℝ` such that `e^{-s x}` is `μ`-integrable for every `s ≥ 0`,
and which charges `(-∞, 0)`. Its Laplace exponent `ψ(s) = log ∫ e^{-s x} μ(dx)`
(`TauCeti.logLaplace`) is then convex and continuous on `[0, ∞)`, vanishes at `0`, and tends to
`+∞`. This is the shape of the Laplace exponent `ψ` of `X₁` for a spectrally positive Lévy process
`X`, where `E e^{-s X_t} = e^{t ψ(s)}`.

Such a `ψ` has a right inverse on `[0, ∞)`, its largest root

`Φ(q) = sup {s ≥ 0 | ψ(s) = q}` (`TauCeti.logLaplaceRightInv`).

For `q ≥ 0` the supremum is attained, so `ψ(Φ(q)) = q`; `Φ` is continuous and strictly increasing
on `[0, ∞)`; `ψ` is strictly increasing on `[Φ(0), ∞)`, where `Φ(ψ(s)) = s`; and `Φ(0) > 0`
exactly when `ψ` takes a negative value. For a spectrally positive Lévy process, `Φ` is the exponent
in the Laplace transform of the first passage time `T_x` below `-x`,
`E[e^{-q T_x}; T_x < ∞] = e^{-x Φ(q)}`.

Taking the largest root matters: for the process `N_t - t/2`, `N` a Poisson process of rate `1`,
`ψ(s) = s/2 + e^{-s} - 1` vanishes at `0` and at `Φ(0) ≈ 1.5936`, and `P(T_x < ∞) = e^{-x Φ(0)}`.

Convexity is Hölder's inequality (`TauCeti.convexOn_cgf`), and the growth comes from the mass below
`0`. That `ψ` cannot vanish on a nontrivial interval `[0, Φ(0)]` without becoming negative is the
strict convexity of the moment-generating function, in the form that the moment-generating function
is below `1` strictly between `0` and an adjustment coefficient
(`TauCeti.Probability.mgf_lt_one_of_mgf_eq_one`).

## Main definitions

* `TauCeti.logLaplaceRightInv μ q`: the largest root `sup {s ≥ 0 | ψ_μ(s) = q}`.

## Main results

* `TauCeti.convexOn_logLaplace`, `TauCeti.continuousOn_logLaplace`: `ψ` is convex and continuous
  on `[0, ∞)`.
* `TauCeti.tendsto_logLaplace_atTop_iff`: `ψ → ∞` iff `μ` charges `(-∞, 0)`.
* `TauCeti.logLaplace_logLaplaceRightInv`: `ψ(Φ(q)) = q` for `q ≥ 0`.
* `TauCeti.le_logLaplaceRightInv_of_logLaplace_le`: `ψ(s) ≤ q` implies `s ≤ Φ(q)`.
* `TauCeti.logLaplaceRightInv_le_iff`: `Φ(q) ≤ s ↔ Φ(0) ≤ s ∧ q ≤ ψ(s)` for `q ≥ 0`.
* `TauCeti.strictMonoOn_logLaplace`: `ψ` is strictly increasing on `[Φ(0), ∞)`.
* `TauCeti.strictMonoOn_logLaplaceRightInv`, `TauCeti.continuousOn_logLaplaceRightInv`: `Φ` is
  strictly increasing and continuous on `[0, ∞)`.
* `TauCeti.monotone_logLaplaceRightInv`, `TauCeti.logLaplaceRightInv_pos`: `Φ` is nondecreasing on
  `ℝ` and positive on `(0, ∞)`.
* `TauCeti.logLaplace_lt_of_lt_logLaplaceRightInv`: `ψ(s) < q` for `0 ≤ s < Φ(q)` and `q > 0`.
* `TauCeti.logLaplaceRightInv_logLaplace`: `Φ(ψ(s)) = s` for `s ≥ Φ(0)`.
* `TauCeti.deriv_logLaplace_logLaplaceRightInv_pos`, `TauCeti.hasDerivAt_logLaplaceRightInv`:
  `ψ'(Φ(q)) > 0` and `Φ'(q) = 1 / ψ'(Φ(q))` for `q > 0`.
* `TauCeti.logLaplaceRightInv_zero_pos_iff`: `Φ(0) > 0` iff `ψ(s) < 0` for some `s > 0`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  §8.1, pp. 231–232, and Theorem 3.12, p. 85 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, §VII.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace TauCeti

variable {μ : Measure ℝ} {q s : ℝ}

/-! ### The shape of the Laplace exponent -/

/-- The Laplace exponent is convex on `[0, ∞)` when `e^{-s x}` is `μ`-integrable for all
`s ≥ 0`. -/
theorem convexOn_logLaplace (hint : ∀ s, 0 ≤ s → Integrable (fun x ↦ Real.exp (-s * x)) μ) :
    ConvexOn ℝ (Ici 0) (logLaplace μ) := by
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have h := (convexOn_cgf (X := id) (μ := μ)).2 (x := -s) (y := -t) (hint s hs) (hint t ht) ha hb
    hab
  simp only [logLaplace_def, smul_eq_mul] at h ⊢
  rwa [neg_add, ← mul_neg, ← mul_neg]

/-- The Laplace exponent is continuous on `[0, ∞)` when `e^{-s x}` is `μ`-integrable for all
`s ≥ 0`, including at the boundary point `0`. -/
theorem continuousOn_logLaplace
    (hint : ∀ s, 0 ≤ s → Integrable (fun x ↦ Real.exp (-s * x)) μ) :
    ContinuousOn (logLaplace μ) (Ici 0) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun s _ ↦ by simp [logLaplace_def]
  intro s hs
  have hmgf : ContinuousWithinAt (fun u ↦ mgf id μ (-u)) (Ici 0) s := by
    have hc := continuousOn_mgf_Icc (X := id) (μ := μ) (a := -(s + 1)) (b := 0)
      (hint (s + 1) (by linarith [mem_Ici.1 hs])) (by simpa using hint 0 le_rfl)
    have hc' : ContinuousWithinAt (fun u ↦ mgf id μ (-u)) (Icc 0 (s + 1)) s :=
      (hc (-s) ⟨by linarith, by linarith [mem_Ici.1 hs]⟩).comp continuous_neg.continuousWithinAt
        fun u hu ↦ ⟨neg_le_neg hu.2, neg_nonpos.2 hu.1⟩
    refine hc'.mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  rw [funext (logLaplace_eq_log_mgf μ)]
  exact hmgf.log (mgf_pos' hμ.out (hint s hs)).ne'

/-- If `μ` charges `(-∞, 0)` and `e^{-s x}` is `μ`-integrable for all `s ≥ 0`, then the Laplace
exponent tends to `+∞`. -/
theorem tendsto_logLaplace_atTop
    (hint : ∀ s, 0 ≤ s → Integrable (fun x ↦ Real.exp (-s * x)) μ) (hneg : μ (Iio 0) ≠ 0) :
    Tendsto (logLaplace μ) atTop atTop := by
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0 le_rfl)
  -- Some `(-∞, -ε]` has positive mass.
  obtain ⟨ε, hε, hmass⟩ : ∃ ε : ℝ, 0 < ε ∧ μ (Iic (-ε)) ≠ 0 := by
    by_contra! h
    refine hneg (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun n : ℕ ↦
      h (1 / (n + 1)) Nat.one_div_pos_of_nat))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Iic]; linarith⟩
  have hm : 0 < μ.real (Iic (-ε)) := ENNReal.toReal_pos hmass (measure_ne_top _ _)
  -- Chernoff's bound `μ(-∞, -ε] ≤ e^{-ε s} ∫ e^{-s x} μ(dx)` gives the linear lower bound.
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (Real.log (μ.real (Iic (-ε))))
    (tendsto_id.const_mul_atTop hε))
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hchernoff : μ.real (Iic (-ε)) ≤ Real.exp (-(ε * s)) * mgf id μ (-s) := by
    convert measure_le_le_exp_mul_mgf (X := id) (μ := μ) (-ε) (neg_nonpos.2 hs) (hint s hs)
      using 3
    · ext x
      simp
    · ring
  have hlower : Real.exp (ε * s) * μ.real (Iic (-ε)) ≤ mgf id μ (-s) :=
    calc Real.exp (ε * s) * μ.real (Iic (-ε))
        ≤ Real.exp (ε * s) * (Real.exp (-(ε * s)) * mgf id μ (-s)) := by gcongr
      _ = mgf id μ (-s) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_mul]
  calc ε * id s + Real.log (μ.real (Iic (-ε)))
      = Real.log (Real.exp (ε * s) * μ.real (Iic (-ε))) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp, id]
    _ ≤ Real.log (mgf id μ (-s)) := Real.log_le_log (by positivity) hlower
    _ = logLaplace μ s := (logLaplace_eq_log_mgf μ s).symm

/-- **Growth of the Laplace exponent.** When `e^{-s x}` is `μ`-integrable for all `s ≥ 0`, the
Laplace exponent tends to `+∞` iff `μ` charges `(-∞, 0)`. Otherwise `e^{-s x} ≤ 1` `μ`-almost
everywhere and `ψ` is bounded above on `[0, ∞)`. -/
theorem tendsto_logLaplace_atTop_iff
    (hint : ∀ s, 0 ≤ s → Integrable (fun x ↦ Real.exp (-s * x)) μ) :
    Tendsto (logLaplace μ) atTop atTop ↔ μ (Iio 0) ≠ 0 := by
  refine ⟨fun h hneg ↦ ?_, tendsto_logLaplace_atTop hint⟩
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0 le_rfl)
  have hle : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact hneg
  obtain ⟨s, hlt, hs⟩ :=
    ((h.eventually_gt_atTop (μ.real univ)).and (eventually_ge_atTop 0)).exists
  rw [logLaplace_eq_log_mgf] at hlt
  refine hlt.not_ge ((Real.log_le_self mgf_nonneg).trans ?_)
  calc mgf id μ (-s) ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono_ae (hint s hs) (integrable_const 1) (hle.mono fun x hx ↦
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs) hx))
    _ = μ.real univ := by simp

/-! ### The right inverse -/

/-- The **right inverse of the Laplace exponent**, its largest root
`Φ(q) = sup {s ≥ 0 | ψ_μ(s) = q}`. The supremum of an empty or unbounded set is the junk value `0`;
for `q ≥ 0` neither occurs under the hypotheses of `TauCeti.logLaplace_logLaplaceRightInv`. -/
def logLaplaceRightInv (μ : Measure ℝ) (q : ℝ) : ℝ :=
  sSup {s | 0 ≤ s ∧ logLaplace μ s = q}

/-- Unfolding `logLaplaceRightInv`. -/
theorem logLaplaceRightInv_def (μ : Measure ℝ) (q : ℝ) :
    logLaplaceRightInv μ q = sSup {s | 0 ≤ s ∧ logLaplace μ s = q} :=
  (rfl)

/-- The right inverse of the Laplace exponent is nonnegative. -/
@[simp]
theorem logLaplaceRightInv_nonneg (μ : Measure ℝ) (q : ℝ) : 0 ≤ logLaplaceRightInv μ q :=
  Real.sSup_nonneg fun _ hs ↦ hs.1

section RightInverse

variable (hint : ∀ s, 0 ≤ s → Integrable (fun x ↦ Real.exp (-s * x)) μ) (hneg : μ (Iio 0) ≠ 0)
include hint hneg

/-- Every level `q ≥ ψ(s)` is attained by `ψ` at or after `s ≥ 0`. -/
private theorem exists_le_logLaplace_eq (hs : 0 ≤ s) (h : logLaplace μ s ≤ q) :
    ∃ t, s ≤ t ∧ logLaplace μ t = q := by
  obtain ⟨b, hqb, hsb⟩ :=
    (((tendsto_logLaplace_atTop hint hneg).eventually_ge_atTop q).and
      (eventually_ge_atTop s)).exists
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc hsb
    ((continuousOn_logLaplace hint).mono fun u hu ↦ hs.trans hu.1) ⟨h, hqb⟩
  exact ⟨t, ht.1, hqt⟩

private theorem bddAbove_setOf_logLaplace_eq :
    BddAbove {s | 0 ≤ s ∧ logLaplace μ s = q} := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_logLaplace_atTop hint hneg).eventually_gt_atTop q)
  exact ⟨b, fun s hs ↦ le_of_not_ge fun hbs ↦ (hb s hbs).ne' hs.2⟩

/-- **Largest root.** If `ψ(s) ≤ q`, then `s ≤ Φ(q)`: `ψ` exceeds `q` beyond `Φ(q)`. -/
theorem le_logLaplaceRightInv_of_logLaplace_le (h : logLaplace μ s ≤ q) :
    s ≤ logLaplaceRightInv μ q := by
  rcases lt_or_ge s 0 with hs | hs
  · exact hs.le.trans (logLaplaceRightInv_nonneg μ q)
  obtain ⟨t, hst, ht⟩ := exists_le_logLaplace_eq hint hneg hs h
  exact hst.trans (le_csSup (bddAbove_setOf_logLaplace_eq hint hneg) ⟨hs.trans hst, ht⟩)

/-- The right inverse `Φ` is nondecreasing on all of `ℝ`. Below the range of `ψ` on `[0, ∞)` it is
`0`. -/
theorem monotone_logLaplaceRightInv : Monotone (logLaplaceRightInv μ) := by
  refine fun q r hqr ↦ Real.sSup_le (fun s hs ↦ ?_) (logLaplaceRightInv_nonneg μ r)
  exact le_logLaplaceRightInv_of_logLaplace_le hint hneg (hs.2.trans_le hqr)

variable [IsProbabilityMeasure μ]

/-- **`ψ ∘ Φ = id` on `[0, ∞)`**: the supremum defining `Φ(q)` is attained. -/
theorem logLaplace_logLaplaceRightInv (hq : 0 ≤ q) :
    logLaplace μ (logLaplaceRightInv μ q) = q := by
  obtain ⟨t, ht, hqt⟩ := exists_le_logLaplace_eq hint hneg le_rfl (by simpa using hq)
  have hclosed : IsClosed {s | 0 ≤ s ∧ logLaplace μ s = q} :=
    (continuousOn_logLaplace hint).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  exact (hclosed.csSup_mem ⟨t, ht, hqt⟩ (bddAbove_setOf_logLaplace_eq hint hneg)).2

/-- The Laplace exponent is strictly increasing on `[Φ(0), ∞)`. -/
theorem strictMonoOn_logLaplace :
    StrictMonoOn (logLaplace μ) (Ici (logLaplaceRightInv μ 0)) := by
  have h0 := logLaplace_logLaplaceRightInv hint hneg le_rfl
  -- `ψ` is positive after its largest zero.
  have hpos {s : ℝ} (hs : logLaplaceRightInv μ 0 < s) : 0 < logLaplace μ s :=
    lt_of_not_ge fun h ↦ hs.not_ge (le_logLaplaceRightInv_of_logLaplace_le hint hneg h)
  intro a ha b hb hab
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha'
  · rw [h0]
    exact hpos hab
  have hΦ := logLaplaceRightInv_nonneg μ 0
  refine (convexOn_logLaplace hint).lt_right_of_left_lt hΦ (hΦ.trans (mem_Ici.1 hb))
    (by rw [openSegment_eq_Ioo (ha'.trans hab)]; exact ⟨ha', hab⟩) ?_
  rw [h0]
  exact hpos ha'

/-- **Characterization of `Φ`.** For `q ≥ 0`, `Φ(q) ≤ s` iff `Φ(0) ≤ s` and `q ≤ ψ(s)`. -/
theorem logLaplaceRightInv_le_iff (hq : 0 ≤ q) :
    logLaplaceRightInv μ q ≤ s ↔ logLaplaceRightInv μ 0 ≤ s ∧ q ≤ logLaplace μ s := by
  have hq' := logLaplace_logLaplaceRightInv hint hneg hq
  have h0q : logLaplaceRightInv μ 0 ≤ logLaplaceRightInv μ q :=
    monotone_logLaplaceRightInv hint hneg hq
  refine ⟨fun h ↦ ⟨h0q.trans h, ?_⟩, fun ⟨h0, hqs⟩ ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · rw [← hq']
    exact (strictMonoOn_logLaplace hint hneg).monotoneOn h0q (h0q.trans h) h
  · exact ((strictMonoOn_logLaplace hint hneg) h0 h0q hlt).not_ge (by rwa [hq'])

/-- **`Φ ∘ ψ = id` on `[Φ(0), ∞)`.** -/
theorem logLaplaceRightInv_logLaplace (hs : logLaplaceRightInv μ 0 ≤ s) :
    logLaplaceRightInv μ (logLaplace μ s) = s := by
  have hψ : 0 ≤ logLaplace μ s := ((logLaplaceRightInv_le_iff hint hneg le_rfl).1 hs).2
  exact le_antisymm ((logLaplaceRightInv_le_iff hint hneg hψ).2 ⟨hs, le_rfl⟩)
    (le_logLaplaceRightInv_of_logLaplace_le hint hneg le_rfl)

/-- The right inverse `Φ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_logLaplaceRightInv : StrictMonoOn (logLaplaceRightInv μ) (Ici 0) := by
  intro q hq r hr hqr
  refine (monotone_logLaplaceRightInv hint hneg hqr.le).lt_of_ne fun h ↦ hqr.ne ?_
  rw [← logLaplace_logLaplaceRightInv hint hneg hq, h, logLaplace_logLaplaceRightInv hint hneg hr]

/-- The right inverse `Φ` is positive on `(0, ∞)`. -/
theorem logLaplaceRightInv_pos (hq : 0 < q) : 0 < logLaplaceRightInv μ q :=
  (logLaplaceRightInv_nonneg μ 0).trans_lt
    (strictMonoOn_logLaplaceRightInv hint hneg self_mem_Ici hq.le hq)

/-- For `q > 0`, the Laplace exponent is below `q` on `[0, Φ(q))`: by convexity, its graph is below
the chord from `(0, 0)` to `(Φ(q), q)`. -/
theorem logLaplace_lt_of_lt_logLaplaceRightInv (hq : 0 < q) (hs : 0 ≤ s)
    (h : s < logLaplaceRightInv μ q) : logLaplace μ s < q := by
  have hΦ := logLaplaceRightInv_pos hint hneg hq
  have hlt : s / logLaplaceRightInv μ q < 1 := (div_lt_one hΦ).2 h
  have hc := (convexOn_logLaplace hint).2 (mem_Ici.2 le_rfl) (mem_Ici.2 hΦ.le)
    (sub_nonneg.2 hlt.le) (div_nonneg hs hΦ.le) (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, logLaplace_zero, div_mul_cancel₀ _ hΦ.ne',
    logLaplace_logLaplaceRightInv hint hneg hq.le] at hc
  exact hc.trans_lt (mul_lt_of_lt_one_left hq hlt)

/-- The right inverse `Φ` is continuous on `[0, ∞)`. -/
theorem continuousOn_logLaplaceRightInv : ContinuousOn (logLaplaceRightInv μ) (Ici 0) := by
  have hmono := strictMonoOn_logLaplaceRightInv hint hneg
  intro q hq
  -- From the right: every value above `Φ(q)` is `Φ(ψ(y))` with `ψ(y) ≥ q`.
  have hright : ContinuousWithinAt (logLaplaceRightInv μ) (Ici q) q :=
    (hmono.mono (Ici_subset_Ici.2 hq)).continuousWithinAt_right_of_surjOn self_mem_nhdsWithin
      fun y hy ↦ by
        have h := (logLaplaceRightInv_le_iff hint hneg hq).1 (mem_Ioi.1 hy).le
        exact ⟨logLaplace μ y, h.2, logLaplaceRightInv_logLaplace hint hneg h.1⟩
  rcases (mem_Ici.1 hq).eq_or_lt with rfl | hq0
  · exact hright
  -- From the left: every value in `[Φ(0), Φ(q))` is `Φ(ψ(y))` with `0 ≤ ψ(y) < q`.
  have hleft : ContinuousWithinAt (logLaplaceRightInv μ) (Iic q) q := by
    refine (hmono.mono Icc_subset_Ici_self).continuousWithinAt_left_of_exists_between
      (Icc_mem_nhdsLE hq0) fun b hb ↦ ?_
    have h0q := hmono le_rfl hq hq0
    have hy0 := (logLaplaceRightInv_le_iff hint hneg le_rfl).1
      (le_max_right b (logLaplaceRightInv μ 0))
    have hy : max b (logLaplaceRightInv μ 0) < logLaplaceRightInv μ q := max_lt hb h0q
    have hyq : logLaplace μ (max b (logLaplaceRightInv μ 0)) < q := lt_of_not_ge fun h ↦
      hy.not_ge ((logLaplaceRightInv_le_iff hint hneg hq).2 ⟨hy0.1, h⟩)
    refine ⟨logLaplace μ (max b (logLaplaceRightInv μ 0)), ⟨hy0.2, hyq.le⟩, ?_⟩
    rw [logLaplaceRightInv_logLaplace hint hneg hy0.1]
    exact ⟨le_max_left _ _, hy⟩
  exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt

/-- For `q > 0`, the derivative of the Laplace exponent at `Φ(q)` is positive: by convexity, it is
at least the slope `q / Φ(q)` of the chord from `(0, 0)` to `(Φ(q), q)`. -/
theorem deriv_logLaplace_logLaplaceRightInv_pos (hq : 0 < q) :
    0 < deriv (logLaplace μ) (logLaplaceRightInv μ q) := by
  have hΦ := logLaplaceRightInv_pos hint hneg hq
  have hslope := (convexOn_logLaplace hint).slope_le_deriv (mem_Ici.2 le_rfl) (mem_Ici.2 hΦ.le) hΦ
    (analyticOnNhd_logLaplace (fun s hs ↦ hint s hs.le) _ hΦ).differentiableAt
  rw [slope_def_field, logLaplace_zero, logLaplace_logLaplaceRightInv hint hneg hq.le, sub_zero,
    sub_zero] at hslope
  exact (div_pos hq hΦ).trans_le hslope

/-- **The derivative of the right inverse.** For `q > 0`, `Φ'(q) = 1 / ψ'(Φ(q))`, where the
denominator is positive by `TauCeti.deriv_logLaplace_logLaplaceRightInv_pos`. At `q = 0`
differentiability can fail: for `ψ(s) = s²` and `q ≥ 0`, `Φ(q) = √q`, whose right-hand difference
quotient at `0` tends to `+∞`. -/
theorem hasDerivAt_logLaplaceRightInv (hq : 0 < q) :
    HasDerivAt (logLaplaceRightInv μ) (deriv (logLaplace μ) (logLaplaceRightInv μ q))⁻¹ q := by
  have hΦ := logLaplaceRightInv_pos hint hneg hq
  have hψ := (analyticOnNhd_logLaplace (fun s hs ↦ hint s hs.le) _ hΦ).differentiableAt
  exact .of_local_left_inverse
    ((continuousOn_logLaplaceRightInv hint hneg).continuousAt (Ici_mem_nhds hq)) hψ.hasDerivAt
    (deriv_logLaplace_logLaplaceRightInv_pos hint hneg hq).ne'
    ((eventually_gt_nhds hq).mono fun r hr ↦ logLaplace_logLaplaceRightInv hint hneg hr.le)

/-- **Positivity of `Φ(0)`.** The largest root `Φ(0)` of `ψ` is positive iff `ψ` takes a negative
value on `(0, ∞)`: `ψ` cannot vanish on a nontrivial interval `[0, Φ(0)]`. -/
theorem logLaplaceRightInv_zero_pos_iff :
    0 < logLaplaceRightInv μ 0 ↔ ∃ s, 0 < s ∧ logLaplace μ s < 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨s, hs, hψ⟩ ↦
    hs.trans_le (le_logLaplaceRightInv_of_logLaplace_le hint hneg hψ.le)⟩
  set c := logLaplaceRightInv μ 0
  refine ⟨c / 2, half_pos hpos, ?_⟩
  -- In terms of `-x`, the rate `c` is an adjustment coefficient: `∫ e^{c (-x)} μ(dx) = 1`.
  have hnot : ¬ (-id : ℝ → ℝ) =ᵐ[μ] 0 := fun h ↦ hneg (measure_mono_null
    (fun x hx ↦ by simpa using (mem_Iio.1 hx).ne) (ae_iff.1 h))
  have hc : mgf (-id) μ c = 1 := by
    rw [mgf_neg, ← exp_cgf (X := id) (hint c (logLaplaceRightInv_nonneg μ 0)), ← logLaplace_def,
      logLaplace_logLaplaceRightInv hint hneg le_rfl, Real.exp_zero]
  have hlt := Probability.mgf_lt_one_of_mgf_eq_one hnot (half_pos hpos) (half_lt_self hpos) hc
  rw [mgf_neg] at hlt
  rw [logLaplace_eq_log_mgf, ← Real.log_one]
  exact Real.log_lt_log (mgf_pos (hint (c / 2) (half_pos hpos).le)) hlt

end RightInverse

end TauCeti
