/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Moment comparison for tails that cross once

Let `u` and `v` be nonnegative functions on two measure spaces, and write
`F t = μ {u > t}` and `G t = ν {v > t}` for their tails. Suppose that the tails cross at most
once, from `F` above `G` to `F` below `G`: once `F s < G s` at some `s > 0`, also `F t ≤ G t` for
every `t ≥ s`. If the `q`-th moment of `v` is at most the (finite) `q`-th moment of `u`, then the
same holds for every smaller positive moment:

`∫⁻ v ^ p ∂ν ≤ ∫⁻ u ^ p ∂μ` for `0 < p ≤ q`.

By the layer-cake formula both moments are integrals of the tails against `t ^ (r - 1)`. Below the
crossing point `t₀` the tail `F` carries the excess `F - G`, above it `G` carries `G - F`, and at
`r = q` the second excess integral is at most the first. Passing from `r = q` to `r = p` multiplies
the weight by `t ^ (p - q)`, which is at least `t₀ ^ (p - q)` below `t₀` and at most `t₀ ^ (p - q)`
above it; so the comparison of the two excesses survives.

This is the integration step by which Latała and Oleszkiewicz turn a comparison of norm tails with
a scaled one-dimensional law into a sharp moment comparison: choose the scale that matches the
`q`-th moments, and the single crossing of the tails transfers the comparison to every smaller
moment. `TauCeti.eLpNorm_mul_eLpNorm_le_of_single_crossing` states this form: if the tails of `‖f‖`
cross every scaled tail `t ↦ ν {c ‖g‖ > t}` at most once, then
`‖g‖_p ‖f‖_q ≤ ‖g‖_q ‖f‖_p`. For a standard real Gaussian `g` the ratio `‖g‖_q / ‖g‖_p` is that of
a sum with a single Gaussian coefficient, so no moment comparison of Gaussian sums can improve it
(`TauCeti.MomentBound.eLpNorm_id_le`).

## Main results

* `TauCeti.lintegral_rpow_le_lintegral_rpow_of_single_crossing`: the comparison of lower
  integrals of powers of `ℝ≥0∞`-valued functions.
* `TauCeti.eLpNorm_le_eLpNorm_of_single_crossing`: the same for `eLpNorm` of normed-group-valued
  functions.
* `TauCeti.eLpNorm_mul_eLpNorm_le_of_single_crossing`: the moment ratio bound against a family of
  scaled reference functions.

## References

* S. Karlin and A. Novikoff, *Generalized convex inequalities*, Pacific J. Math. **13** (1963),
  1251–1279.
* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. **27** (1999), 1922–1938, the proof of Corollary 3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Lowering the exponent keeps an excess comparison across `t₀ ≥ 0`: for measurable
`A, B : ℝ → ℝ≥0∞` and `p ≤ q`, if the integral of `A` over `(t₀, ∞)` against `t ^ (q - 1)` is at
most that of `B` over `(0, t₀)`, then the same holds against `t ^ (p - 1)`. The ratio
`t ^ (p - q)` of the two weights is at most `t₀ ^ (p - q)` above `t₀` and at least it below. -/
private theorem setLIntegral_Ioi_mul_rpow_le_of_exponent_le {A B : ℝ → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) {p q t₀ : ℝ} (hpq : p ≤ q) (ht₀ : 0 ≤ t₀)
    (hq : ∫⁻ t in Ioi t₀, A t * .ofReal (t ^ (q - 1)) ≤
      ∫⁻ t in Ioo 0 t₀, B t * .ofReal (t ^ (q - 1))) :
    ∫⁻ t in Ioi t₀, A t * .ofReal (t ^ (p - 1)) ≤
      ∫⁻ t in Ioo 0 t₀, B t * .ofReal (t ^ (p - 1)) := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · -- For `t₀ = 0` the right sides vanish, so `A = 0` almost everywhere on `(0, ∞)`.
    simp only [Ioo_self, Measure.restrict_empty, lintegral_zero_measure, nonpos_iff_eq_zero]
      at hq ⊢
    have h0 := (setLIntegral_eq_zero_iff measurableSet_Ioi
      (by fun_prop : Measurable fun t ↦ A t * ENNReal.ofReal (t ^ (q - 1)))).1 hq
    refine (setLIntegral_eq_zero_iff measurableSet_Ioi
      (by fun_prop : Measurable fun t ↦ A t * ENNReal.ofReal (t ^ (p - 1)))).2 ?_
    filter_upwards [h0] with t ht ht₀
    rcases mul_eq_zero.1 (ht ht₀) with h | h
    · rw [h, zero_mul]
    · exact absurd h (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht₀ _)).ne'
  have hweight {t : ℝ} (ht : 0 < t) :
      ENNReal.ofReal (t ^ (p - 1)) = .ofReal (t ^ (p - q)) * .ofReal (t ^ (q - 1)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, sub_add_sub_cancel]
  calc ∫⁻ t in Ioi t₀, A t * .ofReal (t ^ (p - 1))
      ≤ ∫⁻ t in Ioi t₀, .ofReal (t₀ ^ (p - q)) * (A t * .ofReal (t ^ (q - 1))) := by
        refine setLIntegral_mono (by fun_prop) fun t (ht : t₀ < t) ↦ ?_
        rw [mul_left_comm, hweight (ht₀.trans ht)]
        gcongr _ * (ENNReal.ofReal ?_ * _)
        exact Real.rpow_le_rpow_of_nonpos ht₀ ht.le (sub_nonpos.2 hpq)
    _ = .ofReal (t₀ ^ (p - q)) * ∫⁻ t in Ioi t₀, A t * .ofReal (t ^ (q - 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ .ofReal (t₀ ^ (p - q)) * ∫⁻ t in Ioo 0 t₀, B t * .ofReal (t ^ (q - 1)) := by gcongr
    _ = ∫⁻ t in Ioo 0 t₀, .ofReal (t₀ ^ (p - q)) * (B t * .ofReal (t ^ (q - 1))) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Ioo 0 t₀, B t * .ofReal (t ^ (p - 1)) := by
        refine setLIntegral_mono (by fun_prop) fun t ht ↦ ?_
        rw [mul_left_comm, hweight ht.1]
        gcongr _ * (ENNReal.ofReal ?_ * _)
        exact Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le (sub_nonpos.2 hpq)

/-- Two measurable functions on `(0, ∞)` that cross once at `t₀ ≥ 0`, with `G ≤ F` on `(0, t₀)`
and `F ≤ G` on `(t₀, ∞)`: if the integral of `G` against `t ^ (q - 1)` is at most the finite
integral of `F`, then the same holds against `t ^ (p - 1)` for every `p ≤ q`. -/
private theorem setLIntegral_mul_rpow_le_of_crossing {F G : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) {p q t₀ : ℝ} (hpq : p ≤ q) (ht₀ : 0 ≤ t₀)
    (hlo : ∀ t ∈ Ioo 0 t₀, G t ≤ F t) (hhi : ∀ t, t₀ < t → F t ≤ G t)
    (hq : ∫⁻ t in Ioi 0, G t * .ofReal (t ^ (q - 1)) ≤
      ∫⁻ t in Ioi 0, F t * .ofReal (t ^ (q - 1)))
    (hfin : ∫⁻ t in Ioi 0, F t * .ofReal (t ^ (q - 1)) ≠ ∞) :
    ∫⁻ t in Ioi 0, G t * .ofReal (t ^ (p - 1)) ≤ ∫⁻ t in Ioi 0, F t * .ofReal (t ^ (p - 1)) := by
  -- Split `(0, ∞)` at the crossing point; the point `t₀` itself is null.
  have hsplit (T : ℝ → ℝ≥0∞) :
      ∫⁻ t in Ioi 0, T t = (∫⁻ t in Ioo 0 t₀, T t) + ∫⁻ t in Ioi t₀, T t := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl), Ioc_union_Ioi_eq_Ioi ht₀]
  -- Above `t₀` the integrand of `G` is that of `F` plus the excess `G - F`, below it conversely.
  have hhi_eq (r : ℝ) : ∫⁻ t in Ioi t₀, G t * .ofReal (t ^ (r - 1)) =
      (∫⁻ t in Ioi t₀, F t * .ofReal (t ^ (r - 1))) +
        ∫⁻ t in Ioi t₀, (G t - F t) * .ofReal (t ^ (r - 1)) := by
    rw [← lintegral_add_left (by fun_prop : Measurable fun t ↦ F t * .ofReal (t ^ (r - 1)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← add_mul, add_tsub_cancel_of_le (hhi t ht)]
  have hlo_eq (r : ℝ) : ∫⁻ t in Ioo 0 t₀, F t * .ofReal (t ^ (r - 1)) =
      (∫⁻ t in Ioo 0 t₀, G t * .ofReal (t ^ (r - 1))) +
        ∫⁻ t in Ioo 0 t₀, (F t - G t) * .ofReal (t ^ (r - 1)) := by
    rw [← lintegral_add_left (by fun_prop : Measurable fun t ↦ G t * .ofReal (t ^ (r - 1)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← add_mul, add_tsub_cancel_of_le (hlo t ht)]
  -- After the splitting, both comparisons are comparisons of the two excesses.
  have harr {a b X Y : ℝ≥0∞} : a + (b + X) ≤ a + Y + b ↔ a + b + X ≤ a + b + Y := by
    rw [add_right_comm a Y b, ← add_assoc]
  rw [hsplit, hsplit, hhi_eq, hlo_eq, harr] at hq
  rw [hsplit, hlo_eq, add_right_comm] at hfin
  rw [hsplit, hsplit, hhi_eq, hlo_eq, harr]
  gcongr _ + ?_
  exact setLIntegral_Ioi_mul_rpow_le_of_exponent_le (by fun_prop) (by fun_prop) hpq ht₀
    ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hfin le_self_add)).1 hq)

/-- **Moment comparison for tails that cross once.** Let `u` and `v` be `ℝ≥0∞`-valued functions
whose tails `F t = μ {u > t}` and `G t = ν {v > t}` cross at most once, from above: whenever
`F s < G s` for some `s > 0`, also `F t ≤ G t` for all `t ≥ s`. If the `q`-th moment of `v` is
at most the finite `q`-th moment of `u`, then the same holds for every `p`-th moment with
`0 < p ≤ q`. -/
theorem lintegral_rpow_le_lintegral_rpow_of_single_crossing {μ : Measure α} {ν : Measure β}
    {u : α → ℝ≥0∞} {v : β → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v ν) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : ∫⁻ y, v y ^ q ∂ν ≤ ∫⁻ x, u x ^ q ∂μ)
    (hfin : ∫⁻ x, u x ^ q ∂μ ≠ ∞)
    (hcross : ∀ s t : ℝ, 0 < s → s ≤ t →
      μ {x | ENNReal.ofReal s < u x} < ν {y | ENNReal.ofReal s < v y} →
        μ {x | ENNReal.ofReal t < u x} ≤ ν {y | ENNReal.ofReal t < v y}) :
    ∫⁻ y, v y ^ p ∂ν ≤ ∫⁻ x, u x ^ p ∂μ := by
  have hq₀ : 0 < q := hp.trans_le hpq
  have hF : Antitone fun t : ℝ ↦ μ {x | ENNReal.ofReal t < u x} :=
    fun _ _ hst ↦ measure_mono fun _ hx ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  have hG : Antitone fun t : ℝ ↦ ν {y | ENNReal.ofReal t < v y} :=
    fun _ _ hst ↦ measure_mono fun _ hy ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hy
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu hq₀,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hv hq₀] at hq
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu hq₀] at hfin
  have hq₀' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq₀).ne'
  rw [ENNReal.mul_le_mul_iff_right hq₀' ENNReal.ofReal_ne_top] at hq
  replace hfin := (ENNReal.lt_top_of_mul_ne_top_right hfin hq₀').ne
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu hp,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hv hp]
  gcongr ENNReal.ofReal p * ?_
  set S := {s : ℝ | 0 < s ∧ μ {x | ENNReal.ofReal s < u x} < ν {y | ENNReal.ofReal s < v y}}
  by_cases hS : S.Nonempty
  · -- The tails cross at the infimum `t₀` of the points where `F < G`.
    have hbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.le⟩
    refine setLIntegral_mul_rpow_le_of_crossing hF.measurable hG.measurable hpq
      (le_csInf hS fun _ hs ↦ hs.1.le) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hq hfin
    · exact not_lt.1 fun h ↦ (csInf_le hbdd ⟨ht.1, h⟩).not_gt ht.2
    · obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hS ht
      exact hcross s t hs.1 hst.le hs.2
  · -- The tails never cross: `G ≤ F` everywhere on `(0, ∞)`.
    simp only [S, Set.Nonempty, mem_ofPred_eq, not_exists, not_and, not_lt] at hS
    exact setLIntegral_mono (hF.measurable.mul (by fun_prop)) fun t ht ↦ by
      gcongr
      exact hS t ht

/-- Above a nonnegative threshold, the extended norm and the norm have the same superlevel set. -/
private theorem setOf_ofReal_lt_eNorm {γ G : Type*} [NormedAddCommGroup G] {h : γ → G} {s : ℝ}
    (hs : 0 ≤ s) : {y | ENNReal.ofReal s < ‖h y‖ₑ} = {y | s < ‖h y‖} := by
  simp_rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]

/-- **Moment comparison for tails that cross once**, for `eLpNorm`. If the tails of `‖f‖` and
`‖g‖` cross at most once, from above (whenever `μ {‖f‖ > s} < ν {‖g‖ > s}` for some `s > 0`, also
`μ {‖f‖ > t} ≤ ν {‖g‖ > t}` for all `t ≥ s`), and `‖g‖_q ≤ ‖f‖_q < ∞`, then `‖g‖_p ≤ ‖f‖_p` for
every `0 < p ≤ q < ∞`. -/
theorem eLpNorm_le_eLpNorm_of_single_crossing {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} {f : α → E} {g : β → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) {p q : ℝ≥0∞} (hp : 0 < p)
    (hpq : p ≤ q) (hq : q ≠ ∞) (hgq : eLpNorm g q ν ≤ eLpNorm f q μ)
    (hfq : eLpNorm f q μ ≠ ∞)
    (hcross : ∀ s t : ℝ, 0 < s → s ≤ t → μ {x | s < ‖f x‖} < ν {y | s < ‖g y‖} →
      μ {x | t < ‖f x‖} ≤ ν {y | t < ‖g y‖}) :
    eLpNorm g p ν ≤ eLpNorm f p μ := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq₀ : q ≠ 0 := (hp.trans_le hpq).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq hg,
    ENNReal.rpow_le_rpow_iff (one_div_pos.2 hqr)] at hgq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hq hf, Ne,
    ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.2 hqr)] at hfq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp' hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp' hg]
  gcongr
  refine lintegral_rpow_le_lintegral_rpow_of_single_crossing hf.eNorm hg.eNorm hpr
    (ENNReal.toReal_mono hq hpq) hgq hfq fun s t hs hst h ↦ ?_
  -- The tails of the extended norms are the tails of the norms.
  rw [setOf_ofReal_lt_eNorm hs.le, setOf_ofReal_lt_eNorm hs.le] at h
  rw [setOf_ofReal_lt_eNorm (hs.trans_le hst).le, setOf_ofReal_lt_eNorm (hs.trans_le hst).le]
  exact hcross s t hs hst h

/-- **Moment ratios against a scaled reference law.** Suppose the tails of `‖f‖` cross the tails
of every rescaling `c ‖g‖`, `c > 0`, at most once, from above: whenever
`μ {‖f‖ > s} < ν {c ‖g‖ > s}` for some `s > 0`, also `μ {‖f‖ > t} ≤ ν {c ‖g‖ > t}` for all
`t ≥ s`. If `‖f‖_q < ∞`, then for every `0 < p ≤ q < ∞`,

`‖g‖_p ‖f‖_q ≤ ‖g‖_q ‖f‖_p`,

that is, the moment ratio `‖f‖_q / ‖f‖_p` is at most the ratio `‖g‖_q / ‖g‖_p` of the reference
function. -/
theorem eLpNorm_mul_eLpNorm_le_of_single_crossing {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β} {f : α → E} {g : β → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) {p q : ℝ≥0∞} (hp : 0 < p)
    (hpq : p ≤ q) (hq : q ≠ ∞) (hfq : eLpNorm f q μ ≠ ∞)
    (hcross : ∀ c : ℝ, 0 < c → ∀ s t : ℝ, 0 < s → s ≤ t →
      μ {x | s < ‖f x‖} < ν {y | s < c * ‖g y‖} → μ {x | t < ‖f x‖} ≤ ν {y | t < c * ‖g y‖}) :
    eLpNorm g p ν * eLpNorm f q μ ≤ eLpNorm g q ν * eLpNorm f p μ := by
  have hq₀ : q ≠ 0 := (hp.trans_le hpq).ne'
  -- Degenerate cases: `g = 0` a.e., `f = 0` a.e., or `‖g‖_q = ∞`.
  rcases eq_or_ne (eLpNorm g q ν) 0 with hg₀ | hg₀
  · rw [eLpNorm_eq_zero_iff hq₀] at hg₀
    rw [eLpNorm_congr_ae hg₀, eLpNorm_zero, zero_mul]
    exact bot_le
  rcases eq_or_ne (eLpNorm f q μ) 0 with hf₀ | hf₀
  · rw [hf₀, mul_zero]
    exact bot_le
  rcases eq_or_ne (eLpNorm g q ν) ∞ with hgtop | hgtop
  · rw [hgtop, ENNReal.top_mul ((eLpNorm_eq_zero_iff hp.ne').not.2 fun h ↦
      hf₀ ((eLpNorm_eq_zero_iff hq₀).2 h))]
    exact le_top
  -- Main case: rescale `g` to match the `q`-th moment of `f`.
  set c : ℝ := (eLpNorm f q μ / eLpNorm g q ν).toReal
  have hc : ENNReal.ofReal c = eLpNorm f q μ / eLpNorm g q ν :=
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hfq hg₀)
  have hc₀ : 0 < c :=
    ENNReal.toReal_pos (ENNReal.div_pos hf₀ hgtop).ne' (ENNReal.div_ne_top hfq hg₀)
  have hscale (r : ℝ≥0∞) :
      eLpNorm (fun y ↦ c * ‖g y‖) r ν = ENNReal.ofReal c * eLpNorm g r ν := by
    have h := eLpNorm_const_smul c (fun y ↦ ‖g y‖) r ν
    simp only [Pi.smul_def, smul_eq_mul] at h
    rw [h, eLpNorm_norm _ hg, Real.eNorm_eq_ofReal hc₀.le]
  have hmatch : eLpNorm (fun y ↦ c * ‖g y‖) q ν = eLpNorm f q μ := by
    rw [hscale, hc, ENNReal.div_mul_cancel hg₀ hgtop]
  have hnorm (y : β) : ‖c * ‖g y‖‖ = c * ‖g y‖ := Real.norm_of_nonneg (by positivity)
  have key := eLpNorm_le_eLpNorm_of_single_crossing hf (hg.norm.const_mul c) hp hpq hq
    hmatch.le hfq fun s t hs hst h ↦ by
      simp only [hnorm] at h ⊢
      exact hcross c hc₀ s t hs hst h
  rw [hscale] at key
  calc eLpNorm g p ν * eLpNorm f q μ
      = eLpNorm g q ν * (ENNReal.ofReal c * eLpNorm g p ν) := by
        rw [← hmatch, hscale]
        ring
    _ ≤ eLpNorm g q ν * eLpNorm f p μ := by gcongr

end TauCeti
