/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Truncating the differences of a process to a finite window

Let `f` be a process indexed by a linear order, with backward value `x`, the almost everywhere
limit of `f n` as `n → -∞`. For times `a ≤ b`, keeping the backward value and only the differences
of `f` in the window `(a, b]` gives the process
`TauCeti.truncateDifferences x f a b n = x + (f (min n b) - f (min n a))`.
It equals `x` up to time `a`, follows the increments of `f` from `a` to `b`, and stays at
`x + (f b - f a)` from time `b` on. On a discrete time order, if `f` is a martingale on a cover and
`x` is strongly measurable and σ-integrable at every level, the truncated process is again a
martingale on a cover (`TauCeti.MartingaleOnCover.truncateDifferences`), so it is a test process
with finitely many differences.

The main result is that these finite tests approximate `f` in the martingale Hardy space `Hᵖ`,
whose norm is the `Lᵖ` norm of the maximal function `f★ = ⨆ n, ‖f n‖`: if `f★ ∈ Lᵖ` for a finite
exponent `p`, and `f` also converges almost everywhere as `n → ∞`, then
`‖⨆ n, ‖f n - truncateDifferences x f a b n‖‖_p → 0` as `a → -∞` and `b → ∞`
(`TauCeti.tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences`). Indeed the error at time `n` is
`f n - x` for `n ≤ a`, `f a - x` for `a ≤ n ≤ b`, and `(f n - f b) + (f a - x)` for `n ≥ b`. Its
supremum over `n` tends to zero pointwise by the two endpoint limits, and it is dominated by
`4 f★`, so dominated convergence applies. No martingale property is used. The approximation also
gives convergence of the `Hᵖ` norms
(`TauCeti.tendsto_eLpNorm_iSup_eNorm_truncateDifferences`) and convergence in `Lᵖ` of the
terminal values `x + (f b - f a)` to the forward limit
(`TauCeti.tendsto_eLpNorm_sub_truncateDifferences_of_tendsto_atTop`). The truncations stay
bounded in `Hᵖ`, with `‖(truncateDifferences x f a b)★‖_p ≤ 3 ‖f★‖_p`
(`TauCeti.eLpNorm_iSup_eNorm_truncateDifferences_le`).

This approximation is what extends a bound for martingale transforms, proved on test processes
with finitely many differences, to inputs whose maximal function is in `Lᵖ`.

## Main declarations

* `TauCeti.truncateDifferences x f a b`: the process with backward value `x` and the differences
  of `f` truncated to `(a, b]`.
* `TauCeti.MartingaleOnCover.truncateDifferences`: truncating the differences of a martingale on a
  cover gives a martingale on a cover.
* `TauCeti.tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences`: approximation in `Hᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §3.5.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [LinearOrder ι] {x : Ω → E} {f : ι → Ω → E} {a b n : ι}

/-- The process with backward value `x` whose differences are those of `f` in the window `(a, b]`:
at time `n` it is `x + (f (min n b) - f (min n a))`. For `a ≤ b` it equals `x` up to time `a`
and `x + (f b - f a)` from time `b` on. -/
def truncateDifferences (x : Ω → E) (f : ι → Ω → E) (a b : ι) (n : ι) (ω : Ω) : E :=
  x ω + (f (min n b) ω - f (min n a) ω)

/-- The value of the truncated process at time `n`. -/
theorem truncateDifferences_apply (x : Ω → E) (f : ι → Ω → E) (a b n : ι) (ω : Ω) :
    truncateDifferences x f a b n ω = x ω + (f (min n b) ω - f (min n a) ω) := by
  simp only [truncateDifferences]

/-- Up to time `a` the truncated process is the backward value. -/
theorem truncateDifferences_of_le (hn : n ≤ a) (hab : a ≤ b) :
    truncateDifferences x f a b n = x := by
  ext ω
  simp [truncateDifferences_apply, min_eq_left hn, min_eq_left (hn.trans hab)]

/-- Between times `a` and `b` the truncated process follows the increments of `f` from time `a`. -/
theorem truncateDifferences_of_mem_Icc (hn : n ∈ Set.Icc a b) :
    truncateDifferences x f a b n = x + (f n - f a) := by
  ext ω
  simp [truncateDifferences_apply, min_eq_left hn.2, min_eq_right hn.1]

/-- From time `b` on the truncated process is `x + (f b - f a)`. -/
theorem truncateDifferences_of_ge (hab : a ≤ b) (hn : b ≤ n) :
    truncateDifferences x f a b n = x + (f b - f a) := by
  ext ω
  simp [truncateDifferences_apply, min_eq_right hn, min_eq_right (hab.trans hn)]

/-- The truncated process adds to `x` the process `f` stopped at `b` minus `f` stopped at `a`. -/
theorem truncateDifferences_eq_stoppedProcess [Nonempty ι] (x : Ω → E) (f : ι → Ω → E)
    (a b : ι) :
    truncateDifferences x f a b = (fun _ ↦ x) + (stoppedProcess f (fun _ ↦ (b : WithTop ι)) -
      stoppedProcess f (fun _ ↦ (a : WithTop ι))) := by
  ext n ω
  rw [truncateDifferences_apply]
  simp only [stoppedProcess, Pi.add_apply, Pi.sub_apply, ← WithTop.coe_min, WithTop.untopD_coe]

/-- The levels of the truncated process are almost everywhere strongly measurable when those of
`f` and the backward value are. -/
theorem aestronglyMeasurable_truncateDifferences (hx : AEStronglyMeasurable x μ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (a b n : ι) :
    AEStronglyMeasurable (truncateDifferences x f a b n) μ := by
  have h : truncateDifferences x f a b n = x + (f (min n b) - f (min n a)) := by
    ext ω
    exact truncateDifferences_apply x f a b n ω
  rw [h]
  exact hx.add ((hf _).sub (hf _))

/-- On a discrete countable time order, truncating the differences of a martingale on a cover gives
a martingale on a cover, provided that the backward value is a martingale on a cover when held
constant in time (`TauCeti.martingaleOnCover_const_fun`). -/
theorem MartingaleOnCover.truncateDifferences [NormedSpace ℝ E] [CompleteSpace E] [Countable ι]
    [Nonempty ι] [SuccOrder ι] [IsSuccArchimedean ι] {ℱ : Filtration ι m}
    (hf : MartingaleOnCover f ℱ μ) (hx : MartingaleOnCover (fun _ ↦ x) ℱ μ) (a b : ι) :
    MartingaleOnCover (TauCeti.truncateDifferences x f a b) ℱ μ := by
  rw [truncateDifferences_eq_stoppedProcess]
  exact hx.add ((hf.stoppedProcess (isStoppingTime_const ℱ b)).sub
    (hf.stoppedProcess (isStoppingTime_const ℱ a)))

/-- The extended norm of `u` is at most that of `v` plus that of `u - v`. -/
private theorem eNorm_le_eNorm_add_eNorm_sub (u v : E) : ‖u‖ₑ ≤ ‖v‖ₑ + ‖u - v‖ₑ := by
  simpa using eNorm_add_le v (u - v)

/-- The truncated process is bounded by the backward value plus twice the maximal function. -/
theorem iSup_eNorm_truncateDifferences_le (x : Ω → E) (f : ι → Ω → E) (a b : ι) (ω : Ω) :
    ⨆ n, ‖truncateDifferences x f a b n ω‖ₑ ≤ ‖x ω‖ₑ + 2 * ⨆ n, ‖f n ω‖ₑ := by
  refine iSup_le fun n ↦ ?_
  rw [truncateDifferences_apply, two_mul]
  refine (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sub_le.trans ?_))
  exact add_le_add (le_iSup (fun k ↦ ‖f k ω‖ₑ) _) (le_iSup (fun k ↦ ‖f k ω‖ₑ) _)

/-- The error of the truncation at any time is bounded by the distance of `f` from its backward
value up to time `a` plus the oscillation of `f` after time `b`. -/
theorem eNorm_sub_truncateDifferences_le (hab : a ≤ b) (n : ι) (ω : Ω) :
    ‖f n ω - truncateDifferences x f a b n ω‖ₑ ≤
      (⨆ (j) (_ : j ≤ a), ‖f j ω - x ω‖ₑ) + ⨆ (j) (_ : b ≤ j), ‖f j ω - f b ω‖ₑ := by
  have hA : ∀ j ≤ a, ‖f j ω - x ω‖ₑ ≤ ⨆ (j) (_ : j ≤ a), ‖f j ω - x ω‖ₑ :=
    fun j hj ↦ le_iSup₂ (f := fun j (_ : j ≤ a) ↦ ‖f j ω - x ω‖ₑ) j hj
  rcases le_total n a with hna | han
  · rw [truncateDifferences_of_le hna hab]
    exact (hA n hna).trans le_self_add
  rcases le_total n b with hnb | hbn
  · rw [truncateDifferences_of_mem_Icc ⟨han, hnb⟩, Pi.add_apply, Pi.sub_apply,
      show f n ω - (x ω + (f n ω - f a ω)) = f a ω - x ω by abel]
    exact (hA a le_rfl).trans le_self_add
  · rw [truncateDifferences_of_ge hab hbn, Pi.add_apply, Pi.sub_apply,
      show f n ω - (x ω + (f b ω - f a ω)) = (f a ω - x ω) + (f n ω - f b ω) by abel]
    exact (eNorm_add_le _ _).trans (add_le_add (hA a le_rfl)
      (le_iSup₂ (f := fun j (_ : b ≤ j) ↦ ‖f j ω - f b ω‖ₑ) n hbn))

/-- The distance of `g` from its backward limit up to time `a` tends to zero as `a → -∞`. -/
private theorem tendsto_iSup_eNorm_sub_atBot [Nonempty ι] {g : ι → E} {y : E}
    (hg : Tendsto g atBot (𝓝 y)) :
    Tendsto (fun a ↦ ⨆ (j) (_ : j ≤ a), ‖g j - y‖ₑ) atBot (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun j ↦ ‖g j - y‖ₑ) atBot (𝓝 0) := by
    simpa using (hg.sub_const y).eNorm
  obtain ⟨N, hN⟩ := eventually_atBot.1 (ENNReal.tendsto_nhds_zero.1 h0 ε hε)
  exact eventually_atBot.2 ⟨N, fun a ha ↦ iSup₂_le fun j hj ↦ hN j (hj.trans ha)⟩

/-- The oscillation of a convergent `g` after time `b` tends to zero as `b → ∞`. -/
private theorem tendsto_iSup_eNorm_sub_atTop [Nonempty ι] {g : ι → E} {y : E}
    (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun b ↦ ⨆ (j) (_ : b ≤ j), ‖g j - g b‖ₑ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun j ↦ ‖g j - y‖ₑ) atTop (𝓝 0) := by
    simpa using (hg.sub_const y).eNorm
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 h0 (ε / 2) (ENNReal.half_pos hε.ne'))
  refine eventually_atTop.2 ⟨N, fun b hb ↦ iSup₂_le fun j hj ↦ ?_⟩
  calc ‖g j - g b‖ₑ = ‖(g j - y) - (g b - y)‖ₑ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖g j - y‖ₑ + ‖g b - y‖ₑ := eNorm_sub_le
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN j (hb.trans hj)) (hN b hb)
    _ = ε := ENNReal.add_halves ε

/-- Pathwise, the maximal error of the truncation tends to zero as `a → -∞` and `b → ∞`, when `f`
converges at both ends with backward limit `x`. -/
private theorem tendsto_iSup_eNorm_sub_truncateDifferences [Nonempty ι] {ω : Ω}
    (hx : Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω)))
    (hy : ∃ y, Tendsto (fun n ↦ f n ω) atTop (𝓝 y)) :
    Tendsto (fun t : ι × ι ↦ ⨆ n, ‖f n ω - truncateDifferences x f t.1 t.2 n ω‖ₑ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨y, hy⟩ := hy
  have hsum := ((tendsto_iSup_eNorm_sub_atBot hx).comp tendsto_fst).add
    ((tendsto_iSup_eNorm_sub_atTop hy).comp tendsto_snd)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  obtain ⟨c⟩ := ‹Nonempty ι›
  filter_upwards [prod_mem_prod (Iic_mem_atBot c) (Ici_mem_atTop c)] with t ht
  exact iSup_le fun n ↦ eNorm_sub_truncateDifferences_le (le_trans ht.1 ht.2) n ω

/-- The backward limit is bounded by the maximal function. -/
private theorem eNorm_le_iSup_eNorm_of_tendsto_atBot [Nonempty ι] {g : ι → E} {y : E}
    (hg : Tendsto g atBot (𝓝 y)) : ‖y‖ₑ ≤ ⨆ n, ‖g n‖ₑ :=
  le_of_tendsto' hg.eNorm fun n ↦ le_iSup (fun k ↦ ‖g k‖ₑ) n

/-- With backward limit `x`, the truncated process is bounded by three times the maximal function
of `f`. -/
private theorem iSup_eNorm_truncateDifferences_le_three_mul [Nonempty ι] {ω : Ω}
    (hx : Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω))) (a b : ι) :
    ⨆ n, ‖truncateDifferences x f a b n ω‖ₑ ≤ 3 * ⨆ n, ‖f n ω‖ₑ := by
  refine (iSup_eNorm_truncateDifferences_le x f a b ω).trans ?_
  calc ‖x ω‖ₑ + 2 * ⨆ n, ‖f n ω‖ₑ ≤ (⨆ n, ‖f n ω‖ₑ) + 2 * ⨆ n, ‖f n ω‖ₑ :=
        add_le_add (eNorm_le_iSup_eNorm_of_tendsto_atBot hx) le_rfl
    _ = 3 * ⨆ n, ‖f n ω‖ₑ := by ring

/-- The maximal error of the truncation is at most four times the maximal function of `f` when
`x` is the backward limit. -/
private theorem iSup_eNorm_sub_truncateDifferences_le [Nonempty ι] {ω : Ω}
    (hx : Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω))) (a b : ι) :
    ⨆ n, ‖f n ω - truncateDifferences x f a b n ω‖ₑ ≤ 4 * ⨆ n, ‖f n ω‖ₑ := by
  refine iSup_le fun n ↦ eNorm_sub_le.trans ?_
  refine (add_le_add (le_iSup (fun k ↦ ‖f k ω‖ₑ) n)
    ((le_iSup (fun k ↦ ‖truncateDifferences x f a b k ω‖ₑ) n).trans
      (iSup_eNorm_truncateDifferences_le_three_mul hx a b))).trans_eq ?_
  ring

/-- Pathwise, the maximal functions of the truncations tend to that of `f` as `a → -∞` and
`b → ∞`, when `f` converges at both ends with backward limit `x`. -/
private theorem tendsto_iSup_eNorm_truncateDifferences [Nonempty ι] {ω : Ω}
    (hx : Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω)))
    (hy : ∃ y, Tendsto (fun n ↦ f n ω) atTop (𝓝 y)) :
    Tendsto (fun t : ι × ι ↦ ⨆ n, ‖truncateDifferences x f t.1 t.2 n ω‖ₑ)
      (atBot ×ˢ atTop) (𝓝 (⨆ n, ‖f n ω‖ₑ)) := by
  have hD := tendsto_iSup_eNorm_sub_truncateDifferences hx hy
  -- The maximal functions differ by at most the maximal error, in both directions.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds hD (.inr ENNReal.zero_ne_top))
    (by simpa using tendsto_const_nhds.add hD) (fun t ↦ tsub_le_iff_right.2 ?_) (fun t ↦ ?_)
  · exact iSup_le fun n ↦
      (eNorm_le_eNorm_add_eNorm_sub _ (truncateDifferences x f t.1 t.2 n ω)).trans
        (add_le_add (le_iSup (fun k ↦ ‖truncateDifferences x f t.1 t.2 k ω‖ₑ) n)
          (le_iSup (fun k ↦ ‖f k ω - truncateDifferences x f t.1 t.2 k ω‖ₑ) n))
  · refine iSup_le fun n ↦ (eNorm_le_eNorm_add_eNorm_sub _ (f n ω)).trans
      (add_le_add (le_iSup (fun k ↦ ‖f k ω‖ₑ) n) ?_)
    rw [← eNorm_neg, neg_sub]
    exact le_iSup (fun k ↦ ‖f k ω - truncateDifferences x f t.1 t.2 k ω‖ₑ) n

variable {p : ℝ≥0∞}

/-- **Dominated convergence for nonnegative functions in `Lᵖ`.** For a finite exponent, functions
dominated by a fixed function of finite `Lᵖ` seminorm that converge almost everywhere have
converging `Lᵖ` seminorms. -/
private theorem tendsto_eLpNorm_of_ae_tendsto {κ : Type*} {l : Filter κ}
    [l.IsCountablyGenerated] (hp : p ≠ ∞) {e : κ → Ω → ℝ≥0∞} {g G : Ω → ℝ≥0∞}
    (he : ∀ t, AEMeasurable (e t) μ) (hg : AEMeasurable g μ) (hG : eLpNorm G p μ < ∞)
    (hle : ∀ t, ∀ᵐ ω ∂μ, e t ω ≤ G ω) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ e t ω) l (𝓝 (g ω))) :
    Tendsto (fun t ↦ eLpNorm (e t) p μ) l (𝓝 (eLpNorm g p μ)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun t ↦
      (eLpNorm_exponent_zero (he t).aestronglyMeasurable).symm
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable]
  refine Tendsto.congr (fun t ↦
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (he t).aestronglyMeasurable).symm) ?_
  refine Tendsto.ennrpow_const (1 / p.toReal) ?_
  exact tendsto_lintegral_filter_of_dominated_convergence' (fun ω ↦ G ω ^ p.toReal)
    (.of_forall fun t ↦ (he t).eNorm.pow_const _)
    (.of_forall fun t ↦ (hle t).mono fun _ hω ↦ ENNReal.rpow_le_rpow hω hr.le)
    (by simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hG).ne)
    (hlim.mono fun ω hω ↦ hω.eNorm.ennrpow_const p.toReal)

variable [Countable ι] [Nonempty ι]

/-- **Approximation in `Hᵖ` by truncated differences.** Let `f` have maximal function `f★` in `Lᵖ`
for a finite exponent `p`, converge almost everywhere as `n → ∞`, and have backward limit `x`
almost everywhere. Then the processes with backward value `x` and the differences of `f` in `(a, b]`
approximate `f` in `Hᵖ`: the `Lᵖ` norm of `⨆ n, ‖f n - truncateDifferences x f a b n‖` tends to
zero as `a → -∞` and `b → ∞`. -/
theorem tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences (hp : p ≠ ∞)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hfp : eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ < ∞)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n ↦ f n ω) atTop (𝓝 y)) :
    Tendsto (fun t : ι × ι ↦
        eLpNorm (fun ω ↦ ⨆ n, ‖f n ω - truncateDifferences x f t.1 t.2 n ω‖ₑ) p μ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have hxm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_tendsto_ae atBot hf hx
  have hM : AEStronglyMeasurable (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) μ :=
    (AEMeasurable.iSup fun n ↦ (hf n).eNorm).aestronglyMeasurable
  have h := tendsto_eLpNorm_of_ae_tendsto hp (l := atBot ×ˢ atTop) (g := fun _ ↦ 0)
    (G := fun ω ↦ 4 * ⨆ n, ‖f n ω‖ₑ)
    (e := fun (t : ι × ι) ω ↦ ⨆ n, ‖f n ω - truncateDifferences x f t.1 t.2 n ω‖ₑ)
    (fun t ↦ AEMeasurable.iSup fun n ↦
      ((hf n).sub (aestronglyMeasurable_truncateDifferences hxm hf t.1 t.2 n)).eNorm)
    aemeasurable_const
    ((eLpNorm_const_mul_ennreal hM).trans_lt (ENNReal.mul_lt_top (by simp) hfp))
    (fun t ↦ hx.mono fun ω hω ↦ iSup_eNorm_sub_truncateDifferences_le hω t.1 t.2)
    ((hx.and hy).mono fun ω hω ↦ tendsto_iSup_eNorm_sub_truncateDifferences hω.1 hω.2)
  rwa [eLpNorm_fun_zero] at h

/-- **The truncations are bounded in `Hᵖ`.** With backward limit `x`, the maximal function of every
truncation has `Lᵖ` seminorm at most three times that of `f`, for every exponent. -/
theorem eLpNorm_iSup_eNorm_truncateDifferences_le (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω))) (a b : ι) :
    eLpNorm (fun ω ↦ ⨆ n, ‖truncateDifferences x f a b n ω‖ₑ) p μ ≤
      3 * eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ := by
  have hxm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_tendsto_ae atBot hf hx
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (AEMeasurable.iSup fun n ↦
    (aestronglyMeasurable_truncateDifferences hxm hf a b n).eNorm).aestronglyMeasurable
    (hx.mono fun ω hω ↦ iSup_eNorm_truncateDifferences_le_three_mul hω a b)

/-- With backward limit `x` and maximal function in `Lᵖ`, every level of every truncation is in
`Lᵖ`. -/
theorem memLp_truncateDifferences (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfp : eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ < ∞)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω))) (a b n : ι) :
    MemLp (truncateDifferences x f a b n) p μ := by
  have hxm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_tendsto_ae atBot hf hx
  have hW := aestronglyMeasurable_truncateDifferences hxm hf a b n
  refine memLp_iff.2 ?_
  calc eLpNorm (truncateDifferences x f a b n) p μ
      ≤ eLpNorm (fun ω ↦ ⨆ k, ‖truncateDifferences x f a b k ω‖ₑ) p μ :=
        eLpNorm_mono_eNorm hW fun ω ↦ le_iSup (fun k ↦ ‖truncateDifferences x f a b k ω‖ₑ) n
    _ ≤ 3 * eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ :=
        eLpNorm_iSup_eNorm_truncateDifferences_le hf hx a b
    _ < ∞ := ENNReal.mul_lt_top (by simp) hfp

/-- **Convergence of the `Hᵖ` norms.** Under the hypotheses of the `Hᵖ` approximation, the `Lᵖ`
seminorms of the maximal functions of the truncations tend to that of `f`. -/
theorem tendsto_eLpNorm_iSup_eNorm_truncateDifferences (hp : p ≠ ∞)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hfp : eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ < ∞)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n ↦ f n ω) atTop (𝓝 y)) :
    Tendsto (fun t : ι × ι ↦
        eLpNorm (fun ω ↦ ⨆ n, ‖truncateDifferences x f t.1 t.2 n ω‖ₑ) p μ)
      (atBot ×ˢ atTop) (𝓝 (eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ)) := by
  have hxm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_tendsto_ae atBot hf hx
  have hM : AEStronglyMeasurable (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) μ :=
    (AEMeasurable.iSup fun n ↦ (hf n).eNorm).aestronglyMeasurable
  exact tendsto_eLpNorm_of_ae_tendsto hp (l := atBot ×ˢ atTop)
    (G := fun ω ↦ 3 * ⨆ n, ‖f n ω‖ₑ)
    (e := fun (t : ι × ι) ω ↦ ⨆ n, ‖truncateDifferences x f t.1 t.2 n ω‖ₑ)
    (fun t ↦ AEMeasurable.iSup fun n ↦
      (aestronglyMeasurable_truncateDifferences hxm hf t.1 t.2 n).eNorm)
    hM.aemeasurable
    ((eLpNorm_const_mul_ennreal hM).trans_lt (ENNReal.mul_lt_top (by simp) hfp))
    (fun t ↦ hx.mono fun ω hω ↦ iSup_eNorm_truncateDifferences_le_three_mul hω t.1 t.2)
    ((hx.and hy).mono fun ω hω ↦ tendsto_iSup_eNorm_truncateDifferences hω.1 hω.2)

/-- **Convergence of the terminal values.** Under the hypotheses of the `Hᵖ` approximation, with
forward limit `y`, the terminal values `x + (f b - f a)` of the truncations tend to `y` in `Lᵖ` as
`a → -∞` and `b → ∞`. -/
theorem tendsto_eLpNorm_sub_truncateDifferences_of_tendsto_atTop {y : Ω → E} (hp : p ≠ ∞)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hfp : eLpNorm (fun ω ↦ ⨆ n, ‖f n ω‖ₑ) p μ < ∞)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atBot (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (y ω))) :
    Tendsto (fun t : ι × ι ↦ eLpNorm (y - (x + (f t.2 - f t.1))) p μ) (atBot ×ˢ atTop) (𝓝 0) := by
  have hxm : AEStronglyMeasurable x μ := aestronglyMeasurable_of_tendsto_ae atBot hf hx
  have hym : AEStronglyMeasurable y μ := aestronglyMeasurable_of_tendsto_ae atTop hf hy
  have hD := tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences hp hf hfp hx
    (hy.mono fun ω hω ↦ ⟨y ω, hω⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (.of_forall fun _ ↦ zero_le) ?_
  obtain ⟨c⟩ := ‹Nonempty ι›
  filter_upwards [prod_mem_prod (Iic_mem_atBot c) (Ici_mem_atTop c)] with t ht
  have hab : t.1 ≤ t.2 := le_trans ht.1 ht.2
  refine eLpNorm_mono_eNorm_ae (hym.sub (hxm.add ((hf _).sub (hf _)))) (hy.mono fun ω hω ↦ ?_)
  rw [eNorm_eq_self]
  refine le_of_tendsto (hω.sub_const (x ω + (f t.2 ω - f t.1 ω))).eNorm
    (eventually_atTop.2 ⟨t.2, fun n hn ↦ ?_⟩)
  have h := le_iSup (fun k ↦ ‖f k ω - truncateDifferences x f t.1 t.2 k ω‖ₑ) n
  rwa [truncateDifferences_of_ge hab hn] at h

end TauCeti
