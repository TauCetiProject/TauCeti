/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.LogNorm
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Hartogs' `limsup` inequality can be strict on a dense set

Hartogs' lemma
(`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`)
says that subharmonic functions `u k` on a connected open set `U`, uniformly bounded above on
compact sets, either tend to `-∞` locally uniformly or have a subsequence `u (φ j)` converging in
`L¹_loc(U)` to a subharmonic function `v`, with `limsup_j u (φ j) x ≤ v x` at every `x ∈ U`. This
file checks that the inequality can be strict on a dense subset of `U`, so that convergence in
`L¹_loc` does not give pointwise convergence anywhere on that set.

Let `E` be a finite-dimensional real inner product space of dimension at least two, `B` its open
unit ball and `(q m)` a sequence in `B`. For `x, q ∈ B` we have `‖x - q‖ < 2`, so each function
`log (‖x - q m‖ / 2)` is nonpositive on `B`, and it is subharmonic with the value `-∞` at `q m`
(`TauCeti.eSubharmonicOn_mul_log_eNorm_sub`). For `k : ℕ` let

`u k x = ∑_m log (‖x - q m‖ / 2) / (2^{m+1} (k + 1))`,

a decreasing limit of subharmonic partial sums on `B`
(`TauCeti.Examples.DenseLogPoles.logSeries`). It is built in the sign of superharmonic functions:
`-u k` is the supremum of the partial sums of the terms `c log (2 / ‖x - q m‖)`
(`TauCeti.Examples.DenseLogPoles.logTerm`), which are superharmonic and nonnegative on `B`, and
the supremum is superharmonic (`TauCeti.IsSuperharmonicOn.iSup_of_directed`) because it is finite
somewhere. That finiteness, and the `L¹` bound, come from the integral of `log (2 / ‖x - q‖)` over
`B`: whatever `q ∈ B` is, it is at most the integral of `log (2 / ‖y‖)` over the ball of radius `2`
about the origin.

* `TauCeti.Examples.DenseLogPoles.eSubharmonicOn_logSeries`,
  `TauCeti.Examples.DenseLogPoles.logSeries_nonpos` and
  `TauCeti.Examples.DenseLogPoles.ae_logSeries_ne_bot`: each `u k` is subharmonic on `B`,
  nonpositive, and finite almost everywhere on `B`. The family is bounded above, so Hartogs' lemma
  applies to it.
* `TauCeti.Examples.DenseLogPoles.tendsto_setLIntegral_eNorm_toReal_logSeries`: `u k → 0` in
  `L¹(B)`.
* `TauCeti.Examples.DenseLogPoles.logSeries_apply_eq_bot`: `u k (q m) = -∞` for all `k` and `m`.
* `TauCeti.Examples.DenseLogPoles.eqOn_zero_of_tendsto`: every subharmonic `L¹_loc(B)` limit `v`
  of a subsequence, as produced by Hartogs' lemma, is `0` on `B`. Hence
  `limsup_j u (φ j) (q m) = -∞ < v (q m)` (`TauCeti.Examples.DenseLogPoles.limsup_lt_of_tendsto`).
* `TauCeti.Examples.DenseLogPoles.exists_eSubharmonicOn_tendsto_and_limsup_lt`: taking `(q m)`
  dense in `B`, the set where Hartogs' inequality is strict is dense in `B`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti.Examples.DenseLogPoles

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The terms and their partial sums -/

/-- The function `c log (2 / ‖x - a‖)`, equal to `+∞` at the pole `a` when `c > 0`. It is
nonnegative where `‖x - a‖ ≤ 2` when `c ≥ 0`. -/
noncomputable def logTerm (c : ℝ) (a x : E) : EReal :=
  -((c : EReal) * ENNReal.log ‖x - a‖ₑ) + ((c * Real.log 2 : ℝ) : EReal)

/-- Off its pole, `TauCeti.Examples.DenseLogPoles.logTerm` is the real number
`c (log 2 - log ‖x - a‖)`. -/
theorem logTerm_of_ne {c : ℝ} {a x : E} (hx : x ≠ a) :
    logTerm c a x = ((c * (Real.log 2 - Real.log ‖x - a‖) : ℝ) : EReal) := by
  rw [logTerm, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)),
    ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_add]
  congr 1
  ring

/-- At its pole, `TauCeti.Examples.DenseLogPoles.logTerm c a` is `+∞` when `c > 0`. -/
theorem logTerm_self {c : ℝ} (hc : 0 < c) (a : E) : logTerm c a a = ⊤ := by
  rw [logTerm, sub_self, eNorm_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hc, EReal.neg_bot]
  exact EReal.top_add_coe _

theorem logTerm_nonneg {c : ℝ} (hc : 0 ≤ c) {a x : E} (hx : ‖x - a‖ ≤ 2) :
    0 ≤ logTerm c a x := by
  rcases eq_or_ne x a with rfl | hxa
  · rcases hc.eq_or_lt with rfl | hc
    · simp [logTerm]
    · simp [logTerm_self hc]
  · rw [logTerm_of_ne hxa, EReal.coe_nonneg]
    exact mul_nonneg hc (sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hxa)) hx))

private theorem norm_sub_le_two {x a : E} (hx : x ∈ ball (0 : E) 1) (ha : a ∈ ball (0 : E) 1) :
    ‖x - a‖ ≤ 2 := by
  rw [mem_ball_zero_iff] at hx ha
  linarith [norm_sub_le x a]

private theorem monotone_sum_logTerm {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) {q : ℕ → E} {x : E}
    (hx : ∀ m, ‖x - q m‖ ≤ 2) :
    Monotone fun N ↦ ∑ m ∈ Finset.range N, logTerm (c m) (q m) x :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (logTerm_nonneg (hc N) (hx N))

/-- The series `∑_m c m log (2 / ‖x - q m‖)`, defined as the supremum of its partial sums. -/
noncomputable def poleSum (c : ℕ → ℝ) (q : ℕ → E) (x : E) : EReal :=
  ⨆ N, ∑ m ∈ Finset.range N, logTerm (c m) (q m) x

theorem poleSum_nonneg (c : ℕ → ℝ) (q : ℕ → E) (x : E) : 0 ≤ poleSum c q x :=
  le_iSup_of_le 0 (by simp)

/-- With poles in the unit ball, `TauCeti.Examples.DenseLogPoles.poleSum` is `+∞` at each pole
carrying a positive weight. -/
theorem poleSum_apply_eq_top {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) {m : ℕ} (hm : 0 < c m) : poleSum c q (q m) = ⊤ := by
  refine top_le_iff.1 (le_iSup_of_le (m + 1) ?_)
  rw [Finset.sum_range_succ, logTerm_self hm,
    EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (Finset.sum_nonneg fun j _ ↦ logTerm_nonneg (hc j) (norm_sub_le_two (hq m) (hq j))))]

private theorem toENNReal_logTerm_of_ne {c : ℝ} (hc : 0 ≤ c) {a x : E} (hx : x ≠ a) :
    (logTerm c a x).toENNReal =
      ENNReal.ofReal c * ENNReal.ofReal (Real.log 2 - Real.log ‖x - a‖) := by
  rw [logTerm_of_ne hx, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    ENNReal.ofReal_mul hc]

private theorem toENNReal_poleSum_le (c : ℕ → ℝ) (q : ℕ → E) (x : E) :
    (poleSum c q x).toENNReal ≤ ∑' m, (logTerm (c m) (q m) x).toENNReal := by
  rw [poleSum, Monotone.map_iSup_of_continuousAt EReal.continuous_toENNReal.continuousAt
    (fun _ _ ↦ EReal.toENNReal_le_toENNReal) EReal.toENNReal_bot]
  exact iSup_le fun N ↦ (Finset.le_sum_of_subadditive _ EReal.toENNReal_zero.le
    (fun _ _ ↦ EReal.toENNReal_add_le) _ _).trans (sum_le_tsum _)

/-! ### The sequence `u k` -/

/-- The weights `1 / (2^{m+1} (k + 1))`, of sum `1 / (k + 1)` over `m`. -/
noncomputable def weight (k m : ℕ) : ℝ := 1 / ((k : ℝ) + 1) / 2 / 2 ^ m

theorem weight_pos (k m : ℕ) : 0 < weight k m := by
  unfold weight
  positivity

theorem summable_weight (k : ℕ) : Summable (weight k) := summable_geometric_two' _

theorem tsum_weight (k : ℕ) : ∑' m, weight k m = 1 / ((k : ℝ) + 1) := tsum_geometric_two' _

/-- The function `u k x = ∑_m log (‖x - q m‖ / 2) / (2^{m+1} (k + 1))`, the negative of
`TauCeti.Examples.DenseLogPoles.poleSum` with the weights `TauCeti.Examples.DenseLogPoles.weight k`.
On the unit ball its terms are nonpositive, and it is the decreasing limit of its partial sums. -/
noncomputable def logSeries (q : ℕ → E) (k : ℕ) : E → EReal :=
  -poleSum (weight k) q

theorem logSeries_nonpos (q : ℕ → E) (k : ℕ) (x : E) : logSeries q k x ≤ 0 := by
  simpa [logSeries] using poleSum_nonneg (weight k) q x

/-- Every `u k` is `-∞` at every pole `q m`. -/
theorem logSeries_apply_eq_bot {q : ℕ → E} (hq : ∀ m, q m ∈ ball (0 : E) 1) (k m : ℕ) :
    logSeries q k (q m) = ⊥ := by
  simp [logSeries, poleSum_apply_eq_top (fun m ↦ (weight_pos k m).le) hq (weight_pos k m)]

/-! ### Superharmonicity -/

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension at least two, `TauCeti.Examples.DenseLogPoles.logTerm c a` is superharmonic on
every open set for `c ≥ 0`. -/
theorem isSuperharmonicOn_logTerm (hE : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c) (a : E)
    {U : Set E} (hU : IsOpen U) : IsSuperharmonicOn (logTerm c a) U := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x,
      (c : EReal) * ENNReal.log ‖y - a‖ₑ ≠ ⊥ := by
    intro x hx
    -- The component of `x` is a neighbourhood of `x`, so it contains a point other than `a`.
    have hC : connectedComponentIn U x ∈ 𝓝 x :=
      hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
    obtain ⟨y, hyC, hya⟩ : ∃ y ∈ connectedComponentIn U x, y ≠ a := by
      rcases eq_or_ne x a with rfl | hxa
      · exact Filter.nonempty_of_mem
          (inter_mem (nhdsWithin_le_nhds hC : _ ∈ 𝓝[≠] x) self_mem_nhdsWithin)
      · exact ⟨x, mem_of_mem_nhds hC, hxa⟩
    refine ⟨y, hyC, ?_⟩
    rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hya)),
      ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  exact (((eSubharmonicOn_mul_log_eNorm_sub hE hc a).isSuperharmonicOn_neg hfin).add_const
    (c * Real.log 2)).congr fun _ _ ↦ rfl

/-- The partial sums `∑_{m < N} c m log (2 / ‖x - q m‖)` are superharmonic on every open set. -/
theorem isSuperharmonicOn_sum_logTerm (hE : 2 ≤ Module.finrank ℝ E) {c : ℕ → ℝ}
    (hc : ∀ m, 0 ≤ c m) (q : ℕ → E) {U : Set E} (hU : IsOpen U) (N : ℕ) :
    IsSuperharmonicOn (fun x ↦ ∑ m ∈ Finset.range N, logTerm (c m) (q m) x) U := by
  induction N with
  | zero => simpa using isSuperharmonicOn_const (Ω := U) (μ := volume) (0 : ℝ)
  | succ N ih =>
    simpa only [Finset.sum_range_succ] using
      ih.add (isSuperharmonicOn_logTerm hE (hc N) (q N) hU) hU

/-- With poles in the unit ball, `TauCeti.Examples.DenseLogPoles.poleSum` is superharmonic on the
unit ball as soon as it is finite somewhere there. -/
theorem isSuperharmonicOn_poleSum (hE : 2 ≤ Module.finrank ℝ E) {c : ℕ → ℝ}
    (hc : ∀ m, 0 ≤ c m) {q : ℕ → E} (hq : ∀ m, q m ∈ ball (0 : E) 1)
    (hfin : ∃ y ∈ ball (0 : E) 1, poleSum c q y ≠ ⊤) :
    IsSuperharmonicOn (poleSum c q) (ball 0 1) :=
  IsSuperharmonicOn.iSup_of_directed
    (fun N ↦ isSuperharmonicOn_sum_logTerm hE hc q isOpen_ball N)
    (directed_of_isDirected_le fun _ _ hNM x hx ↦
      monotone_sum_logTerm hc (fun m ↦ norm_sub_le_two hx (hq m)) hNM)
    fun _ hx ↦ by rw [(convex_ball (0 : E) 1).isPreconnected.connectedComponentIn hx]; exact hfin

/-! ### Integrability -/

/-- The integral of `log (2 / ‖y‖)` over the ball of radius `2` about the origin. -/
private noncomputable def kernelIntegral (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0∞ :=
  ∫⁻ y in ball (0 : E) 2, ENNReal.ofReal (Real.log 2 - Real.log ‖y‖)

private theorem kernelIntegral_lt_top : kernelIntegral E < ∞ := by
  have h : IntegrableOn (fun y : E ↦ Real.log 2 - Real.log ‖y‖) (ball 0 2) :=
    (integrableOn_const measure_ball_lt_top.ne).sub
      ((locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
        ball_subset_closedBall)
  rw [kernelIntegral]
  exact h.lintegral_lt_top

/-- For `a` in the unit ball, the integral of `log (2 / ‖x - a‖)` over the unit ball is at most
`TauCeti.Examples.DenseLogPoles.kernelIntegral E`: the unit ball lies in the ball of radius `2`
about `a`, where the integrand is nonnegative, and translating by `a` gives the bound. -/
private theorem setLIntegral_log_le {c : ℝ} {a : E} (ha : a ∈ ball (0 : E) 1) :
    ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal c * ENNReal.ofReal (Real.log 2 - Real.log ‖x - a‖) ≤
      ENNReal.ofReal c * kernelIntegral E := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr _ * ?_
  have hpre : (fun x ↦ x - a) ⁻¹' ball (0 : E) 2 = ball a 2 := by
    ext x
    simp [dist_eq_norm]
  calc ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (Real.log 2 - Real.log ‖x - a‖)
      ≤ ∫⁻ x in ball a 2, ENNReal.ofReal (Real.log 2 - Real.log ‖x - a‖) :=
        lintegral_mono_set fun x hx ↦ by
          rw [mem_ball, dist_eq_norm]
          rw [mem_ball_zero_iff] at hx ha
          linarith [norm_sub_le x a]
    _ = kernelIntegral E := by
        rw [kernelIntegral, ← hpre]
        exact (measurePreserving_sub_right volume a).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.subRight a).measurableEmbedding
          (fun y ↦ ENNReal.ofReal (Real.log 2 - Real.log ‖y‖)) _

private theorem ae_toENNReal_poleSum_le [Nontrivial E] {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    (q : ℕ → E) : ∀ᵐ x, (poleSum c q x).toENNReal ≤
      ∑' m, ENNReal.ofReal (c m) * ENNReal.ofReal (Real.log 2 - Real.log ‖x - q m‖) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_range q).measure_zero volume)]
    with x hx
  refine (toENNReal_poleSum_le c q x).trans_eq (tsum_congr fun m ↦ ?_)
  exact toENNReal_logTerm_of_ne (hc m) fun h ↦ hx ⟨m, h.symm⟩

private theorem setLIntegral_tsum_log_le {c : ℕ → ℝ} {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) :
    ∫⁻ x in ball (0 : E) 1,
        ∑' m, ENNReal.ofReal (c m) * ENNReal.ofReal (Real.log 2 - Real.log ‖x - q m‖) ≤
      (∑' m, ENNReal.ofReal (c m)) * kernelIntegral E := by
  rw [lintegral_tsum fun m ↦ (by fun_prop : Measurable fun x : E ↦
    ENNReal.ofReal (c m) * ENNReal.ofReal (Real.log 2 - Real.log ‖x - q m‖)).aemeasurable,
    ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun m ↦ setLIntegral_log_le (hq m)

/-- With summable nonnegative weights and poles in the unit ball,
`TauCeti.Examples.DenseLogPoles.poleSum` is finite almost everywhere on the unit ball. -/
theorem ae_poleSum_ne_top (hE : 2 ≤ Module.finrank ℝ E) {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    (hcs : Summable c) {q : ℕ → E} (hq : ∀ m, q m ∈ ball (0 : E) 1) :
    ∀ᵐ x ∂volume.restrict (ball (0 : E) 1), poleSum c q x ≠ ⊤ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hfin : ∫⁻ x in ball (0 : E) 1,
      ∑' m, ENNReal.ofReal (c m) * ENNReal.ofReal (Real.log 2 - Real.log ‖x - q m‖) ≠ ∞ := by
    refine ((setLIntegral_tsum_log_le hq).trans_lt
      (ENNReal.mul_lt_top ?_ kernelIntegral_lt_top)).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg hc hcs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (by fun_prop) hfin,
    ae_restrict_of_ae (ae_toENNReal_poleSum_le hc q)] with x h1 h2
  exact EReal.toENNReal_ne_top_iff.1 (h2.trans_lt h1).ne

/-! ### The properties of `u k` -/

/-- Every `u k` is finite almost everywhere on the unit ball. -/
theorem ae_logSeries_ne_bot (hE : 2 ≤ Module.finrank ℝ E) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) (k : ℕ) :
    ∀ᵐ x, x ∈ ball (0 : E) 1 → logSeries q k x ≠ ⊥ := by
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1
    (ae_poleSum_ne_top hE (fun m ↦ (weight_pos k m).le) (summable_weight k) hq)] with x hx hxD
  simpa [logSeries, EReal.neg_eq_bot_iff] using hx hxD

/-- Every `u k` is subharmonic on the unit ball. -/
theorem eSubharmonicOn_logSeries (hE : 2 ≤ Module.finrank ℝ E) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) (k : ℕ) : ESubharmonicOn (logSeries q k) (ball 0 1) := by
  have : (ae (volume.restrict (ball (0 : E) 1))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume 0 one_pos).ne'
  obtain ⟨y, hy, hyD⟩ := ((ae_poleSum_ne_top hE (fun m ↦ (weight_pos k m).le)
    (summable_weight k) hq).and (ae_restrict_mem measurableSet_ball)).exists
  exact (isSuperharmonicOn_poleSum hE (fun m ↦ (weight_pos k m).le) hq
    ⟨y, hyD, hy⟩).eSubharmonicOn_neg

private theorem setLIntegral_eNorm_toReal_logSeries_le (hE : 2 ≤ Module.finrank ℝ E)
    {q : ℕ → E} (hq : ∀ m, q m ∈ ball (0 : E) 1) (k : ℕ) :
    ∫⁻ x in ball (0 : E) 1, ‖(logSeries q k x).toReal‖ₑ ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) * kernelIntegral E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  -- The real part of a nonnegative extended real is dominated by its positive part.
  have hle {y : EReal} (hy : 0 ≤ y) : ‖y.toReal‖ₑ ≤ y.toENNReal := by
    rcases eq_or_ne y ⊤ with rfl | h
    · simp
    · rw [EReal.toENNReal_of_ne_top h, Real.eNorm_eq_ofReal (EReal.toReal_nonneg hy)]
  calc ∫⁻ x in ball (0 : E) 1, ‖(logSeries q k x).toReal‖ₑ
      ≤ ∫⁻ x in ball (0 : E) 1, (poleSum (weight k) q x).toENNReal :=
        lintegral_mono fun x ↦ by
          simpa [logSeries, EReal.toReal_neg_eq] using hle (poleSum_nonneg (weight k) q x)
    _ ≤ (∑' m, ENNReal.ofReal (weight k m)) * kernelIntegral E :=
        (lintegral_mono_ae (ae_restrict_of_ae
          (ae_toENNReal_poleSum_le (fun m ↦ (weight_pos k m).le) q))).trans
          (setLIntegral_tsum_log_le hq)
    _ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) * kernelIntegral E := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (weight_pos k m).le) (summable_weight k),
          tsum_weight]

/-- **`u k → 0` in `L¹`.** The `L¹` norms of the `u k` on the unit ball tend to `0`. -/
theorem tendsto_setLIntegral_eNorm_toReal_logSeries (hE : 2 ≤ Module.finrank ℝ E) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) :
    Tendsto (fun k ↦ ∫⁻ x in ball (0 : E) 1, ‖(logSeries q k x).toReal‖ₑ) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1)) * kernelIntegral E) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr kernelIntegral_lt_top.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (setLIntegral_eNorm_toReal_logSeries_le hE hq)

/-! ### Every `L¹_loc` limit of a subsequence is `0` -/

/-- **The Hartogs limit is `0`.** If a subsequence `u (φ j)` converges in `L¹_loc` of the unit ball
to a subharmonic function `v` finite almost everywhere there, as in the second alternative of
Hartogs' lemma, then `v = 0` on the unit ball. -/
theorem eqOn_zero_of_tendsto (hE : 2 ≤ Module.finrank ℝ E) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) {v : E → EReal} (hv : ESubharmonicOn v (ball 0 1))
    (hvbot : ∀ᵐ x, x ∈ ball (0 : E) 1 → v x ≠ ⊥) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : ∀ K ⊆ ball (0 : E) 1, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(logSeries q (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) :
    EqOn v 0 (ball 0 1) := by
  -- On each compact subset of the ball, the real part of `v` vanishes almost everywhere, being the
  -- `L¹` limit of real parts whose `L¹` norms tend to `0`.
  have hK : ∀ K ⊆ ball (0 : E) 1, IsCompact K → ∀ᵐ x ∂volume.restrict K, (v x).toReal = 0 := by
    intro K hKD hK
    have hint : ∀ w : E → EReal, ESubharmonicOn w (ball 0 1) →
        AEMeasurable (fun x ↦ ‖(w x).toReal‖ₑ) (volume.restrict K) := fun w hw ↦
      ((hw.locallyIntegrableOn isOpen_ball).integrableOn_compact_subset hKD
        hK).aestronglyMeasurable.eNorm
    have hu : Tendsto (fun j ↦ ∫⁻ x in K, ‖(logSeries q (φ j) x).toReal‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_setLIntegral_eNorm_toReal_logSeries hE hq).comp hφ)
        (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set hKD
    have hzero : ∫⁻ x in K, ‖(v x).toReal‖ₑ = 0 := by
      refine le_antisymm (ge_of_tendsto' (by simpa using (hlim K hKD hK).add hu) fun j ↦ ?_)
        zero_le
      rw [← lintegral_add_right' _ (hint _ (eSubharmonicOn_logSeries hE hq (φ j)))]
      refine lintegral_mono fun x ↦ ?_
      calc ‖(v x).toReal‖ₑ
          = ‖(logSeries q (φ j) x).toReal - ((logSeries q (φ j) x).toReal - (v x).toReal)‖ₑ := by
            rw [sub_sub_cancel]
        _ ≤ _ := eNorm_sub_le.trans_eq (add_comm _ _)
    filter_upwards [(lintegral_eq_zero_iff' (hint v hv)).1 hzero] with x hx
    simpa using hx
  intro x hx
  -- So the ball averages of `v` about `x` vanish for small radii, and they tend to `v x`.
  have : (ae (volume.restrict (ball (0 : E) 1))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume 0 one_pos).ne'
  obtain ⟨y, hy, hyD⟩ := (((ae_restrict_iff' measurableSet_ball).2 hvbot).and
    (ae_restrict_mem measurableSet_ball)).exists
  have hfin : ∃ y ∈ connectedComponentIn (ball (0 : E) 1) x, v y ≠ ⊥ := by
    rw [(convex_ball (0 : E) 1).isPreconnected.connectedComponentIn hx]
    exact ⟨y, hyD, hy⟩
  obtain ⟨R, hR, hxR⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hx)
  have hev : (fun r ↦ ((⨍ y in ball x r, (v y).toReal : ℝ) : EReal)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hae : ∀ᵐ y ∂volume.restrict (ball x r), (v y).toReal = 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le))
        (hK _ hxR (isCompact_closedBall x R))
    rw [setAverage_eq, integral_congr_ae hae]
    simp
  exact tendsto_nhds_unique (hv.tendsto_setAverage_toReal isOpen_ball hfin)
    (tendsto_const_nhds.congr' hev.symm)

/-- **Hartogs' inequality is strict at the poles.** For a subsequence `u (φ j)` converging in
`L¹_loc` of the unit ball to a subharmonic `v` finite almost everywhere there,
`limsup_j u (φ j) (q m) = -∞ < 0 = v (q m)` at every pole. -/
theorem limsup_lt_of_tendsto (hE : 2 ≤ Module.finrank ℝ E) {q : ℕ → E}
    (hq : ∀ m, q m ∈ ball (0 : E) 1) {v : E → EReal} (hv : ESubharmonicOn v (ball 0 1))
    (hvbot : ∀ᵐ x, x ∈ ball (0 : E) 1 → v x ≠ ⊥) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : ∀ K ⊆ ball (0 : E) 1, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(logSeries q (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0))
    (m : ℕ) : limsup (fun j ↦ logSeries q (φ j) (q m)) atTop < v (q m) := by
  simp [eqOn_zero_of_tendsto hE hq hv hvbot hφ hlim (hq m), logSeries_apply_eq_bot hq]

/-- **Hartogs' inequality can be strict on a dense set.** In a finite-dimensional real inner
product space of dimension at least two, there are subharmonic functions `u k` on the unit ball
`B`, nonpositive and finite almost everywhere on `B`, with `u k → 0` in `L¹(B)` and `u k x = -∞`
for all `k` on a dense subset of `B`. For every subsequence converging in `L¹_loc(B)` to a
subharmonic function `v` finite almost everywhere on `B`, as in Hartogs' lemma, `v = 0` on `B` and
the points where `limsup_j u (φ j) x < v x` are dense in `B`. -/
theorem exists_eSubharmonicOn_tendsto_and_limsup_lt (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ u : ℕ → E → EReal, (∀ k, ESubharmonicOn (u k) (ball 0 1)) ∧ (∀ k x, u k x ≤ 0) ∧
      (∀ k, ∀ᵐ x, x ∈ ball (0 : E) 1 → u k x ≠ ⊥) ∧
      Tendsto (fun k ↦ ∫⁻ x in ball (0 : E) 1, ‖(u k x).toReal‖ₑ) atTop (𝓝 0) ∧
      ball (0 : E) 1 ⊆ closure {x ∈ ball (0 : E) 1 | ∀ k, u k x = ⊥} ∧
      ∀ (v : E → EReal) (φ : ℕ → ℕ), ESubharmonicOn v (ball 0 1) →
        (∀ᵐ x, x ∈ ball (0 : E) 1 → v x ≠ ⊥) → StrictMono φ →
        (∀ K ⊆ ball (0 : E) 1, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) →
        EqOn v 0 (ball 0 1) ∧
          ball (0 : E) 1 ⊆
            closure {x ∈ ball (0 : E) 1 | limsup (fun j ↦ u (φ j) x) atTop < v x} := by
  -- A sequence of poles dense in the unit ball.
  have : Nonempty (ball (0 : E) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  set q : ℕ → E := fun m ↦ TopologicalSpace.denseSeq (ball (0 : E) 1) m
  have hq (m : ℕ) : q m ∈ ball (0 : E) 1 := (TopologicalSpace.denseSeq (ball (0 : E) 1) m).property
  have hdense : ball (0 : E) 1 ⊆ closure (range q) := fun x hx ↦
    map_mem_closure continuous_subtypeVal (TopologicalSpace.denseRange_denseSeq _ ⟨x, hx⟩)
      (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩)
  refine ⟨logSeries q, eSubharmonicOn_logSeries hE hq, logSeries_nonpos q,
    ae_logSeries_ne_bot hE hq, tendsto_setLIntegral_eNorm_toReal_logSeries hE hq,
    hdense.trans (closure_mono (range_subset_iff.2 fun m ↦
      ⟨hq m, fun k ↦ logSeries_apply_eq_bot hq k m⟩)),
    fun v φ hv hvbot hφ hlim ↦ ⟨eqOn_zero_of_tendsto hE hq hv hvbot hφ.tendsto_atTop hlim, ?_⟩⟩
  exact hdense.trans (closure_mono (range_subset_iff.2 fun m ↦
    ⟨hq m, limsup_lt_of_tendsto hE hq hv hvbot hφ.tendsto_atTop hlim m⟩))

end TauCeti.Examples.DenseLogPoles
