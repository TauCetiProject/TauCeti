/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Topology.Order.Cadlag.Modulus
import TauCeti.Algebra.Order.Monoid.GapCount
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Probability.Process.OscillationExit
import TauCeti.Probability.Process.Stopping

/-!
# Aldous's condition and the càdlàg modulus

Let `X i` be processes with càdlàg paths and time `ℝ≥0`, with values in a pseudometric space, each
adapted to its own filtration, and let `l` be a filter on the index set. *Aldous's condition* asks
that the increment `dist (X i (τ + u)) (X i τ)` be small in probability along `l` as `u → 0`,
uniformly over the stopping times `τ` bounded by a constant. We prove that it makes the càdlàg
modulus `w'(X i, δ, T)` (`TauCeti.cadlagModulus`) small in probability along `l` as `δ → 0`, for
every `T > 0`. This is the main estimate in Aldous's criterion for tightness in the Skorokhod space;
tightness also needs a condition on the values at fixed times.

No condition such as completeness or right-continuity is put on the filtrations, and the stopping
times are stopping times for the raw filtrations.

## Main statements

* `TauCeti.exists_eventually_measure_le_cadlagModulus_le`: the uniform form of Aldous's condition
  along a filter `l` implies that `w'(X i, δ, T) ≥ ε` has measure at most `η` for some `δ > 0` and
  eventually every `i`.
* `TauCeti.forall_exists_eventually_measure_le_dist_le_iff_forall_tendstoInProbability`: for a
  sequence of processes, the uniform form is equivalent to the convergence to `0` in probability of
  the increments over `[τ n, τ n + δ n]`, for all sequences of stopping times `τ n` with a common
  bound and all constants `δ n → 0`.
* `MeasureTheory.StronglyMeasurable.measure_two_mul_le_dist_le_four_mul`,
  `MeasureTheory.StronglyAdapted.measure_two_mul_lt_dist_le_four_mul_of_isStoppingTime`: if the
  increments after two random times over short deterministic durations are small in probability, the
  increment between these two times is small in probability on the event that they are close.
* `MeasureTheory.StronglyAdapted.measure_oscillationExitAfter_le_add_le`: a stopping time is rarely
  followed quickly by an oscillation exit.
* `TauCeti.measure_le_two_mul_of_forall_measure_le_add_le`: a nondecreasing sequence of random times
  whose gaps are rarely short has few terms in `[0, T]`, except with small measure.

## Proof

Let `S ≤ R ≤ S + δ` be random times. If `X R` and `X S` are at distance at least `2 ε`, then at each
time of `[S + δ, S + 2 δ]` the process is at distance at least `ε` from one of them. By Fubini's
theorem the mean time spent this way is controlled by the condition at the deterministic delays
`u ≤ 2 δ`. This is applied to a stopping time `S` and to the first time `R` at which the process is
more than some `c > 2 ε` away from `X S`. That time is a stopping time for the right-continuation
only, so it is first delayed by a small constant. Hence short gaps between successive oscillation
exits are rare. If the exit number `2 (k + 1)` happens by time `T ≤ (k + 1) δ`, more than `k` of the
gaps before it are at most `δ`, which is rare by Markov's inequality. With few exits, and no short
gap between them, the partition by the exits bounds `w'`.

## References

* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Theorem 1.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 16.10
  and the sequential form (16.32).
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 8.6.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter VI, Theorem 4.5, for the averaging over delays.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section SingleProcess

variable {Ω E : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace E] {μ : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}

/-- The pairs `(ω, u)` for which the increment of `X` over `[S ω, S ω + u]` is at least `ε` and
`u ≤ L` form a measurable set. -/
private theorem measurableSet_le_dist_add (hX : StronglyMeasurable (uncurry X)) {S : Ω → ℝ≥0}
    (hS : Measurable S) (L : ℝ≥0) (ε : ℝ) :
    MeasurableSet {p : Ω × ℝ≥0 | p.2 ≤ L ∧ ε ≤ dist (X (S p.1 + p.2) p.1) (X (S p.1) p.1)} := by
  have h₁ : StronglyMeasurable fun p : Ω × ℝ≥0 ↦ X (S p.1 + p.2) p.1 :=
    hX.comp_measurable (((hS.comp measurable_fst).add measurable_snd).prodMk measurable_fst)
  have h₂ : StronglyMeasurable fun p : Ω × ℝ≥0 ↦ X (S p.1) p.1 :=
    hX.comp_measurable ((hS.comp measurable_fst).prodMk measurable_fst)
  exact (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_const (h₁.dist h₂).measurable)

/-- If for every `u ≤ L` the increment of `X` over `[S, S + u]` is at least `ε` with measure at most
`η`, then the time `u ≤ L` during which it is at least `ε` has mean at most `η L`. -/
private theorem lintegral_nnvolume_le_dist_add_le [SFinite μ] (hX : StronglyMeasurable (uncurry X))
    {S : Ω → ℝ≥0} (hS : Measurable S) {L : ℝ≥0} {ε : ℝ} {η : ℝ≥0∞}
    (h : ∀ u ≤ L, μ {ω | ε ≤ dist (X (S ω + u) ω) (X (S ω) ω)} ≤ η) :
    ∫⁻ ω, nnvolume {u | u ≤ L ∧ ε ≤ dist (X (S ω + u) ω) (X (S ω) ω)} ∂μ ≤ η * L := by
  have hB := measurableSet_le_dist_add hX hS L ε
  calc ∫⁻ ω, nnvolume {u | u ≤ L ∧ ε ≤ dist (X (S ω + u) ω) (X (S ω) ω)} ∂μ
      = ∫⁻ u, μ {ω | u ≤ L ∧ ε ≤ dist (X (S ω + u) ω) (X (S ω) ω)} ∂nnvolume :=
        (Measure.prod_apply hB).symm.trans (Measure.prod_apply_symm hB)
    _ ≤ ∫⁻ u, (Iic L).indicator (fun _ ↦ η) u ∂nnvolume := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ≤ L
        · simpa [hu] using h u hu
        · simp [hu]
    _ = η * L := by rw [lintegral_indicator_const measurableSet_Iic, nnvolume_Iic]

/-- **Two close random times.** Let `S` and `R` be random times such that, for every `u ≤ 2 δ`, the
increments of `X` over `[S, S + u]` and over `[R, R + u]` are at least `ε` with measure at most `η`.
Then `S ≤ R ≤ S + δ` and `dist (X R) (X S) ≥ 2 ε` hold together with measure at most `4 η`. -/
theorem _root_.MeasureTheory.StronglyMeasurable.measure_two_mul_le_dist_le_four_mul [SFinite μ]
    (hX : StronglyMeasurable (uncurry X)) {S R : Ω → ℝ≥0} (hS : Measurable S) (hR : Measurable R)
    {δ : ℝ≥0} {ε : ℝ} {η : ℝ≥0∞}
    (hSη : ∀ u ≤ 2 * δ, μ {ω | ε ≤ dist (X (S ω + u) ω) (X (S ω) ω)} ≤ η)
    (hRη : ∀ u ≤ 2 * δ, μ {ω | ε ≤ dist (X (R ω + u) ω) (X (R ω) ω)} ≤ η) :
    μ {ω | S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε ≤ dist (X (R ω) ω) (X (S ω) ω)} ≤ 4 * η := by
  obtain rfl | hδ := eq_zero_or_pos δ
  -- If `δ = 0`, then `R = S` on the event, which is empty unless `ε ≤ 0`.
  · refine (measure_mono ?_).trans ((hSη 0 zero_le).trans (le_mul_of_one_le_left' (by norm_num)))
    rintro ω ⟨hSR, hRS, hdist⟩
    rw [add_zero] at hRS
    rw [hRS.antisymm hSR, dist_self] at hdist
    simpa using (by linarith : ε ≤ 0)
  -- `B Q ω` is the set of delays `u ≤ 2 δ` after `Q ω` at which `X` has moved by at least `ε`.
  let B (Q : Ω → ℝ≥0) (ω : Ω) : Set ℝ≥0 :=
    {u | u ≤ 2 * δ ∧ ε ≤ dist (X (Q ω + u) ω) (X (Q ω) ω)}
  -- Each time of `[S + δ, S + 2 δ]` is at distance at least `ε` from `X S` or from `X R`.
  have hcover {ω : Ω} (hω : S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε ≤ dist (X (R ω) ω) (X (S ω) ω)) :
      (δ : ℝ≥0∞) ≤ nnvolume (B S ω) + nnvolume (B R ω) := by
    obtain ⟨hSR, hRS, hdist⟩ := hω
    have hsub : Icc (S ω + δ) (S ω + 2 * δ) ⊆ (S ω + ·) '' B S ω ∪ (R ω + ·) '' B R ω := by
      intro t ht
      have hSt : S ω ≤ t := le_self_add.trans ht.1
      have hRt : R ω ≤ t := hRS.trans ht.1
      by_cases hcase : ε ≤ dist (X t ω) (X (S ω) ω)
      · refine Or.inl ⟨t - S ω, ⟨tsub_le_iff_left.2 ht.2, ?_⟩, add_tsub_cancel_of_le hSt⟩
        rwa [add_tsub_cancel_of_le hSt]
      · refine Or.inr ⟨t - R ω, ⟨tsub_le_iff_left.2 (ht.2.trans (by gcongr)), ?_⟩,
          add_tsub_cancel_of_le hRt⟩
        rw [add_tsub_cancel_of_le hRt]
        linarith [dist_triangle_left (X (R ω) ω) (X (S ω) ω) (X t ω)]
    calc (δ : ℝ≥0∞) = nnvolume (Icc (S ω + δ) (S ω + 2 * δ)) := by
          rw [nnvolume_Icc, add_tsub_add_eq_tsub_left, two_mul, add_tsub_cancel_right]
      _ ≤ nnvolume ((S ω + ·) '' B S ω) + nnvolume ((R ω + ·) '' B R ω) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = nnvolume (B S ω) + nnvolume (B R ω) := by
          rw [nnvolume_image_const_add, nnvolume_image_const_add]
  have hmeas (Q : Ω → ℝ≥0) (hQ : Measurable Q) : Measurable fun ω ↦ nnvolume (B Q ω) :=
    measurable_measure_prodMk_left (measurableSet_le_dist_add hX hQ _ ε)
  have hδ' : (δ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hδ.ne'
  refine (ENNReal.mul_le_mul_iff_right hδ' ENNReal.coe_ne_top).1 ?_
  calc (δ : ℝ≥0∞) * μ {ω | S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε ≤ dist (X (R ω) ω) (X (S ω) ω)}
      ≤ δ * μ {ω | δ ≤ nnvolume (B S ω) + nnvolume (B R ω)} := by
        gcongr
        exact fun h ↦ hcover h
    _ ≤ ∫⁻ ω, nnvolume (B S ω) + nnvolume (B R ω) ∂μ :=
        mul_meas_ge_le_lintegral ((hmeas S hS).add (hmeas R hR)) _
    _ = ∫⁻ ω, nnvolume (B S ω) ∂μ + ∫⁻ ω, nnvolume (B R ω) ∂μ := lintegral_add_left (hmeas S hS) _
    _ ≤ η * (2 * δ : ℝ≥0) + η * (2 * δ : ℝ≥0) :=
        add_le_add (lintegral_nnvolume_le_dist_add_le hX hS hSη)
          (lintegral_nnvolume_le_dist_add_le hX hR hRη)
    _ = δ * (4 * η) := by
        push_cast
        ring

/-- **Two close stopping times.** Suppose that for every stopping time `τ ≤ N` and every `u ≤ 4 δ`
the increment of `X` over `[τ, τ + u]` is at least `ε` with measure at most `η`. If `S ≤ N` is a
stopping time and `R ≤ N - δ` is a stopping time for the right-continuation of the filtration, then
`S ≤ R ≤ S + δ` and `dist (X R) (X S) > 2 ε` hold together with measure at most `4 η`. -/
theorem _root_.MeasureTheory.StronglyAdapted.measure_two_mul_lt_dist_le_four_mul_of_isStoppingTime
    [SFinite μ] (hX : StronglyAdapted F X) (hc : ∀ ω, IsRightContinuous (X · ω)) {S R : Ω → ℝ≥0}
    (hS : IsStoppingTime F (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hR : IsStoppingTime F.rightCont (fun ω ↦ (R ω : WithTop ℝ≥0))) {δ N : ℝ≥0}
    (hSN : ∀ ω, S ω ≤ N) (hRN : ∀ ω, R ω + δ ≤ N) {ε : ℝ} {η : ℝ≥0∞}
    (h : ∀ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ N) →
      ∀ u ≤ 4 * δ, μ {ω | ε ≤ dist (X (τ ω + u) ω) (X (τ ω) ω)} ≤ η) :
    μ {ω | S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε < dist (X (R ω) ω) (X (S ω) ω)} ≤ 4 * η := by
  have hXm : StronglyMeasurable (uncurry X) :=
    (hX.isStronglyProgressive_of_isRightContinuous hc).stronglyMeasurable_uncurry
  obtain rfl | hδ := eq_zero_or_pos δ
  -- If `δ = 0`, then `R = S` on the event, which is empty unless `ε < 0`.
  · refine (measure_mono ?_).trans
      ((h S hS hSN 0 zero_le).trans (le_mul_of_one_le_left' (by norm_num)))
    rintro ω ⟨hSR, hRS, hdist⟩
    rw [add_zero] at hRS
    rw [hRS.antisymm hSR, dist_self] at hdist
    simpa using (by linarith : ε ≤ 0)
  -- `R` is only a stopping time for the right-continuation, so it is delayed by `a k → 0`.
  obtain ⟨a, -, haδ', ha⟩ := exists_seq_strictAnti_tendsto' hδ
  have ha0 (k : ℕ) : 0 < a k := (haδ' k).1
  have haδ (k : ℕ) : a k ≤ δ := (haδ' k).2.le
  have hRstop (k : ℕ) : IsStoppingTime F (fun ω ↦ ((R ω + a k : ℝ≥0) : WithTop ℝ≥0)) := by
    simpa only [WithTop.coe_add] using hR.add_const_of_rightCont (ha0 k)
  let A (k : ℕ) : Set Ω := {ω | S ω ≤ R ω + a k ∧ R ω + a k ≤ S ω + 2 * δ ∧
    2 * ε ≤ dist (X (R ω + a k) ω) (X (S ω) ω)}
  have hA (k : ℕ) : μ (A k) ≤ 4 * η :=
    hXm.measure_two_mul_le_dist_le_four_mul hS.measurable_of_coe (hRstop k).measurable_of_coe
      (fun u hu ↦ h S hS hSN u (hu.trans_eq (by ring)))
      (fun u hu ↦ h _ (hRstop k) (fun ω ↦ (add_le_add le_rfl (haδ k)).trans (hRN ω)) u
        (hu.trans_eq (by ring)))
  -- By right-continuity every point of the event is in `A k` for all large `k`.
  have hsub : {ω | S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε < dist (X (R ω) ω) (X (S ω) ω)} ⊆
      ⋃ K, ⋂ k ≥ K, A k := by
    rintro ω ⟨hSR, hRS, hdist⟩
    have hdelay : Tendsto (fun k ↦ R ω + a k) atTop (𝓝[>] R ω) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add ha,
        Eventually.of_forall fun k ↦ lt_add_of_pos_right _ (ha0 k)⟩
    have hlim : Tendsto (fun k ↦ dist (X (R ω + a k) ω) (X (S ω) ω)) atTop
        (𝓝 (dist (X (R ω) ω) (X (S ω) ω))) :=
      ((hc ω (R ω)).tendsto.comp hdelay).dist tendsto_const_nhds
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hdist))
    refine mem_iUnion.2 ⟨K, mem_iInter₂.2 fun k hk ↦ ⟨hSR.trans le_self_add, ?_, (hK k hk).le⟩⟩
    rw [two_mul, ← add_assoc]
    exact add_le_add hRS (haδ k)
  have hmono : Monotone fun K ↦ ⋂ k ≥ K, A k := fun K K' hK ↦
    iInter₂_mono' fun k hk ↦ ⟨k, hK.trans hk, subset_rfl⟩
  calc μ {ω | S ω ≤ R ω ∧ R ω ≤ S ω + δ ∧ 2 * ε < dist (X (R ω) ω) (X (S ω) ω)}
      ≤ μ (⋃ K, ⋂ k ≥ K, A k) := measure_mono hsub
    _ = ⨆ K, μ (⋂ k ≥ K, A k) := hmono.measure_iUnion
    _ ≤ 4 * η := iSup_le fun K ↦ (measure_mono (iInter₂_subset K le_rfl)).trans (hA K)

/-- **Oscillation exits are rarely early.** Suppose that `X` has càdlàg paths and that, for every
stopping time `τ ≤ N` and every `u ≤ 4 δ`, the increment of `X` over `[τ, τ + u]` is at least `ε`
with measure at most `η`. If `2 ε < r` and `T + 2 δ ≤ N`, then for every stopping time `σ`, the
event that `σ ≤ T` and that the first `r`-oscillation exit after `σ` happens by time `σ + δ` has
measure at most `4 η`. -/
theorem _root_.MeasureTheory.StronglyAdapted.measure_oscillationExitAfter_le_add_le [SFinite μ]
    (hX : StronglyAdapted F X) (hc : ∀ ω, IsCadlag (X · ω)) {δ N T : ℝ≥0} (hN : T + 2 * δ ≤ N)
    {ε r : ℝ} (hεr : 2 * ε < r) {η : ℝ≥0∞}
    (h : ∀ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ N) →
      ∀ u ≤ 4 * δ, μ {ω | ε ≤ dist (X (τ ω + u) ω) (X (τ ω) ω)} ≤ η)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) :
    μ {ω | σ ω ≤ T ∧ oscillationExitAfter (X · ω) r (σ ω) ≤ σ ω + δ} ≤ 4 * η := by
  obtain hr | hr := le_or_gt r 0
  -- If `r ≤ 0`, then `ε < 0`, and the hypothesis at the time `0` bounds the measure of the space.
  · refine (measure_mono fun ω _ ↦ ?_).trans ((h (fun _ ↦ 0) (isStoppingTime_const F 0)
      (fun _ ↦ zero_le) 0 zero_le).trans (le_mul_of_one_le_left' (by norm_num)))
    simpa using (by linarith : ε ≤ 0)
  have hrc (ω : Ω) := (hc ω).isRightContinuous
  obtain ⟨c, hεc, hcr⟩ := exists_between (max_lt hεr hr)
  obtain ⟨ρ, hρ, hρspec⟩ := hX.exists_isStoppingTime_rightCont_le_dist hrc hσ c
  -- `S` and `R` are the stopping times `σ` and `ρ` cut off at finite horizons.
  choose S hS hST using fun ω ↦ WithTop.le_coe_iff.1 (min_le_right (σ ω) (T : WithTop ℝ≥0))
  choose R hR hRT using fun ω ↦
    WithTop.le_coe_iff.1 (min_le_right (ρ ω) ((T + δ : ℝ≥0) : WithTop ℝ≥0))
  refine (measure_mono ?_).trans <| hX.measure_two_mul_lt_dist_le_four_mul_of_isStoppingTime
    (S := S) (R := R) hrc (by simpa only [← hS] using hσ.min_const T)
    (by simpa only [← hR] using hρ.min_const (T + δ))
    (fun ω ↦ (hST ω).trans (le_self_add.trans hN)) (fun ω ↦ ?_) h
  · rintro ω ⟨hσT, hexit⟩
    obtain ⟨s, hs, -⟩ := WithTop.le_coe_iff.1 hσT
    have hSs : S ω = s := WithTop.coe_injective (by rw [← hS, min_eq_left hσT, hs])
    rw [hs, ← WithTop.coe_add] at hexit
    obtain ⟨t, ht, hdist⟩ := (hc ω).exists_lt_dist_of_oscillationExitAfter_le_coe hr hcr hexit
    obtain ⟨p, hp, hρp, hpc⟩ := hρspec ω s t hs ht.1.le hdist
    have hps : p ≤ s + δ := hp.2.trans ht.2
    have hRp : R ω = p := WithTop.coe_injective <| by
      rw [← hR, hρp, min_eq_left (WithTop.coe_le_coe.2 (hps.trans (by grw [← hSs, hST])))]
    rw [mem_ofPred_eq, hSs, hRp]
    exact ⟨hp.1, hps, ((le_max_left _ _).trans_lt hεc).trans_le hpc⟩
  · calc R ω + δ ≤ T + δ + δ := add_le_add (hRT ω) le_rfl
      _ = T + 2 * δ := by ring
      _ ≤ N := hN

/-- **A sequence of random times with rare short gaps leaves `[0, T]` quickly.** Let `τ` be a
nondecreasing sequence of random times such that, for each `n`, the event that `τ n ≤ T` and that
the next time comes by `τ n + δ` has measure at most `η`. If `δ > 0` and `T ≤ (k + 1) δ`, then
`τ (2 (k + 1)) ≤ T` with measure at most `2 η`. -/
theorem measure_le_two_mul_of_forall_measure_le_add_le {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ ω, Monotone (τ · ω)) {δ T : ℝ≥0} (hδ : 0 < δ) {k : ℕ} (hk : T ≤ (k + 1) * δ)
    {η : ℝ≥0∞} (h : ∀ n, μ {ω | τ n ω ≤ T ∧ τ (n + 1) ω ≤ τ n ω + δ} ≤ η) :
    μ {ω | τ (2 * (k + 1)) ω ≤ T} ≤ 2 * η := by
  classical
  let s (n : ℕ) : Set Ω := {ω | τ n ω ≤ T ∧ τ (n + 1) ω ≤ τ n ω + δ}
  -- If `τ (2 (k + 1)) ≤ T`, then more than `k` of the first `2 (k + 1)` gaps are at most `δ`.
  have hsub : {ω | τ (2 * (k + 1)) ω ≤ T} ⊆
      {ω | k < ((Finset.range (2 * (k + 1))).filter fun n ↦ ω ∈ s n).card} := by
    intro ω hω
    have hfilter : ((Finset.range (2 * (k + 1))).filter fun n ↦ ω ∈ s n) =
        (Finset.range (2 * (k + 1))).filter fun n ↦ τ (n + 1) ω ≤ τ n ω + δ :=
      Finset.filter_congr fun n hn ↦
        and_iff_right (((hτ ω) (Finset.mem_range.1 hn).le).trans hω)
    rw [mem_ofPred_eq, hfilter]
    have hcount := (le_add_of_nonneg_left zero_le).trans <|
      ((hτ ω).add_nsmul_le_add_card_filter_nsmul (δ : WithTop ℝ≥0) (2 * (k + 1))).trans
        (add_le_add hω le_rfl)
    generalize ((Finset.range (2 * (k + 1))).filter fun n ↦ τ (n + 1) ω ≤ τ n ω + δ).card = c
      at hcount ⊢
    have hcount' : ((2 * (k + 1) : ℕ) : ℝ≥0) * δ ≤ ((k + 1 + c : ℕ) : ℝ≥0) * δ := by
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe,
        nsmul_eq_mul, nsmul_eq_mul] at hcount
      grw [hcount, hk]
      push_cast
      rw [add_mul _ (c : ℝ≥0)]
    have := Nat.cast_le.1 (le_of_mul_le_mul_right hcount' hδ)
    omega
  have hk0 : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
  calc μ {ω | τ (2 * (k + 1)) ω ≤ T}
      ≤ (∑ n ∈ Finset.range (2 * (k + 1)), μ (s n)) / (k + 1) :=
        (measure_mono hsub).trans (measure_lt_card_filter_le _ s k)
    _ ≤ (∑ _n ∈ Finset.range (2 * (k + 1)), η) / (k + 1) := by
        gcongr
        exact h _
    _ = 2 * η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [mul_right_comm, ENNReal.mul_div_cancel_right hk0 (by finiteness)]

/-- The càdlàg modulus on `[0, T]` is large only if one of the first `q` oscillation exits up to `T`
is followed by a short gap, or if the exit number `q` happens by time `T`. -/
private theorem measure_le_cadlagModulus_le (hc : ∀ ω, IsCadlag (X · ω)) {T : ℝ≥0} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hrε : ENNReal.ofReal (2 * r) < ε) (δ : ℝ≥0) (q : ℕ) :
    μ {ω | ε ≤ cadlagModulus (X · ω) δ T} ≤ μ {ω | oscillationExit (X · ω) r q ≤ T} +
      ∑ n ∈ Finset.range q, μ {ω | oscillationExit (X · ω) r n ≤ T ∧
        oscillationExit (X · ω) r (n + 1) ≤ oscillationExit (X · ω) r n + δ} := by
  have hsub : {ω | ε ≤ cadlagModulus (X · ω) δ T} ⊆ {ω | oscillationExit (X · ω) r q ≤ T} ∪
      ⋃ n ∈ Finset.range q, {ω | oscillationExit (X · ω) r n ≤ T ∧
        oscillationExit (X · ω) r (n + 1) ≤ oscillationExit (X · ω) r n + δ} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, Finset.mem_range, not_or, not_exists, not_and,
      not_le] at hnot
    refine (hrε.trans_le hω).not_ge ((hc ω).cadlagModulus_le_of_oscillationExit hT hr
      fun n hn ↦ hnot.2 n ?_ hn)
    by_contra! hqn
    exact (hnot.1.trans_le (oscillationExit_mono _ r hqn)).not_ge hn
  exact (measure_mono hsub).trans <| (measure_union_le _ _).trans <|
    add_le_add le_rfl (measure_biUnion_finset_le _ _)

end SingleProcess

section Family

variable {ι E : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  [PseudoMetricSpace E] {μ : ∀ i, Measure (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
  {X : ∀ i, ℝ≥0 → Ω i → E}

/-- Under Aldous's condition, for large `i` an `r`-oscillation exit of `X i` up to time `T` is
followed by another one within time `δ` only with small measure, uniformly in the number of the
exit. -/
private theorem exists_eventually_forall_measure_oscillationExit_le [∀ i, SFinite (μ i)]
    (hX : ∀ i, StronglyAdapted (F i) (X i)) (hc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ N : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ τ : Ω i → ℝ≥0, IsStoppingTime (F i) (fun ω ↦ (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ N) →
        ∀ u ≤ δ, μ i {ω | ε ≤ dist (X i (τ ω + u) ω) (X i (τ ω) ω)} ≤ η)
    (T : ℝ≥0) {r : ℝ} (hr : 0 < r) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, ∀ n, μ i {ω | oscillationExit (X i · ω) r n ≤ T ∧
      oscillationExit (X i · ω) r (n + 1) ≤ oscillationExit (X i · ω) r n + δ} ≤ η := by
  obtain ⟨δ₀, hδ₀, hev⟩ := h (T + 2) (r / 3) (by positivity) (η / 4)
    (ENNReal.div_pos hη.ne' (by finiteness))
  have h4 : 4 * min (δ₀ / 4) 1 ≤ δ₀ := by
    grw [min_le_left]
    rw [mul_div_cancel₀ _ (by norm_num)]
  refine ⟨min (δ₀ / 4) 1, by positivity, hev.mono fun i hi n ↦ ?_⟩
  have hle := (hX i).measure_oscillationExitAfter_le_add_le (μ := μ i) (hc i)
    (δ := min (δ₀ / 4) 1) (N := T + 2) (T := T) (ε := r / 3) (r := r) (η := η / 4)
    (by grw [min_le_right]; simp) (by linarith)
    (fun τ hτ hτN u hu ↦ hi τ hτ hτN u (hu.trans h4))
    ((hX i).isStoppingTime_oscillationExit (hc i) hr n)
  simpa only [oscillationExit_succ, ENNReal.mul_div_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by finiteness)] using hle

/-- **Aldous's condition controls the càdlàg modulus.** Let `X i` be strongly adapted processes with
càdlàg paths. Suppose that for every horizon `N` and all `ε, η > 0` there is a `δ > 0` such that,
for eventually every `i`, all stopping times `τ ≤ N` and all `u ≤ δ`, the increment of `X i` over
`[τ, τ + u]` is at least `ε` with measure at most `η`. Then for every `T > 0` and all `ε, η > 0`
there is a `δ > 0` such that, for eventually every `i`, `w'(X i, δ, T) ≥ ε` with measure at most
`η`. -/
theorem exists_eventually_measure_le_cadlagModulus_le [∀ i, SFinite (μ i)]
    (hX : ∀ i, StronglyAdapted (F i) (X i)) (hc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ N : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l,
      ∀ τ : Ω i → ℝ≥0, IsStoppingTime (F i) (fun ω ↦ (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ N) →
        ∀ u ≤ δ, μ i {ω | ε ≤ dist (X i (τ ω + u) ω) (X i (τ ω) ω)} ≤ η)
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, μ i {ω | ε ≤ cadlagModulus (X i · ω) δ T} ≤ η := by
  obtain ⟨r', -, hr'0, hr'ε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨r, rfl⟩ : ∃ r, r' = 2 * r := ⟨r' / 2, by ring⟩
  have hr : 0 < r := by simpa using hr'0
  -- Outside an event of small measure the exit number `q` happens after `T`. Then `δ₂` is chosen so
  -- small that, outside another such event, none of the first `q` gaps is short.
  obtain ⟨δ₁, hδ₁, hev₁⟩ := exists_eventually_forall_measure_oscillationExit_le hX hc h T hr
    (η := η / 2 / 2) (by simp [hη.ne', pos_iff_ne_zero])
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ₁)
  let q := 2 * (k + 1)
  obtain ⟨δ₂, hδ₂, hev₂⟩ := exists_eventually_forall_measure_oscillationExit_le hX hc h T hr
    (η := η / 2 / q) (ENNReal.div_pos (by simp [hη.ne']) (by finiteness))
  refine ⟨δ₂, hδ₂, (hev₁.and hev₂).mono fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
  have hq : μ i {ω | oscillationExit (X i · ω) r q ≤ T} ≤ 2 * (η / 2 / 2) :=
    measure_le_two_mul_of_forall_measure_le_add_le (fun ω ↦ oscillationExit_mono _ r) hδ₁
      (((div_le_iff₀ hδ₁).1 hk).trans (by gcongr; simp)) hi₁
  calc μ i {ω | ε ≤ cadlagModulus (X i · ω) δ₂ T}
      ≤ 2 * (η / 2 / 2) + ∑ _n ∈ Finset.range q, η / 2 / q :=
        (measure_le_cadlagModulus_le (hc i) hT hr hr'ε δ₂ q).trans <|
          add_le_add hq (Finset.sum_le_sum fun n _ ↦ hi₂ n)
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.mul_div_cancel (by simp) (by finiteness),
          ENNReal.mul_div_cancel (by norm_num) (by finiteness), ENNReal.add_halves]

end Family

section Sequence

variable {E : Type*} {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} [PseudoMetricSpace E]
  {μ : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)} {X : ∀ n, ℝ≥0 → Ω n → E}

/-- **Uniform and sequential forms of Aldous's condition.** For a sequence of processes the
following are equivalent: for every horizon `N`, the increments of `X n` over `[τ, τ + u]` are small
in probability as `n → ∞` and `u → 0`, uniformly over the stopping times `τ ≤ N`; for every sequence
of stopping times `τ n ≤ N` and every sequence of constants `δ n → 0`, the increments of `X n` over
`[τ n, τ n + δ n]` tend to `0` in probability (`TauCeti.TendstoInProbability`). -/
theorem forall_exists_eventually_measure_le_dist_le_iff_forall_tendstoInProbability :
    (∀ N : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ τ : Ω n → ℝ≥0, IsStoppingTime (F n) (fun ω ↦ (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ N) →
        ∀ u ≤ δ, μ n {ω | ε ≤ dist (X n (τ ω + u) ω) (X n (τ ω) ω)} ≤ η) ↔
    ∀ (N : ℝ≥0) (τ : ∀ n, Ω n → ℝ≥0) (δ : ℕ → ℝ≥0),
      (∀ n, IsStoppingTime (F n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) → (∀ n ω, τ n ω ≤ N) →
        Tendsto δ atTop (𝓝 0) →
          TendstoInProbability μ (fun n ω ↦ dist (X n (τ n ω + δ n) ω) (X n (τ n ω) ω))
            atTop 0 := by
  simp only [tendstoInProbability_iff_dist, dist_zero_right, Real.norm_eq_abs, abs_dist]
  refine ⟨fun h N τ δ hτ hτN hδ ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_,
    fun h N ε hε η hη ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, hev⟩ := h N ε hε η hη
    filter_upwards [hev, hδ.eventually_le_const hδ₀] with n hn hδn
    exact hn (τ n) (hτ n) (hτN n) (δ n) hδn
  by_contra! hnot
  -- `bad n δ` says that some stopping time and some delay `u ≤ δ` violate the bound for `X n`.
  let bad (n : ℕ) (δ : ℝ≥0) : Prop := ∃ (τ : Ω n → ℝ≥0) (u : ℝ≥0),
    IsStoppingTime (F n) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, τ ω ≤ N) ∧ u ≤ δ ∧
      η < μ n {ω | ε ≤ dist (X n (τ ω + u) ω) (X n (τ ω) ω)}
  have hbad (k : ℕ) : ∃ᶠ n in atTop, bad n (1 / (k + 1)) :=
    (hnot (1 / (k + 1)) (by positivity)).mono fun n ⟨τ, hτ, hτN, u, hu, hlt⟩ ↦
      ⟨τ, u, hτ, hτN, hu, hlt⟩
  obtain ⟨φ, hφ, hφbad⟩ := extraction_forall_of_frequently hbad
  -- `d` takes the value `1 / (k + 1)` at `φ k` and vanishes elsewhere, so it tends to `0`.
  let d : ℕ → ℝ≥0 := extend φ (fun k ↦ 1 / ((k : ℝ≥0) + 1)) fun _ ↦ 0
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    refine Tendsto.extend_cofinite ?_ φ (pure_le_nhds 0)
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoice (n : ℕ) : ∃ (τ : Ω n → ℝ≥0) (u : ℝ≥0),
      IsStoppingTime (F n) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, τ ω ≤ N) ∧ u ≤ d n ∧
        (bad n (d n) → η < μ n {ω | ε ≤ dist (X n (τ ω + u) ω) (X n (τ ω) ω)}) := by
    by_cases hn : bad n (d n)
    · obtain ⟨τ, u, hτ, hτN, hu, hlt⟩ := hn
      exact ⟨τ, u, hτ, hτN, hu, fun _ ↦ hlt⟩
    · exact ⟨fun _ ↦ 0, 0, isStoppingTime_const (F n) 0, fun _ ↦ zero_le, zero_le,
        fun hn' ↦ (hn hn').elim⟩
  choose τ u hτ hτN hu hlt using hchoice
  have hlim := h N τ u hτ hτN (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ ↦ zero_le) hu) ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_le_const hη)
  have hdφ : d (φ n₀) = 1 / ((n₀ : ℝ≥0) + 1) := hφ.injective.extend_apply _ _ _
  exact (hlt (φ n₀) (hdφ ▸ hφbad n₀)).not_ge (hn₀ (φ n₀) (hφ.id_le n₀))

end Sequence

end TauCeti
