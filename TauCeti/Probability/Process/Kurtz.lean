/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import TauCeti.Topology.Order.Cadlag.Modulus
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.CadlagModulus
import TauCeti.Probability.Process.OscillationExit
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Closure

/-!
# Kurtz's condition and the càdlàg modulus

Let `X i` be processes with càdlàg paths and time `ℝ≥0`, with values in a pseudometric space, each
adapted to its own filtration `F i`, and let `l` be a filter on the index set. Write
`q = min (dist · ·) 1`. *Kurtz's condition* bounds a conditional expectation of the product of a
forward and a backward increment at every deterministic time `t` up to a horizon:
`E[q (X (t + u)) (X t) ^ β * q (X t) (X (t - v)) ^ β | F t] ≤ E[γ δ | F t]` for `u ≤ δ` and
`v ≤ min δ t`, where `∫ γ δ` is small along `l` as `δ → 0`. We prove that, if moreover the initial
increment `q (X δ) (X 0)` is small in the same sense, the càdlàg modulus `w'(X i, δ, T)`
(`TauCeti.cadlagModulus`) is small in probability along `l` as `δ → 0`, for every `T > 0`. This is
the main estimate in Kurtz's criterion for tightness in the Skorokhod space; tightness also needs a
condition on the values at fixed times.

The product allows isolated jumps: a path with a single jump does not move both shortly before `t`
and shortly after `t`. The one-sided condition `E[q (X (t + u)) (X t) ^ β | F t] ≤ E[γ δ | F t]`
is stronger, and it contains the condition on the initial increment.

The measures are finite. No condition such as completeness or right-continuity is put on the
filtrations, and `γ δ` need neither be nonnegative nor integrable; its size is measured by the
integral of its positive part. The exponent satisfies `0 ≤ β`.

## Main statements

* `TauCeti.exists_eventually_measure_le_cadlagModulus_le_of_condExp_mul_le`: Kurtz's condition and
  the condition on the initial increment imply that `w'(X i, δ, T) ≥ ε` has measure at most `η` for
  some `δ > 0` and eventually every `i`.
* `TauCeti.exists_eventually_measure_le_cadlagModulus_le_of_condExp_le`: the same conclusion under
  the one-sided condition alone.

## Proof

The time `t` may be replaced by a stopping time `τ` with countably many values, `t + u` by a time
`S + δ` with `S ≤ τ ≤ S + δ`, and `t - v` by any earlier random time in `[τ - δ, τ)`: decompose over
the values of `S` and `τ`, and over a countable dense set of earlier times. By right-continuity of
the paths this extends to stopping times for the right-continuations of the filtrations. If an
oscillation exit time `σ` is followed by another one within time `δ`, the process is at distance at
least `c` from `X σ` at some time `R ≤ σ + δ`, for some `c > 2 ε`. Then `X (σ + 2 δ)` is away from
`X σ` or from `X R`, and we use the estimate at `τ = σ`, where the process has moved shortly before
`σ`, or at `τ = R`, where it has moved since `σ`. So such exit times are rare, and this bounds `w'`
(`TauCeti.exists_eventually_measure_le_cadlagModulus_le_of_oscillationExit`).

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Lemma 8.4, Theorem 8.6 and Remark 8.7, pp. 135–139.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section SingleProcess

variable {Ω E : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace E] {μ : Measure Ω}
  [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {β ε : ℝ} {γ : Ω → ℝ}

/-- The truncated increments of an adapted process are measurable. -/
private theorem measurable_min_dist_rpow (hX : StronglyAdapted F X) (s t : ℝ≥0) :
    Measurable fun ω ↦ min (dist (X s ω) (X t ω)) 1 ^ β :=
  ((((hX s).mono (F.le s)).dist ((hX t).mono (F.le t))).measurable.min
    measurable_const).pow_const β

/-- The truncated increments of an adapted process are integrable, for a finite measure. -/
private theorem integrable_min_dist_rpow (hX : StronglyAdapted F X) (hβ : 0 ≤ β) (s t : ℝ≥0) :
    Integrable (fun ω ↦ min (dist (X s ω) (X t ω)) 1 ^ β) μ :=
  .of_bound (measurable_min_dist_rpow hX s t).aestronglyMeasurable 1 <| .of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one (by positivity) (min_le_right _ _) hβ

/-- The products of two truncated increments are integrable, for a finite measure. -/
private theorem integrable_min_dist_rpow_mul (hX : StronglyAdapted F X) (hβ : 0 ≤ β)
    (s t t' u : ℝ≥0) : Integrable (fun ω ↦
      min (dist (X s ω) (X t ω)) 1 ^ β * min (dist (X t' ω) (X u ω)) 1 ^ β) μ :=
  (integrable_min_dist_rpow hX hβ s t).mul_bdd (c := 1)
    (measurable_min_dist_rpow hX t' u).aestronglyMeasurable <| .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one (by positivity) (min_le_right _ _) hβ

/-- Kurtz's condition at the times `s`, `t` and `w` bounds the measure of a set `B` of the past at
`t`, on which the increment from `s` to `t` is at least `ε`, intersected with the event that the
increment from `t` to `w` is at least `ε`. -/
private theorem ofReal_mul_measure_inter_le (hX : StronglyAdapted F X) (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {s t w : ℝ≥0} (h : μ[fun ω ↦ min (dist (X w ω) (X t ω)) 1 ^ β *
      min (dist (X t ω) (X s ω)) 1 ^ β | F t] ≤ᵐ[μ] μ[γ | F t]) {B : Set Ω}
    (hB : MeasurableSet[F t] B) (hBs : ∀ ω ∈ B, ε ≤ dist (X t ω) (X s ω)) :
    ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) * μ (B ∩ {ω | ε ≤ dist (X w ω) (X t ω)}) ≤
      ∫⁻ ω in B, ENNReal.ofReal (γ ω) ∂μ := by
  let q (a b : ℝ≥0) (ω : Ω) : ℝ := min (dist (X a ω) (X b ω)) 1 ^ β
  have hq0 (a b : ℝ≥0) (ω : Ω) : 0 ≤ q a b ω := by positivity
  have hεq {a b : ℝ≥0} {ω : Ω} (hω : ε ≤ dist (X a ω) (X b ω)) : min ε 1 ^ β ≤ q a b ω := by
    dsimp only [q]
    gcongr
  have hC : MeasurableSet {ω | ε ≤ dist (X w ω) (X t ω)} := measurableSet_le measurable_const
    (((hX w).mono (F.le w)).dist ((hX t).mono (F.le t))).measurable
  calc ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) * μ (B ∩ {ω | ε ≤ dist (X w ω) (X t ω)})
      = ∫⁻ _ω in B ∩ {ω | ε ≤ dist (X w ω) (X t ω)},
          ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in B ∩ {ω | ε ≤ dist (X w ω) (X t ω)}, ENNReal.ofReal (q w t ω * q t s ω) ∂μ :=
        setLIntegral_mono' ((F.le t _ hB).inter hC) fun ω hω ↦ ENNReal.ofReal_le_ofReal <|
          mul_le_mul (hεq hω.2) (hεq (hBs ω hω.1)) (by positivity) (hq0 _ _ ω)
    _ ≤ ∫⁻ ω in B, ENNReal.ofReal (q w t ω * q t s ω) ∂μ := lintegral_mono_set inter_subset_left
    _ ≤ ∫⁻ ω in B, ENNReal.ofReal (γ ω) ∂μ :=
        TauCeti.MeasureTheory.setLIntegral_ofReal_le_of_condExp_le_condExp (F.le t)
          (integrable_min_dist_rpow_mul hX hβ w t t s)
          (.of_forall fun ω ↦ mul_nonneg (hq0 _ _ ω) (hq0 _ _ ω)) h hB

/-- In `ofReal_mul_measure_inter_le` the time `s` may depend on the path: Kurtz's condition bounds
the measure of the event that the process moves by more than `ε` between some time of `[t - δ, t)`
and `t`, and then by at least `ε` between `t` and `w`. -/
private theorem ofReal_mul_measure_exists_lt_dist_le (hX : StronglyAdapted F X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hβ : 0 ≤ β) (hε : 0 ≤ ε) {δ t w : ℝ≥0}
    (h : ∀ v ≤ min δ t, μ[fun ω ↦ min (dist (X w ω) (X t ω)) 1 ^ β *
      min (dist (X t ω) (X (t - v) ω)) 1 ^ β | F t] ≤ᵐ[μ] μ[γ | F t])
    {A : Set Ω} (hA : MeasurableSet[F t] A) :
    ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) *
        μ (A ∩ {ω | (∃ s < t, t ≤ s + δ ∧ ε < dist (X t ω) (X s ω)) ∧
          ε ≤ dist (X w ω) (X t ω)}) ≤ ∫⁻ ω in A, ENNReal.ofReal (γ ω) ∂μ := by
  set κ := ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β)
  let C : Set Ω := {ω | ε ≤ dist (X w ω) (X t ω)}
  -- By right-continuity the earlier time may be taken in a countable dense set `{d n}`.
  let d := TopologicalSpace.denseSeq ℝ≥0
  let B (n : ℕ) : Set Ω := {ω | ω ∈ A ∧ (d n < t ∧ t ≤ d n + δ) ∧ ε ≤ dist (X t ω) (X (d n) ω)}
  have hempty {n : ℕ} (hn : ¬(d n < t ∧ t ≤ d n + δ)) : B n = ∅ :=
    eq_empty_of_forall_notMem fun ω hω ↦ hn hω.2.1
  have hB (n : ℕ) : MeasurableSet[F t] (B n) := by
    by_cases hn : d n < t ∧ t ≤ d n + δ
    · simp only [B, hn, true_and]
      exact hA.inter (measurableSet_le measurable_const
        ((hX t).dist ((hX (d n)).mono (F.mono hn.1.le))).measurable)
    · simp [hempty hn]
  have hsub : A ∩ {ω | (∃ s < t, t ≤ s + δ ∧ ε < dist (X t ω) (X s ω)) ∧
      ε ≤ dist (X w ω) (X t ω)} ⊆ ⋃ n, disjointed B n ∩ C := by
    rintro ω ⟨hωA, ⟨s, hst, hts, hdist⟩, hωC⟩
    rw [← iUnion_inter, iUnion_disjointed]
    have hev : ∀ᶠ s' in 𝓝[>] s, ε < dist (X t ω) (X s' ω) :=
      (tendsto_const_nhds.dist (hc ω s).tendsto).eventually (lt_mem_nhds hdist)
    obtain ⟨s', ⟨hs', hss', hs't⟩, n, rfl⟩ :=
      (((TopologicalSpace.denseRange_denseSeq ℝ≥0).frequently_mem_nhdsWithin isOpen_Ioi
        (x := s)).and_eventually (hev.and (Ioo_mem_nhdsGT hst))).exists.imp fun _ h ↦ h.symm
    exact ⟨mem_iUnion.2 ⟨n, hωA, ⟨hs't, hts.trans (by gcongr)⟩, hs'.le⟩, hωC⟩
  calc κ * μ (A ∩ {ω | (∃ s < t, t ≤ s + δ ∧ ε < dist (X t ω) (X s ω)) ∧
        ε ≤ dist (X w ω) (X t ω)})
      ≤ κ * ∑' n, μ (disjointed B n ∩ C) := by
        gcongr
        exact (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' n, κ * μ (disjointed B n ∩ C) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, ∫⁻ ω in disjointed B n, ENNReal.ofReal (γ ω) ∂μ := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hn : d n < t ∧ t ≤ d n + δ
        · have hv := h (t - d n) (le_min (tsub_le_iff_left.2 hn.2) tsub_le_self)
          rw [tsub_tsub_cancel_of_le hn.1.le] at hv
          exact ofReal_mul_measure_inter_le hX hβ hε hv (.disjointed hB n)
            fun ω hω ↦ (disjointed_subset B n hω).2.2
        · simp [subset_empty_iff.1 ((disjointed_subset B n).trans_eq (hempty hn))]
    _ = ∫⁻ ω in ⋃ n, disjointed B n, ENNReal.ofReal (γ ω) ∂μ :=
        (lintegral_iUnion (fun n ↦ F.le t _ (.disjointed hB n)) (disjoint_disjointed B) _).symm
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (γ ω) ∂μ := by
        rw [iUnion_disjointed]
        exact lintegral_mono_set (iUnion_subset fun n ω hω ↦ hω.1)

/-- The time `t` may be replaced by a stopping time `τ`, and `w` by `S + δ` for a stopping time `S`
with `S ≤ τ ≤ S + δ`, if both have countable range. -/
private theorem ofReal_mul_measure_le_of_countable_range (hX : StronglyAdapted F X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hβ : 0 ≤ β) (hε : 0 ≤ ε) {δ N : ℝ≥0}
    (h : ∀ t ≤ N, ∀ u ≤ δ, ∀ v ≤ min δ t, μ[fun ω ↦ min (dist (X (t + u) ω) (X t ω)) 1 ^ β *
      min (dist (X t ω) (X (t - v) ω)) 1 ^ β | F t] ≤ᵐ[μ] μ[γ | F t]) {S τ : Ω → ℝ≥0}
    (hS : IsStoppingTime F (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hSc : (range S).Countable) (hτc : (range τ).Countable) (hτN : ∀ ω, τ ω ≤ N) :
    ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) *
        μ {ω | S ω ≤ τ ω ∧ τ ω ≤ S ω + δ ∧
          (∃ s < τ ω, τ ω ≤ s + δ ∧ ε < dist (X (τ ω) ω) (X s ω)) ∧
          ε ≤ dist (X (S ω + δ) ω) (X (τ ω) ω)} ≤ ∫⁻ ω, ENNReal.ofReal (γ ω) ∂μ := by
  set κ := ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β)
  let J : Set (ℝ≥0 × ℝ≥0) := {p ∈ range S ×ˢ range τ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + δ}
  have hJ : J.Countable := (hSc.prod hτc).mono (sep_subset _ _)
  let A (p : ℝ≥0 × ℝ≥0) : Set Ω := {ω | S ω = p.1} ∩ {ω | τ ω = p.2}
  have hA {p : ℝ≥0 × ℝ≥0} (hp : p ∈ J) : MeasurableSet[F p.2] (A p) := by
    have hS' := hS.measurableSet_eq_le hp.2.1
    have hτ' := hτ.measurableSet_eq p.2
    simp only [WithTop.coe_inj] at hS' hτ'
    exact hS'.inter hτ'
  let C (p : ℝ≥0 × ℝ≥0) : Set Ω := {ω | (∃ s < p.2, p.2 ≤ s + δ ∧ ε < dist (X p.2 ω) (X s ω)) ∧
    ε ≤ dist (X (p.1 + δ) ω) (X p.2 ω)}
  have hle {p : ℝ≥0 × ℝ≥0} (hp : p ∈ J) :
      κ * μ (A p ∩ C p) ≤ ∫⁻ ω in A p, ENNReal.ofReal (γ ω) ∂μ := by
    have hAp := hA hp
    obtain ⟨⟨-, ω, hω⟩, hle, hge⟩ := hp
    have hN : p.2 ≤ N := hω ▸ hτN ω
    refine ofReal_mul_measure_exists_lt_dist_le hX hc hβ hε (fun v hv ↦ ?_) hAp
    have hu : p.2 + (p.1 + δ - p.2) = p.1 + δ := add_tsub_cancel_of_le hge
    simpa only [hu] using h p.2 hN (p.1 + δ - p.2) (tsub_le_iff_right.2 (by
      rw [add_comm δ]; gcongr)) v hv
  calc κ * μ {ω | S ω ≤ τ ω ∧ τ ω ≤ S ω + δ ∧
        (∃ s < τ ω, τ ω ≤ s + δ ∧ ε < dist (X (τ ω) ω) (X s ω)) ∧
        ε ≤ dist (X (S ω + δ) ω) (X (τ ω) ω)}
      ≤ κ * μ (⋃ p ∈ J, A p ∩ C p) := by
        gcongr
        rintro ω ⟨h₁, h₂, h₃⟩
        exact mem_iUnion₂.2 ⟨(S ω, τ ω), ⟨⟨mem_range_self ω, mem_range_self ω⟩, h₁, h₂⟩,
          ⟨rfl, rfl⟩, h₃⟩
    _ ≤ κ * ∑' p : J, μ (A p ∩ C p) := by
        gcongr
        exact measure_biUnion_le μ hJ _
    _ = ∑' p : J, κ * μ (A p ∩ C p) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : J, ∫⁻ ω in A p, ENNReal.ofReal (γ ω) ∂μ :=
        tsum_le_tsum fun p ↦ hle p.property
    _ = ∫⁻ ω in ⋃ p ∈ J, A p, ENNReal.ofReal (γ ω) ∂μ :=
        (lintegral_biUnion hJ (fun p hp ↦ F.le _ _ (hA hp)) (fun p _ p' _ hpp' ↦
          disjoint_left.2 fun ω hω hω' ↦ hpp' (Prod.ext (hω.1.symm.trans hω'.1)
            (hω.2.symm.trans hω'.2))) _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (γ ω) ∂μ := setLIntegral_le_lintegral _ _

/-- The bound of `ofReal_mul_measure_le_of_countable_range` for stopping times of the
right-continuation of the filtration, with `S ≤ τ ≤ S + δ` and the later time `S + 2 δ`. The range
is arbitrary and `τ` is bounded. -/
private theorem ofReal_mul_measure_le_of_isStoppingTime_rightCont (hX : StronglyAdapted F X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hβ : 0 ≤ β) (hε : 0 ≤ ε) {δ N : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ t ≤ N, ∀ u ≤ 2 * δ, ∀ v ≤ min (2 * δ) t,
      μ[fun ω ↦ min (dist (X (t + u) ω) (X t ω)) 1 ^ β *
        min (dist (X t ω) (X (t - v) ω)) 1 ^ β | F t] ≤ᵐ[μ] μ[γ | F t]) {S τ : Ω → ℝ≥0}
    (hS : IsStoppingTime F.rightCont (fun ω ↦ (S ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime F.rightCont (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτN : ∀ ω, τ ω + δ ≤ N) :
    ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) *
        μ {ω | S ω ≤ τ ω ∧ τ ω ≤ S ω + δ ∧
          (∃ s < τ ω, τ ω ≤ s + δ ∧ ε < dist (X (τ ω) ω) (X s ω)) ∧
          ε < dist (X (S ω + 2 * δ) ω) (X (τ ω) ω)} ≤ ∫⁻ ω, ENNReal.ofReal (γ ω) ∂μ := by
  obtain ⟨ρ, hρmono, hρc, hρlt, hρstop⟩ :=
    F.exists_seq_monotone_forall_isStoppingTime_of_rightCont
  have hmesh : Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  have hsmall : ∀ᶠ k : ℕ in atTop, ((2 : ℝ≥0) ^ k)⁻¹ ≤ δ := hmesh.eventually_le_const hδ
  have hρtend (t w : ℝ≥0) : Tendsto (fun k ↦ ρ k t + w) atTop (𝓝[>] (t + w)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨.add_const w ?_, .of_forall fun k ↦
      mem_Ioi.2 (by gcongr; exact (hρlt k t).1)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hmesh.const_add t) (fun k ↦ (hρlt k t).1.le) fun k ↦ (hρlt k t).2.le
  rw [← smul_eq_mul, ← smul_apply]
  refine measure_le_of_eventually_mem_of_frequently_measure_le (l := atTop)
    (G := fun k ↦ {ω | ρ k (S ω) ≤ ρ k (τ ω) ∧ ρ k (τ ω) ≤ ρ k (S ω) + 2 * δ ∧
      (∃ s < ρ k (τ ω), ρ k (τ ω) ≤ s + 2 * δ ∧ ε < dist (X (ρ k (τ ω)) ω) (X s ω)) ∧
      ε ≤ dist (X (ρ k (S ω) + 2 * δ) ω) (X (ρ k (τ ω)) ω)})
    (.of_forall ?_) (hsmall.mono fun k hk ↦ ?_).frequently
  · rintro ω ⟨hSτ, hτS, ⟨s, hsτ, hτs, hback⟩, hfwd⟩
    have hXτ : Tendsto (fun k ↦ X (ρ k (τ ω)) ω) atTop (𝓝 (X (τ ω) ω)) :=
      (hc ω (τ ω)).tendsto.comp (by simpa only [add_zero] using hρtend (τ ω) 0)
    have hXS : Tendsto (fun k ↦ X (ρ k (S ω) + 2 * δ) ω) atTop (𝓝 (X (S ω + 2 * δ) ω)) :=
      (hc ω (S ω + 2 * δ)).tendsto.comp (hρtend (S ω) (2 * δ))
    filter_upwards [hsmall, (hXτ.dist tendsto_const_nhds).eventually (lt_mem_nhds hback),
      (hXS.dist hXτ).eventually (lt_mem_nhds hfwd)] with k hk hkback hkfwd
    have hτk {a : ℝ≥0} (ha : τ ω ≤ a + δ) : ρ k (τ ω) ≤ a + 2 * δ :=
      calc ρ k (τ ω) ≤ τ ω + (2 ^ k)⁻¹ := (hρlt k _).2.le
        _ ≤ a + δ + δ := add_le_add ha hk
        _ = a + 2 * δ := by ring
    exact ⟨hρmono k hSτ, (hτk hτS).trans (by gcongr; exact (hρlt k _).1.le),
      ⟨s, hsτ.trans (hρlt k _).1, hτk hτs, hkback⟩, hkfwd.le⟩
  · rw [smul_apply, smul_eq_mul]
    exact ofReal_mul_measure_le_of_countable_range hX hc hβ hε h (hρstop k S hS) (hρstop k τ hτ)
      ((hρc k).mono (range_comp_subset_range S (ρ k)))
      ((hρc k).mono (range_comp_subset_range τ (ρ k)))
      fun ω ↦ ((hρlt k _).2.le.trans (by gcongr)).trans (hτN ω)

/-- **Crowded oscillation exits are rare.** Under Kurtz's condition, the integral of the positive
part of `γ` and the measure of the event that the initial increment over `[0, 2 δ]` is at least `ε`
bound the measure of the following event: the `r`-oscillation exit time number `n` is a time `t ≤ N`
followed by another one within time `δ`, and `t = 0` or the process moves by at least `r / 2`
between some time of `[t - δ, t)` and `t`. -/
private theorem ofReal_mul_measure_oscillationExit_le (hX : StronglyAdapted F X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hβ : 0 ≤ β) (hε : 0 < ε) {r : ℝ} (hεr : 2 * ε < r) {δ N : ℝ≥0}
    (hδ : 0 < δ) (h : ∀ t ≤ N + 2 * δ, ∀ u ≤ 2 * δ, ∀ v ≤ min (2 * δ) t,
      μ[fun ω ↦ min (dist (X (t + u) ω) (X t ω)) 1 ^ β *
        min (dist (X t ω) (X (t - v) ω)) 1 ^ β | F t] ≤ᵐ[μ] μ[γ | F t]) (n : ℕ) :
    ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) *
        μ {ω | ∃ t : ℝ≥0, oscillationExit (X · ω) r n = t ∧ t ≤ N ∧
          oscillationExit (X · ω) r (n + 1) ≤ ((t + δ : ℝ≥0) : WithTop ℝ≥0) ∧
          (t = 0 ∨ ∃ s < t, t ≤ s + δ ∧ r / 2 ≤ dist (X s ω) (X t ω))} ≤
      ∫⁻ ω, ENNReal.ofReal (γ ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (γ ω) ∂μ +
        ENNReal.ofReal (min ε 1 ^ β * min ε 1 ^ β) *
          μ {ω | ε ≤ dist (X (2 * δ) ω) (X 0 ω)} := by
  have hr : 0 < r := by linarith
  have hrc (ω : Ω) := (hc ω).isRightContinuous
  obtain ⟨c, hεc, hcr⟩ := exists_between hεr
  obtain ⟨S, R, hS, hR, hSN, hRN, hSR⟩ :=
    hX.exists_isStoppingTime_rightCont_of_oscillationExitAfter_le hc hcr
      (hX.isStoppingTime_oscillationExit hc hr n) N (N + δ)
  have hS' : IsStoppingTime F.rightCont fun ω ↦ (S ω : WithTop ℝ≥0) :=
    fun i ↦ F.le_rightCont i _ (hS i)
  have hSbd := ofReal_mul_measure_le_of_isStoppingTime_rightCont hX hrc hβ hε.le hδ h hS' hS'
    fun ω ↦ add_le_add (hSN ω) (le_mul_of_one_le_left' one_le_two)
  have hRbd := ofReal_mul_measure_le_of_isStoppingTime_rightCont hX hrc hβ hε.le hδ h hS' hR
    fun ω ↦ (add_le_add (hRN ω) le_rfl).trans_eq (by ring)
  refine le_trans ?_ (add_le_add (add_le_add hSbd hRbd) le_rfl)
  rw [← mul_add, ← mul_add]
  grw [← measure_union_le, ← measure_union_le]
  refine mul_le_mul_right (measure_mono ?_) _
  rintro ω ⟨t, ht, htN, hnext, hback⟩
  rw [oscillationExit_succ, ht] at hnext
  obtain ⟨hSt, htR, hRt, hdist⟩ := hSR ω t (t + δ) ht htN (by gcongr) hnext
  by_cases hfwd : ε < dist (X (t + 2 * δ) ω) (X t ω)
  · obtain rfl | ⟨s, hst, hts, hsd⟩ := hback
    · exact .inr (by simpa only [zero_add, mem_ofPred_eq] using hfwd.le)
    · refine .inl (.inl ?_)
      simp only [mem_ofPred_eq, hSt]
      exact ⟨le_rfl, le_self_add, ⟨s, hst, hts, by rw [dist_comm]; linarith⟩, hfwd⟩
  · have htR' : t < R ω := htR.lt_of_ne fun h ↦ by
      rw [← h, dist_self] at hdist
      linarith
    refine .inl (.inr ?_)
    simp only [mem_ofPred_eq, hSt]
    refine ⟨htR, hRt, ⟨t, htR', hRt, by linarith⟩, ?_⟩
    linarith [dist_triangle_left (X (R ω) ω) (X t ω) (X (t + 2 * δ) ω)]

end SingleProcess

section Family

variable {ι E : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  [PseudoMetricSpace E] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
  {F : ∀ i, Filtration ℝ≥0 (m i)} {X : ∀ i, ℝ≥0 → Ω i → E}

/-- **Kurtz's condition controls the càdlàg modulus.** Let `X i` be strongly adapted processes with
càdlàg paths under finite measures, and write `q = min (dist · ·) 1`. Suppose that for every horizon
`T` there are `β ≥ 0` and real functions `γ δ i` such that

* for all small `δ > 0`, eventually every `i` and all `t ≤ T`, `u ≤ δ` and `v ≤ min δ t`, the bound
  `E[q (X i (t + u)) (X i t) ^ β * q (X i t) (X i (t - v)) ^ β | F i t] ≤ E[γ δ i | F i t]` holds
  almost everywhere; and
* the upper limit along `l` of the integral of the positive part of `γ δ i` tends to `0` as `δ → 0`.

Suppose also that for some real `β₀` the upper limit along `l` of the integral of
`q (X i δ) (X i 0) ^ β₀` tends to `0` as `δ → 0`. Then for every `T > 0` and all `ε, η > 0` there is
a `δ > 0` such that, for eventually every `i`, `w'(X i, δ, T) ≥ ε` with measure at most `η`. -/
theorem exists_eventually_measure_le_cadlagModulus_le_of_condExp_mul_le
    (hX : ∀ i, StronglyAdapted (F i) (X i)) (hc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ T : ℝ≥0, ∃ β : ℝ, 0 ≤ β ∧ ∃ γ : ℝ≥0 → ∀ i, Ω i → ℝ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ᶠ i in l, ∀ t ≤ T, ∀ u ≤ δ, ∀ v ≤ min δ t,
        (μ i)[fun ω ↦ min (dist (X i (t + u) ω) (X i t ω)) 1 ^ β *
          min (dist (X i t ω) (X i (t - v) ω)) 1 ^ β | F i t] ≤ᵐ[μ i] (μ i)[γ δ i | F i t]) ∧
      Tendsto (fun δ ↦ limsup (fun i ↦ ∫⁻ ω, ENNReal.ofReal (γ δ i ω) ∂μ i) l) (𝓝[>] 0) (𝓝 0))
    {β₀ : ℝ}
    (h₀ : Tendsto (fun δ ↦ limsup (fun i ↦
      ∫⁻ ω, ENNReal.ofReal (min (dist (X i δ ω) (X i 0 ω)) 1 ^ β₀) ∂μ i) l) (𝓝[>] 0) (𝓝 0))
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, μ i {ω | ε ≤ cadlagModulus (X i · ω) δ T} ≤ η := by
  refine exists_eventually_measure_le_cadlagModulus_le_of_oscillationExit hc
    (fun N r hr η hη ↦ ?_) hT hε hη
  -- A limsup tending to `0` gives, for small `δ`, eventual bounds by any positive constant.
  have hsmall {f : ℝ≥0 → ι → ℝ≥0∞} (hf : Tendsto (fun δ ↦ limsup (f δ) l) (𝓝[>] 0) (𝓝 0))
      {b : ℝ≥0∞} (hb : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ᶠ i in l, f δ i ≤ b :=
    (hf.eventually_lt_const hb).mono fun δ hδ ↦
      (eventually_lt_of_limsup_lt hδ).mono fun _ ↦ le_of_lt
  -- The exponent of the initial increments may be replaced by its absolute value.
  have h₀' : Tendsto (fun δ ↦ limsup (fun i ↦ ∫⁻ ω, ENNReal.ofReal
      (min (dist (X i δ ω) (X i 0 ω)) 1 ^ |β₀|) ∂μ i) l) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ ↦ zero_le) fun δ ↦
      limsup_le_limsup <| .of_forall fun i ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <|
        Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity) (min_le_right _ _) (le_abs_self β₀)
          fun _ h ↦ by simpa using h
  obtain ⟨β, hβ, γ, hγ, hγ0⟩ := h (N + 2)
  set κ := ENNReal.ofReal (min (r / 4) 1 ^ β * min (r / 4) 1 ^ β)
  set κ₀ := ENNReal.ofReal (min (r / 4) 1 ^ |β₀|)
  have hκ : 0 < κ := ENNReal.ofReal_pos.2 (by positivity)
  have hκ₀ : 0 < κ₀ := ENNReal.ofReal_pos.2 (by positivity)
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨Δ, ⟨⟨hΔγ, hΔI⟩, hΔ₀⟩, hΔ0, hΔ2⟩ :=
    (((hγ.and (hsmall hγ0 (ENNReal.half_pos (ENNReal.mul_pos hκ.ne' hη2.ne').ne'))).and
      (hsmall h₀' (ENNReal.mul_pos hκ₀.ne' hη2.ne'))).and (Ioc_mem_nhdsGT two_pos)).exists
  have hΔ : 2 * (Δ / 2) = Δ := mul_div_cancel₀ _ two_ne_zero
  refine ⟨Δ / 2, half_pos hΔ0, (hΔγ.and (hΔI.and hΔ₀)).mono fun i ⟨hi, hI, hI₀⟩ n ↦ ?_⟩
  have hinit : μ i {ω | r / 4 ≤ dist (X i Δ ω) (X i 0 ω)} ≤ η / 2 := by
    refine (ENNReal.mul_le_mul_iff_right hκ₀.ne' ENNReal.ofReal_ne_top).1 (le_trans ?_ hI₀)
    refine le_trans ?_ (mul_meas_ge_le_lintegral
      (measurable_min_dist_rpow (hX i) Δ 0).ennreal_ofReal κ₀)
    gcongr with ω
    intro hω
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hmain := ofReal_mul_measure_oscillationExit_le (hX i) (hc i) hβ (ε := r / 4) (by positivity)
    (r := r) (by linarith) (N := N) (half_pos hΔ0) (by
      rw [hΔ]
      exact fun t ht ↦ hi t (ht.trans (by gcongr))) n
  rw [hΔ] at hmain
  refine (ENNReal.mul_le_mul_iff_right hκ.ne' ENNReal.ofReal_ne_top).1 (hmain.trans ?_)
  calc _ ≤ κ * (η / 2) / 2 + κ * (η / 2) / 2 + κ * (η / 2) := by gcongr
    _ = κ * η := by rw [ENNReal.add_halves, ← mul_add, ENNReal.add_halves]

/-- **The one-sided form of Kurtz's condition.** In
`TauCeti.exists_eventually_measure_le_cadlagModulus_le_of_condExp_mul_le` it is enough that the
forward increments alone satisfy `E[q (X i (t + u)) (X i t) ^ β | F i t] ≤ E[γ δ i | F i t]`. The
condition on the initial increments then follows, and is not assumed. -/
theorem exists_eventually_measure_le_cadlagModulus_le_of_condExp_le
    (hX : ∀ i, StronglyAdapted (F i) (X i)) (hc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ T : ℝ≥0, ∃ β : ℝ, 0 ≤ β ∧ ∃ γ : ℝ≥0 → ∀ i, Ω i → ℝ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ᶠ i in l, ∀ t ≤ T, ∀ u ≤ δ,
        (μ i)[fun ω ↦ min (dist (X i (t + u) ω) (X i t ω)) 1 ^ β | F i t] ≤ᵐ[μ i]
          (μ i)[γ δ i | F i t]) ∧
      Tendsto (fun δ ↦ limsup (fun i ↦ ∫⁻ ω, ENNReal.ofReal (γ δ i ω) ∂μ i) l) (𝓝[>] 0) (𝓝 0))
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, μ i {ω | ε ≤ cadlagModulus (X i · ω) δ T} ≤ η := by
  obtain ⟨β₀, hβ₀, γ₀, hγ₀, hlim₀⟩ := h 0
  refine exists_eventually_measure_le_cadlagModulus_le_of_condExp_mul_le hX hc (fun T ↦ ?_)
    (β₀ := β₀) (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim₀
      (.of_forall fun _ ↦ zero_le) ?_) hT hε hη
  · obtain ⟨β, hβ, γ, hγ, hlim⟩ := h T
    refine ⟨β, hβ, γ, hγ.mono fun δ hδ ↦ hδ.mono fun i hi t ht u hu v _ ↦ ?_, hlim⟩
    exact (condExp_mono (integrable_min_dist_rpow_mul (hX i) hβ _ _ _ _)
      (integrable_min_dist_rpow (hX i) hβ _ _) (.of_forall fun ω ↦
        mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one (by positivity) (min_le_right _ _) hβ))).trans (hi t ht u hu)
  · filter_upwards [hγ₀] with δ hδ
    refine limsup_le_limsup (hδ.mono fun i hi ↦ ?_)
    simpa only [zero_add, setLIntegral_univ] using
      TauCeti.MeasureTheory.setLIntegral_ofReal_le_of_condExp_le_condExp ((F i).le 0)
        (integrable_min_dist_rpow (hX i) hβ₀ _ _) (.of_forall fun ω ↦ by positivity)
        (hi 0 le_rfl δ le_rfl) .univ

end Family

end TauCeti
