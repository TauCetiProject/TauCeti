/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Topology.Order.Cadlag.Modulus
import TauCeti.Algebra.Order.Monoid.GapCount
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# The càdlàg modulus of random paths

Let `X i` be processes with càdlàg paths and time `ℝ≥0`, with values in a pseudometric space, and
let `l` be a filter on the index set. We give a condition on the oscillation exit times
(`TauCeti.oscillationExit`) of the `X i` under which their càdlàg modulus `w'(X i, δ, T)`
(`TauCeti.cadlagModulus`) is small in probability along `l` as `δ → 0`.

Two exit times that are close to each other need not make the modulus large. A path may drift slowly
up to an exit time and jump soon after it, and a partition may then skip this exit time. What must
be rare is an exit time `t` which is followed by another one within time `δ` while the path also
moves during the time `δ` before `t`. At `t = 0` there is no time before `t`, and an exit soon after
`0` must be rare.

The condition involves no filtration. For adapted processes it is deduced from conditions on the
increments after stopping times, or on conditional expectations of increments.

## Main statements

* `TauCeti.exists_eventually_measure_le_cadlagModulus_le_of_oscillationExit`: if such exit times are
  rare, then `w'(X i, δ, T) ≥ ε` has measure at most `η` for some `δ > 0` and eventually every `i`.
* `TauCeti.measure_le_two_mul_of_forall_measure_le_add_le`: a nondecreasing sequence of random times
  whose gaps are rarely short has few terms in `[0, T]`, except with small measure.

## Proof

Among three successive exit times that lie within time `δ`, the middle one is close to the next one
and the path moves shortly before it. So the exit times of even index rarely have short gaps. If the
one of number `2 (k + 1)` among them happens by time `T ≤ (k + 1) δ`, more than `k` of the gaps
before it are at most `δ`, which is rare by Markov's inequality. With few exits, and none of the
kind above, a partition close to the one by the exits bounds `w'`
(`IsCadlag.cadlagModulus_le_of_oscillationExit_or_dist_lt`).

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Section 8, where the partition points are chosen between two exit times in a different
  way.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section SingleProcess

variable {Ω E : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace E] {μ : Measure Ω}
  {X : ℝ≥0 → Ω → E}

/-- **A sequence of random times with rare short gaps leaves `[0, T]` quickly.** Let `τ` be a
nondecreasing sequence of random times such that, for each `n`, the event that `τ n ≤ T` and that
the next time comes by `τ n + δ` has measure at most `η`. If `T ≤ (k + 1) δ`, then
`τ (2 (k + 1)) ≤ T` with measure at most `2 η`. -/
theorem measure_le_two_mul_of_forall_measure_le_add_le {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ ω, Monotone (τ · ω)) {δ T : ℝ≥0} {k : ℕ} (hk : T ≤ (k + 1) * δ)
    {η : ℝ≥0∞} (h : ∀ n, μ {ω | τ n ω ≤ T ∧ τ (n + 1) ω ≤ τ n ω + δ} ≤ η) :
    μ {ω | τ (2 * (k + 1)) ω ≤ T} ≤ 2 * η := by
  classical
  obtain rfl | hδ := eq_zero_or_pos δ
  -- If `δ = 0`, then `T = 0`, and the first two times are `0` on the event.
  · obtain rfl : T = 0 := by simpa using hk
    refine (measure_mono fun ω hω ↦ ?_).trans ((h 0).trans (le_mul_of_one_le_left' one_le_two))
    have hle {n : ℕ} (hn : n ≤ 2 * (k + 1)) : τ n ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      (hτ ω hn).trans hω
    exact ⟨hle zero_le, (hle (by omega)).trans zero_le⟩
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

/-- The event that the exit time number `n` is a time `t ≤ N` which is followed by another exit time
within time `δ`, while `t = 0` or the path moves by at least `r / 2` during the time `δ` before
`t`. -/
private def crowdedExit (X : ℝ≥0 → Ω → E) (r : ℝ) (N δ : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, oscillationExit (X · ω) r n = t ∧ t ≤ N ∧
    oscillationExit (X · ω) r (n + 1) ≤ ((t + δ : ℝ≥0) : WithTop ℝ≥0) ∧
    (t = 0 ∨ ∃ s < t, t ≤ s + δ ∧ r / 2 ≤ dist (X s ω) (X t ω))}

private theorem mem_crowdedExit {r : ℝ} {N δ : ℝ≥0} {n : ℕ} {ω : Ω} :
    ω ∈ crowdedExit X r N δ n ↔ ∃ t : ℝ≥0, oscillationExit (X · ω) r n = t ∧ t ≤ N ∧
      oscillationExit (X · ω) r (n + 1) ≤ ((t + δ : ℝ≥0) : WithTop ℝ≥0) ∧
      (t = 0 ∨ ∃ s < t, t ≤ s + δ ∧ r / 2 ≤ dist (X s ω) (X t ω)) := Iff.rfl

private theorem crowdedExit_mono {r : ℝ} {N N' δ δ' : ℝ≥0} (hN : N ≤ N') (hδ : δ ≤ δ') (n : ℕ) :
    crowdedExit X r N δ n ⊆ crowdedExit X r N' δ' n := by
  intro ω hω
  obtain ⟨t, ht, htN, hnext, hpast⟩ := mem_crowdedExit.1 hω
  refine mem_crowdedExit.2 ⟨t, ht, htN.trans hN, hnext.trans (WithTop.coe_le_coe.2 (by gcongr)),
    hpast.imp_right ?_⟩
  exact fun ⟨s, hs, hts, hdist⟩ ↦ ⟨s, hs, hts.trans (by gcongr), hdist⟩

/-- Among three successive exit times within time `δ`, the middle one is crowded. -/
private theorem setOf_oscillationExit_add_two_le_subset (hc : ∀ ω, IsCadlag (X · ω)) {r : ℝ}
    (hr : 0 < r) (N δ : ℝ≥0) (n : ℕ) :
    {ω | oscillationExit (X · ω) r n ≤ N ∧
      oscillationExit (X · ω) r (n + 2) ≤ oscillationExit (X · ω) r n + δ} ⊆
      crowdedExit X r (N + δ) δ (n + 1) := by
  rintro ω ⟨hN, hle⟩
  obtain ⟨s, hs, hsN⟩ := WithTop.le_coe_iff.1 hN
  rw [hs, ← WithTop.coe_add] at hle
  obtain ⟨t, ht, hts⟩ := WithTop.le_coe_iff.1 ((oscillationExit_mono _ r (Nat.le_succ _)).trans hle)
  obtain ⟨u, hu, hdist⟩ := (hc ω).exists_half_le_dist_of_oscillationExitAfter_eq_coe hr
    (u := s) (t := t) (by rw [← hs, ← oscillationExit_succ, ht])
  have hst : s ≤ t := hu.1.trans hu.2.le
  exact mem_crowdedExit.2 ⟨t, ht, hts.trans (by gcongr), hle.trans (WithTop.coe_le_coe.2
    (by gcongr)), .inr ⟨u, hu.2, hts.trans (by gcongr; exact hu.1), hdist⟩⟩

/-- The càdlàg modulus on `[0, T]` is large only if one of the first `q` exit times is crowded, or
if the exit time number `q` comes early. -/
private theorem measure_le_cadlagModulus_le (hc : ∀ ω, IsCadlag (X · ω)) {T N : ℝ≥0} (hT : 0 < T)
    {r : ℝ} {ε : ℝ≥0∞} (hrε : ENNReal.ofReal (2 * r) < ε) {δ : ℝ≥0}
    (hN : T + 2 * δ ≤ N) (q : ℕ) :
    μ {ω | ε ≤ cadlagModulus (X · ω) δ T} ≤ μ {ω | oscillationExit (X · ω) r q ≤ N} +
      ∑ n ∈ Finset.range q, μ (crowdedExit X r N (2 * δ) n) := by
  have hsub : {ω | ε ≤ cadlagModulus (X · ω) δ T} ⊆ {ω | oscillationExit (X · ω) r q ≤ N} ∪
      ⋃ n ∈ Finset.range q, crowdedExit X r N (2 * δ) n := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, Finset.mem_range, not_or, not_exists,
      not_le] at hnot
    refine (hrε.trans_le hω).not_ge
      ((hc ω).cadlagModulus_le_of_oscillationExit_or_dist_lt hT fun n t ht htT ↦ ?_)
    have htN : t ≤ N := htT.le.trans hN
    have hnq : n < q := by
      by_contra! hqn
      exact ((hnot.1.trans_le (oscillationExit_mono _ r hqn)).trans_eq ht).not_ge
        (WithTop.coe_le_coe.2 htN)
    by_contra! hcrowd
    exact hnot.2 n hnq
      (mem_crowdedExit.2 ⟨t, ht, htN, hcrowd.1, (eq_zero_or_pos t).imp_right hcrowd.2⟩)
  exact (measure_mono hsub).trans <| (measure_union_le _ _).trans <|
    add_le_add le_rfl (measure_biUnion_finset_le _ _)

end SingleProcess

section Family

variable {ι E : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  [PseudoMetricSpace E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, ℝ≥0 → Ω i → E}

/-- **Oscillation exit times control the càdlàg modulus.** Let `X i` be processes with càdlàg paths.
Suppose that for every horizon `N` and all `r, η > 0` there is a `δ > 0` such that, for eventually
every `i` and for every `n`, the following event has measure at most `η`: the `r`-oscillation exit
time number `n` of `X i` is a time `t ≤ N`, the next one comes by time `t + δ`, and either `t = 0`
or `X i` moves by at least `r / 2` between some time of `[t - δ, t)` and `t`. Then for every `T > 0`
and all `ε, η > 0` there is a `δ > 0` such that, for eventually every `i`, `w'(X i, δ, T) ≥ ε` with
measure at most `η`. -/
theorem exists_eventually_measure_le_cadlagModulus_le_of_oscillationExit
    (hc : ∀ i ω, IsCadlag (X i · ω))
    (h : ∀ N : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, ∀ n,
      μ i {ω | ∃ t : ℝ≥0, oscillationExit (X i · ω) r n = t ∧ t ≤ N ∧
        oscillationExit (X i · ω) r (n + 1) ≤ ((t + δ : ℝ≥0) : WithTop ℝ≥0) ∧
        (t = 0 ∨ ∃ s < t, t ≤ s + δ ∧ r / 2 ≤ dist (X i s ω) (X i t ω))} ≤ η)
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in l, μ i {ω | ε ≤ cadlagModulus (X i · ω) δ T} ≤ η := by
  obtain ⟨r', -, hr'0, hr'ε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨r, rfl⟩ : ∃ r, r' = 2 * r := ⟨r' / 2, by ring⟩
  have hr : 0 < r := by simpa using hr'0
  have h' (N : ℝ≥0) (η : ℝ≥0∞) (hη : 0 < η) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ i in l, ∀ n,
      μ i (crowdedExit (X i) r N δ n) ≤ η := by
    obtain ⟨δ, hδ, hev⟩ := h N r hr η hη
    exact ⟨min δ 1, by positivity, min_le_right _ _, hev.mono fun i hi n ↦
      (measure_mono fun _ hω ↦ mem_crowdedExit.1
        (crowdedExit_mono le_rfl (min_le_left _ _) n hω)).trans (hi n)⟩
  -- Outside an event of small measure the exit time number `q` comes after `T + 1`. Then `δ₂` is
  -- chosen so small that, outside another such event, none of the first `q` exit times is crowded.
  obtain ⟨δ₁, hδ₁, hδ₁1, hev₁⟩ := h' (T + 1 + 1) (η / 2 / 2) (by simp [hη.ne', pos_iff_ne_zero])
  obtain ⟨k, hk⟩ := exists_nat_ge ((T + 1) / δ₁)
  let q := 2 * (2 * (k + 1))
  obtain ⟨δ₂, hδ₂, hδ₂1, hev₂⟩ := h' (T + 1) (η / 2 / q)
    (ENNReal.div_pos (by simp [hη.ne']) (by finiteness))
  refine ⟨δ₂ / 2, by positivity, (hev₁.and hev₂).mono fun i ⟨hi₁, hi₂⟩ ↦ ?_⟩
  have h2 : 2 * (δ₂ / 2) = δ₂ := mul_div_cancel₀ _ two_ne_zero
  have hq : μ i {ω | oscillationExit (X i · ω) r q ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0)} ≤
      2 * (η / 2 / 2) :=
    measure_le_two_mul_of_forall_measure_le_add_le
      (τ := fun n ω ↦ oscillationExit (X i · ω) r (2 * n))
      (fun ω ↦ (oscillationExit_mono _ r).comp fun _ _ hmn ↦ by gcongr)
      (((div_le_iff₀ hδ₁).1 hk).trans (by gcongr; simp)) fun n ↦
        (measure_mono <|
          (setOf_oscillationExit_add_two_le_subset (hc i) hr (T + 1) δ₁ (2 * n)).trans
            (crowdedExit_mono (by gcongr) le_rfl _)).trans (hi₁ (2 * n + 1))
  calc μ i {ω | ε ≤ cadlagModulus (X i · ω) (δ₂ / 2) T}
      ≤ 2 * (η / 2 / 2) + ∑ _n ∈ Finset.range q, η / 2 / q :=
        (measure_le_cadlagModulus_le (hc i) hT hr'ε (by rw [h2]; gcongr) q).trans <|
          add_le_add hq (Finset.sum_le_sum fun n _ ↦ h2.symm ▸ hi₂ n)
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.mul_div_cancel (by simp) (by finiteness),
          ENNReal.mul_div_cancel (by norm_num) (by finiteness), ENNReal.add_halves]

end Family

end TauCeti
