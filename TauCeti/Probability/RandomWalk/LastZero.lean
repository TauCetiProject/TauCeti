/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.RandomWalk.Ballot
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The last zero of a random walk

For a walk with steps `ξ` and position `S m = partialSum ξ m`, the last zero up to time `n`,
`lastZero ξ n ω`, is the largest time `m ≤ n` with `S m ω = 0`. The walk starts at `0`, so such a
time exists.

The last zero up to time `a + m` is `a` exactly when the walk is at `0` at time `a` and the walk
started afresh at time `a` avoids `0` at times `1, ..., m`. For independent steps these two events
are independent. For the simple random walk the second one has, by the avoiding-zero identity, the
probability of a return to `0`, which gives the law of the last zero:

  `P(lastZero ξ (2 * n) = 2 * k) = u (2 * k) * u (2 * (n - k))` for `k ≤ n`,

where `u (2 * j) = P(S (2 * j) = 0) = C(2 * j, j) / 4 ^ j`. This is the discrete arcsine law. The
law is symmetric about `n`, and almost surely the last zero is even.

## Main statements

* `TauCeti.Probability.lastZero`: the last zero of a walk up to a given time.
* `TauCeti.Probability.lastZero_eq_iff`: its characterization as the time at which the walk is at
  `0` for the last time before the horizon.
* `TauCeti.Probability.measure_lastZero_add_eq_mul`: for independent steps, the probability that
  the last zero up to time `a + m` is `a` factors through the shifted walk.
* `TauCeti.Probability.IsSimpleRandomWalk.measure_lastZero_eq`: the law of the last zero of a
  simple random walk.
* `TauCeti.Probability.IsSimpleRandomWalk.ae_even_lastZero`: the last zero is almost surely even.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Lemma 4.9.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

section Defs

variable {Ω β : Type*} [AddCommMonoid β] [DecidableEq β] {ξ : ℕ → Ω → β} {n m j : ℕ} {ω : Ω}

/-- The last zero up to time `n` of the walk with steps `ξ`: the largest time `m ≤ n` at which the
position `partialSum ξ m ω` is `0`. It is the largest element of a finite set of times that
contains `0`, since the walk starts at `0`. -/
def lastZero (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) : ℕ :=
  Nat.findGreatest (fun m ↦ partialSum ξ m ω = 0) n

/-- The last zero up to time `n` is at most `n`. -/
theorem lastZero_le (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) : lastZero ξ n ω ≤ n :=
  Nat.findGreatest_le n

/-- The walk is at `0` at its last zero. -/
@[simp]
theorem partialSum_lastZero (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    partialSum ξ (lastZero ξ n ω) ω = 0 :=
  Nat.findGreatest_spec (P := fun m ↦ partialSum ξ m ω = 0) (Nat.zero_le n) (by simp)

/-- Every zero of the walk up to time `n` is at most the last zero. -/
theorem le_lastZero (hm : m ≤ n) (h : partialSum ξ m ω = 0) : m ≤ lastZero ξ n ω :=
  Nat.le_findGreatest hm h

/-- After its last zero up to time `n`, the walk is not at `0` up to time `n`. -/
theorem partialSum_ne_zero_of_lastZero_lt (hj : lastZero ξ n ω < j) (hjn : j ≤ n) :
    partialSum ξ j ω ≠ 0 :=
  Nat.findGreatest_is_greatest hj hjn

/-- The last zero up to time `0` is `0`. -/
@[simp]
theorem lastZero_zero (ξ : ℕ → Ω → β) (ω : Ω) : lastZero ξ 0 ω = 0 :=
  Nat.findGreatest_zero

/-- The last zero up to time `n` is `m` if and only if `m ≤ n`, the walk is at `0` at time `m`,
and it is not at `0` at the times in `(m, n]`. -/
theorem lastZero_eq_iff :
    lastZero ξ n ω = m ↔
      m ≤ n ∧ partialSum ξ m ω = 0 ∧ ∀ j ∈ Ioc m n, partialSum ξ j ω ≠ 0 := by
  refine ⟨?_, fun ⟨hm, h0, hne⟩ ↦ le_antisymm ?_ (le_lastZero hm h0)⟩
  · rintro rfl
    exact ⟨lastZero_le .., partialSum_lastZero .., fun j hj ↦
      partialSum_ne_zero_of_lastZero_lt (mem_Ioc.1 hj).1 (mem_Ioc.1 hj).2⟩
  · by_contra hlt
    exact hne _ (mem_Ioc.2 ⟨not_le.1 hlt, lastZero_le ..⟩) (partialSum_lastZero ..)

/-- The last zero up to time `n` depends only on the steps before time `n`. -/
theorem lastZero_congr {ξ' : ℕ → Ω → β} (h : ∀ i < n, ξ i ω = ξ' i ω) :
    lastZero ξ n ω = lastZero ξ' n ω := by
  have hS {m : ℕ} (hm : m ≤ n) : partialSum ξ m ω = partialSum ξ' m ω := by
    simp only [partialSum_apply]
    exact sum_congr rfl fun i hi ↦ h i (by simp only [mem_range] at hi; omega)
  exact le_antisymm
    (le_lastZero (lastZero_le ..) ((hS (lastZero_le ..)).symm.trans (partialSum_lastZero ..)))
    (le_lastZero (lastZero_le ..) ((hS (lastZero_le ..)).trans (partialSum_lastZero ..)))

/-- The last zero up to time `a + m` is `a` if and only if the walk is at `0` at time `a` and the
walk with the steps from time `a` on avoids `0` at times `1, ..., m`. -/
theorem lastZero_add_eq_iff {a : ℕ} :
    lastZero ξ (a + m) ω = a ↔
      partialSum ξ a ω = 0 ∧ ∀ j ∈ Icc 1 m, partialSum (fun i ↦ ξ (a + i)) j ω ≠ 0 := by
  -- The position at time `a + j` is the position at time `a` plus that of the shifted walk.
  have hshift (j : ℕ) :
      partialSum ξ (a + j) ω = partialSum ξ a ω + partialSum (fun i ↦ ξ (a + i)) j ω := by
    simp only [partialSum_apply, sum_range_add]
  rw [lastZero_eq_iff]
  refine ⟨fun ⟨_, h0, hne⟩ ↦ ⟨h0, fun j hj ↦ ?_⟩, fun ⟨h0, hne⟩ ↦ ⟨by omega, h0, fun j hj ↦ ?_⟩⟩
  · obtain ⟨hj1, hjm⟩ := mem_Icc.1 hj
    simpa [hshift, h0] using hne (a + j) (mem_Ioc.2 ⟨by omega, by omega⟩)
  · obtain ⟨hj1, hjm⟩ := mem_Ioc.1 hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj1
    rw [add_assoc, hshift, h0, zero_add]
    exact hne _ (mem_Icc.2 ⟨by omega, by omega⟩)

end Defs

section Measurability

variable {Ω β : Type*} [MeasurableSpace Ω] [AddCommMonoid β] [DecidableEq β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableAdd₂ β] {ξ : ℕ → Ω → β}

/-- The last zero up to time `n` of a walk whose steps before time `n` are measurable is
measurable. -/
theorem measurable_lastZero {n : ℕ} (hξ : ∀ i < n, Measurable (ξ i)) :
    Measurable (lastZero ξ n) :=
  measurable_findGreatest fun _ hk ↦
    measurable_partialSum (fun i hi ↦ hξ i (by omega)) (measurableSet_singleton 0)

/-- The last zero up to time `n` of a walk whose steps before time `n` are almost everywhere
measurable is almost everywhere measurable. -/
theorem aemeasurable_lastZero {P : Measure Ω} {n : ℕ} (hξ : ∀ i < n, AEMeasurable (ξ i) P) :
    AEMeasurable (lastZero ξ n) P := by
  -- Replace the steps before time `n` by measurable versions and the later ones by `0`.
  let ξ' : ℕ → Ω → β := fun i ↦ if hi : i < n then (hξ i hi).mk else 0
  refine ⟨lastZero ξ' n, measurable_lastZero fun i hi ↦ ?_, ?_⟩
  · simpa only [ξ', hi, ↓reduceDIte] using (hξ i hi).measurable_mk
  have hae (i : ℕ) : ∀ᵐ ω ∂P, i < n → ξ i ω = ξ' i ω := by
    by_cases hi : i < n
    · filter_upwards [(hξ i hi).ae_eq_mk] with ω hω
      simpa only [ξ', hi, ↓reduceDIte] using fun _ ↦ hω
    · exact .of_forall fun _ hi' ↦ absurd hi' hi
  filter_upwards [ae_all_iff.2 hae] with ω hω
  exact lastZero_congr hω

end Measurability

section Independent

variable {Ω β : Type*} [MeasurableSpace Ω] [AddCommMonoid β] [DecidableEq β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableAdd₂ β] {P : Measure Ω} {ξ : ℕ → Ω → β}

/-- For a walk with independent steps, the last zero up to time `a + m` is `a` with the probability
that the walk is at `0` at time `a` times the probability that the walk with the steps from time
`a` on avoids `0` at times `1, ..., m`. -/
theorem measure_lastZero_add_eq_mul {a m : ℕ} (hind : iIndepFun ξ P)
    (hξ : ∀ i < a + m, AEMeasurable (ξ i) P) :
    P {ω | lastZero ξ (a + m) ω = a} =
      P {ω | partialSum ξ a ω = 0} *
        P {ω | ∀ j ∈ Icc 1 m, partialSum (fun i ↦ ξ (a + i)) j ω ≠ 0} := by
  -- The steps before time `a` are independent of the steps at times `a, ..., a + m - 1`. To see
  -- this, replace the steps from time `a + m` on, which need not be measurable, by `0`.
  have hFG : Disjoint (range a) (Ico a (a + m)) :=
    disjoint_left.2 fun i hi hi' ↦ by simp only [mem_range, mem_Ico] at hi hi'; omega
  let g : ℕ → β → β := fun i ↦ if i < a + m then id else fun _ ↦ 0
  have hg (i : ℕ) : Measurable (g i) := by
    simp only [g]; split_ifs; exacts [measurable_id, measurable_const]
  have hgξ (i : ℕ) : AEMeasurable (g i ∘ ξ i) P := by
    simp only [g]; split_ifs with hi; exacts [hξ i hi, aemeasurable_const]
  have hg_eq {s : Finset ℕ} (hs : ∀ i ∈ s, i < a + m) :
      (fun ω (i : s) ↦ (g i ∘ ξ i) ω) = fun ω (i : s) ↦ ξ i ω := by
    funext ω i
    simp only [g, hs i i.property, ↓reduceIte, Function.comp_apply, id_eq]
  have hI := (hind.comp g hg).indepFun_finset₀ _ _ hFG hgξ
  rw [hg_eq fun i hi ↦ by simp only [mem_range] at hi; omega,
    hg_eq fun i hi ↦ (mem_Ico.1 hi).2] at hI
  -- A vector of the steps at times `a, ..., a + m - 1`, padded by `0` to a sequence.
  let pad : (Ico a (a + m) → β) → ℕ → β := fun w i ↦
    if hi : i ∈ Ico a (a + m) then w ⟨i, hi⟩ else 0
  have hpad (i : ℕ) : Measurable fun w ↦ pad w i := by
    by_cases hi : i ∈ Ico a (a + m)
    · simpa only [pad, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : Ico a (a + m))
    · simpa only [pad, hi, ↓reduceDIte] using measurable_const
  have hA : (fun ω (i : range a) ↦ ξ i ω) ⁻¹' {v | ∑ i, v i = 0} =
      {ω | partialSum ξ a ω = 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, partialSum_apply]
    rw [sum_coe_sort (range a) (ξ · ω)]
  have hB : (fun ω (i : Ico a (a + m)) ↦ ξ i ω) ⁻¹'
        {w | ∀ j ∈ Icc 1 m, ∑ i ∈ range j, pad w (a + i) ≠ 0} =
      {ω | ∀ j ∈ Icc 1 m, partialSum (fun i ↦ ξ (a + i)) j ω ≠ 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, partialSum_apply]
    refine forall₂_congr fun j hj ↦ not_congr (Eq.congr_left (sum_congr rfl fun i hi ↦ ?_))
    simp only [mem_range] at hi
    simp only [mem_Icc] at hj
    have hi' : a + i < a + m := by omega
    simp [pad, hi']
  have hE : {ω | lastZero ξ (a + m) ω = a} =
      {ω | partialSum ξ a ω = 0} ∩
        {ω | ∀ j ∈ Icc 1 m, partialSum (fun i ↦ ξ (a + i)) j ω ≠ 0} := by
    ext ω
    exact lastZero_add_eq_iff
  rw [hE, ← hA, ← hB]
  refine hI.measure_inter_preimage_eq_mul _ _
    ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton 0)) ?_
  simp only [Set.ofPred_forall]
  exact .iInter fun j ↦ .iInter fun _ ↦
    ((Finset.measurable_sum _ fun i _ ↦ hpad (a + i)) (measurableSet_singleton 0)).compl

end Independent

namespace IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- Almost surely, the last zero of a simple random walk is even. -/
theorem ae_even_lastZero (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    ∀ᵐ ω ∂P, Even (lastZero ξ n ω) := by
  filter_upwards [ae_all_iff.2 h.ae_exists_partialSum_eq_sub_two_mul] with ω hω
  obtain ⟨j, -, hS⟩ := hω (lastZero ξ n ω)
  rw [partialSum_lastZero] at hS
  exact ⟨j, by omega⟩

/-- **The law of the last zero** (Durrett, Lemma 4.9.4). For `k ≤ n`, the last zero of a simple
random walk up to time `2 * n` is `2 * k` with probability `u (2 * k) * u (2 * (n - k))`, where
`u (2 * j)` is the probability that the walk is at `0` at time `2 * j`. -/
theorem measure_lastZero_eq (h : IsSimpleRandomWalk P ξ) {n k : ℕ} (hk : k ≤ n) :
    P {ω | lastZero ξ (2 * n) ω = 2 * k} =
      P {ω | partialSum ξ (2 * k) ω = 0} * P {ω | partialSum ξ (2 * (n - k)) ω = 0} := by
  -- The walk with the steps from time `2 * k` on is again a simple random walk.
  have hshift := h.precomp (add_right_injective (2 * k))
  have hn : 2 * n = 2 * k + 2 * (n - k) := by omega
  rw [hn,
    measure_lastZero_add_eq_mul h.indep (fun i _ ↦ (h.hasLaw i).aemeasurable),
    hshift.measure_forall_ne_zero_eq, hshift.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div (n - k)]

/-- The law of the last zero of a simple random walk in terms of central binomial
coefficients: for `k ≤ n`, the last zero up to time `2 * n` is `2 * k` with probability
`C(2 * k, k) / 4 ^ k * C(2 * (n - k), n - k) / 4 ^ (n - k)`. -/
theorem measure_lastZero_eq_centralBinom (h : IsSimpleRandomWalk P ξ) {n k : ℕ} (hk : k ≤ n) :
    P {ω | lastZero ξ (2 * n) ω = 2 * k} =
      k.centralBinom / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) := by
  rw [h.measure_lastZero_eq hk, h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]

/-- The law of the last zero of a simple random walk up to time `2 * n` is symmetric about `n`. -/
theorem measure_lastZero_eq_two_mul_sub (h : IsSimpleRandomWalk P ξ) {n k : ℕ} (hk : k ≤ n) :
    P {ω | lastZero ξ (2 * n) ω = 2 * (n - k)} = P {ω | lastZero ξ (2 * n) ω = 2 * k} := by
  rw [h.measure_lastZero_eq (Nat.sub_le n k), h.measure_lastZero_eq hk, Nat.sub_sub_self hk,
    mul_comm]

end IsSimpleRandomWalk

end TauCeti.Probability
