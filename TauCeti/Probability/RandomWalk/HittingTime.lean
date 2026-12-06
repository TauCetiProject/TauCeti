/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CycleLemma
public import TauCeti.Probability.Exchangeability.IID

/-!
# The hitting-time theorem for skip-free random walks

Let `S_s = k + Y₀ + ⋯ + Y_{s-1}` be a walk on the integers started at `k ∈ ℕ` whose steps are
at least `-1`, so that it moves down one unit at a time. The hitting-time theorem says that

  `t · P(S_s > 0 for all s < t, and S_t = 0) = k · P(S_t = 0)`,

that is, for `t ≥ 1` the walk first reaches `0` at time `t` with probability `k / t` times the
probability that it is at `0` at time `t`. The case `k = 1` is due to Otter and the general case
to Kemperman and to Dwass. It is the combinatorial heart of the law of the total progeny of a
Galton–Watson process, whose exploration walk has steps `ξ - 1 ≥ -1`.

## Main results

* `TauCeti.Probability.ExchangeableAt.natCast_mul_measure_firstHit_eq`: the hitting-time theorem
  for steps whose joint law is invariant under permutations.
* `TauCeti.Probability.natCast_mul_measure_firstHit_eq`: the hitting-time theorem for independent,
  identically distributed steps.

## Implementation notes

The proof is the cyclic-rotation argument: rotating the steps preserves their law, and by the
cycle lemma `TauCeti.card_filter_forall_pos_rotate_eq`, on the event `S_t = 0` exactly `k` of the
`t` rotations are first-hit paths, while off it none is. Summing over the rotations gives
`t · P(first hit at t) = k · P(S_t = 0)`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Theorem 3.14.
* J. H. B. Kemperman, *The Passage Problem for a Stationary Markov Chain*, 1961.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

section HittingTime

/-- An event about the first `a + 1` steps rotated by `r` is the preimage of a fixed set under the
steps permuted by the rotation by `r` in `Fin (a + 1)`. -/
private theorem setOf_rotate_eq_preimage {Ω : Type*} (Y : ℕ → Ω → ℤ) (a : ℕ) (p : (ℕ → ℤ) → Prop)
    (r : ℕ) :
    {ω | p fun i ↦ Y ((r + i) % (a + 1)) ω} =
      (fun ω (j : Fin (a + 1)) ↦ Y (Equiv.addLeft (Fin.ofNat (a + 1) r) j).val ω) ⁻¹'
        {x | p fun i ↦ x (Fin.ofNat (a + 1) i)} := by
  have hval : ∀ i : ℕ, (Fin.ofNat (a + 1) r + Fin.ofNat (a + 1) i).val = (r + i) % (a + 1) :=
    fun i ↦ by rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod]
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.coe_addLeft, hval]

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem nullMeasurableSet_setOf_rotate {μ : Measure Ω} {Y : ℕ → Ω → ℤ} {a : ℕ}
    (hY : ∀ i < a + 1, AEMeasurable (Y i) μ) (p : (ℕ → ℤ) → Prop) (r : ℕ) :
    NullMeasurableSet {ω | p fun i ↦ Y ((r + i) % (a + 1)) ω} μ := by
  rw [setOf_rotate_eq_preimage]
  exact (AEMeasurable.of_eval fun j ↦ hY _ (Fin.isLt _)).nullMeasurableSet_preimage
    (Set.to_countable _).measurableSet

/-- Under exchangeability, an event about the first `a + 1` steps has the same probability for
every cyclic rotation of the steps. -/
private theorem ExchangeableAt.measure_setOf_rotate_eq {μ : Measure Ω} {Y : ℕ → Ω → ℤ} {a : ℕ}
    (hexch : ExchangeableAt μ Y (a + 1)) (hY : ∀ i < a + 1, AEMeasurable (Y i) μ)
    (p : (ℕ → ℤ) → Prop) (r : ℕ) :
    μ {ω | p fun i ↦ Y ((r + i) % (a + 1)) ω} = μ {ω | p fun i ↦ Y ((0 + i) % (a + 1)) ω} := by
  have hlaw : ∀ r, μ {ω | p fun i ↦ Y ((r + i) % (a + 1)) ω} =
      prefixLaw μ Y (a + 1) {x | p fun i ↦ x (Fin.ofNat (a + 1) i)} := fun r ↦ by
    rw [← hexch (Equiv.addLeft (Fin.ofNat (a + 1) r)), blockLaw_apply_of_measurable _ _ _
      (fun j ↦ hY _ (Fin.isLt _)) (Set.to_countable _).measurableSet, setOf_rotate_eq_preimage]
  rw [hlaw, hlaw]

/-- **The hitting-time theorem** for exchangeable steps (Kemperman). Let the integer steps
`Y₀, …, Y_{t-1}` have a joint law invariant under permutations and satisfy `Yᵢ ≥ -1` almost
surely, and let `S_s = k + Y₀ + ⋯ + Y_{s-1}`. Then `t` times the probability that `S` stays
positive before time `t` and is at `0` at time `t` equals `k` times the probability that
`S_t = 0`. -/
theorem ExchangeableAt.natCast_mul_measure_firstHit_eq {μ : Measure Ω} {Y : ℕ → Ω → ℤ} {t : ℕ}
    (hexch : ExchangeableAt μ Y t) (hY : ∀ i < t, AEMeasurable (Y i) μ)
    (hstep : ∀ i < t, ∀ᵐ ω ∂μ, -1 ≤ Y i ω) (k : ℕ) :
    (t : ℝ≥0∞) * μ {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} =
      k * μ {ω | (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} := by
  classical
  rcases t with _ | a
  · by_cases hk : k = 0 <;> simp [hk]
  -- `E r` is the event that the walk with steps rotated by `r` first hits `0` at time `t`.
  set p : (ℕ → ℤ) → Prop := fun y ↦ (∀ s < a + 1, 0 < (k : ℤ) + ∑ i ∈ range s, y i) ∧
    (k : ℤ) + ∑ i ∈ range (a + 1), y i = 0 with hpdef
  set E : ℕ → Set Ω := fun r ↦ {ω | p fun i ↦ Y ((r + i) % (a + 1)) ω} with hEdef
  have hE0 : E 0 = {ω | p fun i ↦ Y i ω} := by
    ext ω
    simp only [hEdef, hpdef, Set.mem_ofPred_eq, zero_add]
    refine and_congr (forall₂_congr fun s hs ↦ ?_) ?_ <;>
      rw [sum_congr rfl fun i hi ↦ by rw [Nat.mod_eq_of_lt (by simp at hi; omega)]]
  set Z : Set Ω := {ω | (k : ℤ) + ∑ i ∈ range (a + 1), Y i ω = 0} with hZdef
  have hZ : NullMeasurableSet Z μ := by
    have : AEMeasurable (fun ω ↦ (k : ℤ) + ∑ i ∈ range (a + 1), Y i ω) μ :=
      aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i hi ↦ hY i (mem_range.1 hi))
    exact this.nullMeasurableSet_preimage (measurableSet_singleton 0)
  -- By the cycle lemma, almost surely exactly `k` rotations are first-hit paths when `S_t = 0`,
  -- and none otherwise.
  have hcount : ∀ᵐ ω ∂μ, ∑ r ∈ range (a + 1), (E r).indicator 1 ω =
      Z.indicator (fun _ ↦ (k : ℝ≥0∞)) ω := by
    filter_upwards [(Set.finite_lt_nat (a + 1)).eventually_all.2 hstep] with ω hω
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole, hEdef, hpdef, hZdef,
      Set.mem_ofPred_eq, sum_range_add_mod (fun i ↦ Y i ω)]
    split_ifs with h
    · rw [Nat.cast_inj, filter_and, filter_true_of_mem fun _ _ ↦ h,
        inter_eq_left.2 (filter_subset _ _)]
      -- `convert` reconciles the classical decidability instance with the one in the lemma.
      convert card_filter_forall_pos_rotate_eq (y := fun i ↦ Y i ω) hω h
    · simp [h]
  -- By exchangeability every rotation has the same probability.
  have hEnull : ∀ r, NullMeasurableSet (E r) μ := nullMeasurableSet_setOf_rotate hY p
  rw [← hE0]
  calc ((a + 1 : ℕ) : ℝ≥0∞) * μ (E 0) = ∑ r ∈ range (a + 1), μ (E r) := by
        simp [hEdef, hexch.measure_setOf_rotate_eq hY]
    _ = ∫⁻ ω, ∑ r ∈ range (a + 1), (E r).indicator 1 ω ∂μ := by
      rw [lintegral_finsetSum']
      · exact sum_congr rfl fun r _ ↦ (lintegral_indicator_one₀ (hEnull r)).symm
      · exact fun r _ ↦ aemeasurable_one.indicator₀ (hEnull r)
    _ = ∫⁻ ω, Z.indicator (fun _ ↦ (k : ℝ≥0∞)) ω ∂μ := lintegral_congr_ae hcount
    _ = k * μ Z := lintegral_indicator_const₀ hZ _

/-- **The hitting-time theorem** (van der Hofstad, Theorem 3.14). Let the integer steps `Yᵢ` be
independent and identically distributed with `Yᵢ ≥ -1` almost surely, and let
`S_s = k + Y₀ + ⋯ + Y_{s-1}`. Then `t` times the probability that `S` first hits `0` at time `t`
equals `k` times the probability that `S_t = 0`. -/
theorem natCast_mul_measure_firstHit_eq {μ : Measure Ω} {Y : ℕ → Ω → ℤ} (hind : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hstep : ∀ i, ∀ᵐ ω ∂μ, -1 ≤ Y i ω) (k t : ℕ) :
    (t : ℝ≥0∞) * μ {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} =
      k * μ {ω | (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} :=
  (Exchangeable.of_iIndepFun_identDistrib hind hident t).natCast_mul_measure_firstHit_eq
    (fun i _ ↦ (hident i).aemeasurable_fst) (fun i _ ↦ hstep i) k

end HittingTime

end TauCeti.Probability
