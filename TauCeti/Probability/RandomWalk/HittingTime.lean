/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CycleLemma
public import TauCeti.Probability.Exchangeability.IID
public import TauCeti.Probability.Independence.ConvolutionPower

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
* `ProbabilityTheory.iIndepFun.natCast_mul_measureReal_firstHit_eq`: the same with real-valued
  probabilities.
* `TauCeti.Probability.measureReal_firstHit_eq_zero_of_lt`: for any steps that are at least `-1`,
  the walk started at `k` does not reach `0` before time `k`.
* `TauCeti.Probability.natCast_mul_measure_firstHit_eq_convolutionPower`: the hitting-time
  theorem for steps `xᵢ - 1`, where the `xᵢ` are independent with a common law `ν` on `ℕ`, with
  the probability that the walk is at `0` written as a mass of the convolution power `ν^{*t}`.
* `MeasureTheory.Measure.natCast_mul_measure_pi_firstHit_eq`: the hitting-time theorem for steps
  `xᵢ - 1`, where `x₀, …, x_{t-1}` are the coordinates of a product of copies of a σ-finite
  measure `ρ` on `ℕ`, with the events written in natural numbers.
* `MeasureTheory.Measure.natCast_mul_measure_pi_firstHit_eq_convolutionPower`: the same for a
  finite measure `ρ`, with the measure of the event that the walk is at `0` written as a mass of
  the convolution power `ρ^{*t}`, as in Dwass's formula for the total progeny.

## Implementation notes

The proof is the cyclic-rotation argument: rotating the steps preserves their law, and by the
cycle lemma `TauCeti.card_filter_forall_pos_rotate_eq`, on the event `S_t = 0` exactly `k` of the
`t` rotations are first-hit paths, while off it none is. Summing over the rotations gives
`t · P(first hit at t) = k · P(S_t = 0)`. The product form is the exchangeable form for the steps
`xᵢ - 1`, since permuting the coordinates preserves a product of copies of a σ-finite measure.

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
independent and identically distributed with `Y₀ ≥ -1` almost surely, and let
`S_s = k + Y₀ + ⋯ + Y_{s-1}`. Then `t` times the probability that `S` first hits `0` at time `t`
equals `k` times the probability that `S_t = 0`. -/
theorem natCast_mul_measure_firstHit_eq {μ : Measure Ω} {Y : ℕ → Ω → ℤ} (hind : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hstep : ∀ᵐ ω ∂μ, -1 ≤ Y 0 ω) (k t : ℕ) :
    (t : ℝ≥0∞) * μ {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} =
      k * μ {ω | (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} :=
  (Exchangeable.of_iIndepFun_identDistrib hind hident t).natCast_mul_measure_firstHit_eq
    (fun i _ ↦ (hident i).aemeasurable_fst)
    (fun i _ ↦ (hident i).symm.ae_snd (p := fun y ↦ -1 ≤ y) .of_discrete hstep) k

/-- **The hitting-time theorem** with real-valued probabilities. Let the integer steps `Yᵢ` be
independent and identically distributed with `Y₀ ≥ -1` almost surely. Then `t` times the
probability that the walk `k + Y₀ + ⋯ + Y_{s-1}` first hits `0` at time `s = t` equals `k` times
the probability that `Y₀ + ⋯ + Y_{t-1} = -k`. -/
theorem _root_.ProbabilityTheory.iIndepFun.natCast_mul_measureReal_firstHit_eq {μ : Measure Ω}
    {Y : ℕ → Ω → ℤ} (hind : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hstep : ∀ᵐ ω ∂μ, -1 ≤ Y 0 ω) (k t : ℕ) :
    (t : ℝ) * μ.real {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} =
      k * μ.real {ω | ∑ i ∈ range t, Y i ω = -k} := by
  have h := congrArg ENNReal.toReal <| natCast_mul_measure_firstHit_eq hind hident hstep k t
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
    ← eq_neg_iff_add_eq_zero, add_comm (k : ℤ)] using h

/-- A walk that goes down by at most one unit at a time needs at least `k` steps to go from `k` to
`0`: if `t < k` and the steps satisfy `Yᵢ ≥ -1` almost surely for `i < t`, then the walk
`k + Y₀ + ⋯ + Y_{s-1}` first hits `0` at time `s = t` with probability `0`. Nothing is assumed on
the joint law of the steps. -/
theorem measureReal_firstHit_eq_zero_of_lt {μ : Measure Ω} {Y : ℕ → Ω → ℤ}
    {k t : ℕ} (hstep : ∀ i < t, ∀ᵐ ω ∂μ, -1 ≤ Y i ω) (htk : t < k) :
    μ.real {ω | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
      (k : ℤ) + ∑ i ∈ range t, Y i ω = 0} = 0 := by
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hstep i)] with ω hω h
  have hsum := card_nsmul_le_sum (range t) (Y · ω) (-1) fun i hi ↦ hω i (mem_range.1 hi)
  rw [card_range, nsmul_eq_mul] at hsum
  have := h.2
  omega

/-- The hitting-time theorem for independent offspring numbers `xᵢ` with common law `ν` on `ℕ`,
in terms of the convolution power `ν^{*(k + m)}`: the walk `k + x₀ + ⋯ + x_{s-1} - s` with steps
`xᵢ - 1` first reaches `0` at time `k + m` when `s < k + x₀ + ⋯ + x_{s-1}` for every `s < k + m`
and `x₀ + ⋯ + x_{k+m-1} = m`, and `k + m` times the probability of this event is
`k · ν^{*(k + m)} {m}`. For `k = 1` this is the mass of Dwass's formula for the total progeny of
a Galton–Watson process. -/
theorem natCast_mul_measure_firstHit_eq_convolutionPower {ν : Measure ℕ} {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) (k m : ℕ) :
    ((k + m : ℕ) : ℝ≥0∞) * μ {ω | (∀ s < k + m, s < k + ∑ i ∈ range s, X i ω) ∧
        k + ∑ i ∈ range (k + m), X i ω = k + m} = k * ν.convolutionPower (k + m) {m} := by
  -- The integer steps `Yᵢ = xᵢ - 1 ≥ -1`.
  have hstep : Measurable fun n : ℕ ↦ (n : ℤ) - 1 := measurable_of_countable _
  have hhit := natCast_mul_measure_firstHit_eq (Y := fun i ω ↦ (X i ω : ℤ) - 1)
    (hind.comp (fun _ n ↦ (n : ℤ) - 1) fun _ ↦ hstep)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp hstep) (ae_of_all _ fun ω ↦ by omega) k (k + m)
  -- The walk at time `s` is `k + x₀ + ⋯ + x_{s-1} - s`.
  have hsum (ω : Ω) (s : ℕ) :
      (k : ℤ) + ∑ i ∈ range s, ((X i ω : ℤ) - 1) = ((k + ∑ i ∈ range s, X i ω : ℕ) : ℤ) - s := by
    push_cast
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  -- The sum `x₀ + ⋯ + x_{k+m-1}` has law `ν^{*(k + m)}`.
  have hlaw := hind.hasLaw_finset_sum_convolutionPower hX (range (k + m))
  rw [card_range] at hlaw
  have hS : μ {ω | ∑ i ∈ range (k + m), X i ω = m} = ν.convolutionPower (k + m) {m} := by
    simpa [Finset.sum_apply] using hlaw.measure_eq (p := (· = m)) .of_discrete
  rw [← hS]
  convert hhit using 3
  · ext ω
    simp only [Set.mem_ofPred_eq, hsum]
    exact and_congr (forall₂_congr fun s _ ↦ by omega) (by omega)
  · ext ω
    simp only [Set.mem_ofPred_eq, hsum]
    omega

end HittingTime

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

section ProductLaw

/-- **The hitting-time theorem** for steps `xᵢ - 1`, where `x₀, …, x_{t-1}` are the coordinates
of a product of `t` copies of a σ-finite measure `ρ` on `ℕ`. The walk
`S_s = k + x₀ + ⋯ + x_{s-1} - s` started at `k` first reaches `0` at time `t` when `S_s > 0` for
every `s < t`, which reads `s < k + x₀ + ⋯ + x_{s-1}`, and `S_t = 0`, which reads
`k + x₀ + ⋯ + x_{t-1} = t`; the measure of this event times `t` is the measure of `{S_t = 0}`
times `k`. -/
theorem natCast_mul_measure_pi_firstHit_eq (ρ : Measure ℕ) [SigmaFinite ρ] (t k : ℕ) :
    (t : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ |
        (∀ s < t, s < k + ∑ i : Fin t with i.val < s, x i) ∧ k + ∑ i, x i = t} =
      k * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ | k + ∑ i, x i = t} := by
  -- The steps `Yᵢ = xᵢ - 1`, extended by `0` after time `t`.
  set Y : ℕ → (Fin t → ℕ) → ℤ := fun i x ↦ if h : i < t then (x ⟨i, h⟩ : ℤ) - 1 else 0 with hY
  -- Permuting the coordinates preserves the product measure, so the steps are exchangeable.
  have hexch : ExchangeableAt (Measure.pi fun _ ↦ ρ) Y t := fun σ ↦ by
    have hσ := measurePreserving_arrowCongr' (fun _ ↦ ρ) (fun _ ↦ ρ) σ.symm
      (MeasurableEquiv.refl ℕ) fun _ ↦ MeasurePreserving.id ρ
    have hcomp : (fun x (i : Fin t) ↦ Y (σ i) x) =
        (fun x (i : Fin t) ↦ Y i x) ∘
          MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℕ) := by
      ext x i
      simp [hY, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
    rw [blockLaw_def, prefixLaw, blockLaw_def, hcomp,
      ← Measure.map_map (measurable_of_countable _) hσ.measurable, hσ.map_eq]
  -- For `s ≤ t` the walk at time `s` is `k + x₀ + ⋯ + x_{s-1} - s`.
  have hsum (x : Fin t → ℕ) {s : ℕ} (hs : s ≤ t) :
      ∑ i ∈ range s, Y i x = ((∑ i : Fin t with i.val < s, x i : ℕ) : ℤ) - s := by
    have hfin : ∑ i : Fin t with i.val < s, x i =
        ∑ i ∈ range s, if h : i < t then x ⟨i, h⟩ else 0 := by
      rw [Finset.sum_filter, Finset.sum_fin_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hs,
        Finset.sum_eq_zero (s := Ico s t) fun i hi ↦ by
          obtain ⟨hsi, hit⟩ := Finset.mem_Ico.1 hi
          simp [hit, hsi.not_gt], add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi := Finset.mem_range.1 hi
        simp [hi, hi.trans_le hs]
    have hs' : (s : ℤ) = ∑ _i ∈ range s, (1 : ℤ) := by simp
    rw [hfin, Nat.cast_sum, hs', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hY, (Finset.mem_range.1 hi).trans_le hs]
  have hhit : {x : Fin t → ℕ | k + ∑ i, x i = t} =
      {x | (k : ℤ) + ∑ i ∈ range t, Y i x = 0} := by
    ext x
    have h := hsum x le_rfl
    simp only [Finset.filter_true_of_mem fun (i : Fin t) _ ↦ i.isLt] at h
    simp only [Set.mem_ofPred_eq, h]
    omega
  have hfirst : {x : Fin t → ℕ |
      (∀ s < t, s < k + ∑ i : Fin t with i.val < s, x i) ∧ k + ∑ i, x i = t} =
      {x | (∀ s < t, 0 < (k : ℤ) + ∑ i ∈ range s, Y i x) ∧
        (k : ℤ) + ∑ i ∈ range t, Y i x = 0} := by
    ext x
    refine and_congr (forall₂_congr fun s hs ↦ ?_) (Set.ext_iff.1 hhit x)
    rw [hsum x hs.le]
    omega
  rw [hfirst, hhit]
  exact hexch.natCast_mul_measure_firstHit_eq (fun i _ ↦ (measurable_of_countable _).aemeasurable)
    (fun i hi ↦ ae_of_all _ fun x ↦ by simp only [hY, hi, ↓reduceDIte]; omega) k

/-- The hitting-time theorem for a product of copies of a finite measure `ρ` on `ℕ`, in terms of
the convolution power `ρ^{*(k + m)}`, which is the law of `x₀ + ⋯ + x_{k+m-1}`: the measure of
the event that the walk started at `k` with steps `xᵢ - 1` first reaches `0` at time `k + m`,
times `k + m`, is `k · ρ^{*(k + m)} {m}`. For a probability measure `ρ` and `k = 1` the right
side is the mass `ρ^{*t} {t - 1}` of Dwass's formula for the total progeny of a Galton–Watson
process. -/
theorem natCast_mul_measure_pi_firstHit_eq_convolutionPower (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] (k m : ℕ) :
    ((k + m : ℕ) : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin (k + m) → ℕ |
        (∀ s < k + m, s < k + ∑ i : Fin (k + m) with i.val < s, x i) ∧ k + ∑ i, x i = k + m} =
      k * ρ.convolutionPower (k + m) {m} := by
  have hlaw := ρ.map_sum_pi_eq_convolutionPower (ι := Fin (k + m))
  rw [Fintype.card_fin] at hlaw
  rw [natCast_mul_measure_pi_firstHit_eq, ← hlaw,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  simp_rw [Nat.add_left_cancel_iff, Set.preimage, Set.mem_singleton_iff]

end ProductLaw

end MeasureTheory.Measure
