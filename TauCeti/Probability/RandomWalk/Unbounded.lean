/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.Normed.Module.FiniteSum
import TauCeti.Probability.Independence.BorelCantelli

/-!
# Random walks with nonzero steps are unbounded

Let `X i` be independent random vectors with the same law, in a separable real normed space. Unless
`X 0 = 0` almost surely, the partial sums `∑ i ∈ Finset.range n, X i` are almost surely unbounded.
No integrability is assumed.

The common law charges a ball about some `x ≠ 0` of radius `‖x‖ / 2`. A block of `m` steps in this
ball moves the walk by at least `m * ‖x‖ / 2`. Disjoint blocks of length `m` are independent and
have the same positive probability of this event, so it occurs for infinitely many of them by the
second Borel–Cantelli lemma.

## Main results

* `ProbabilityTheory.iIndepFun.ae_not_isBounded_range_partialSum`: the partial sums are almost
  surely unbounded.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, second
  edition, Wiley, 1971, Chapter XII, on drifting and oscillating random walks.
-/

public section

open Bornology MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : ℕ → Ω → E}

/-- **Random walks are unbounded.** If the steps `X i` are independent and have the same law, and
are not almost surely zero, then almost surely the partial sums are unbounded. -/
theorem ae_not_isBounded_range_partialSum (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ¬X 0 =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ¬IsBounded (range fun n ↦ partialSum X n ω) := by
  have := hind.isProbabilityMeasure
  have hX (i : ℕ) : AEMeasurable (X i) P := (hid i).aemeasurable_fst
  -- A nonzero point `x` of the support of the common law.
  obtain ⟨x, hx0, hx⟩ : ({0}ᶜ ∩ (P.map (X 0)).support).Nonempty := by
    refine Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 fun h ↦ h0 ?_)
    rw [Measure.map_apply_of_aemeasurable (hX 0) (by measurability)] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    simpa using hω
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set c := P.real (X 0 ⁻¹' Metric.ball x (‖x‖ / 2)) with hc
  have hcpos : 0 < c := by
    rw [hc, ← map_measureReal_apply_of_aemeasurable (hX 0) measurableSet_ball]
    exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).1 hx _
      (Metric.ball_mem_nhds x (half_pos hx0'))).ne' (measure_ne_top _ _)
  -- For each `m`, some block of length `m` moves the walk by at least `m * ‖x‖ / 2`.
  have hblock (m : ℕ) : ∀ᵐ ω ∂P, ∃ j : ℕ,
      m * (‖x‖ / 2) ≤ ‖partialSum X (m * (j + 1)) ω - partialSum X (m * j) ω‖ := by
    have hsub (j : ℕ) : Finset.range (m * j) ⊆ Finset.range (m * (j + 1)) :=
      Finset.range_subset_range.2 (Nat.mul_le_mul_left m j.le_succ)
    have hle (j : ℕ) : c ^ m ≤ P.real {ω | ∑ i ∈ Finset.range (m * (j + 1)), X i ω -
        ∑ i ∈ Finset.range (m * j), X i ω ∈ {y : E | m * (‖x‖ / 2) ≤ ‖y‖}} := by
      have hcard : (Finset.range (m * (j + 1)) \ Finset.range (m * j)).card = m := by
        rw [Finset.card_sdiff_of_subset (hsub j)]
        simp [mul_add]
      calc c ^ m = P.real (⋂ i ∈ Finset.range (m * (j + 1)) \ Finset.range (m * j),
            X i ⁻¹' Metric.ball x (‖x‖ / 2)) := by
            rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_ball,
              ENNReal.toReal_prod, Finset.prod_congr rfl fun i _ ↦ congrArg ENNReal.toReal
                ((hid i).measure_mem_eq measurableSet_ball), Finset.prod_const, hcard,
              hc, measureReal_def]
        _ ≤ _ := measureReal_mono fun ω hω ↦ by
            rw [mem_ofPred_eq, ← Finset.sum_sdiff_eq_sub (hsub j), mem_ofPred_eq]
            simpa only [hcard, sub_half] using TauCeti.card_mul_norm_sub_le_norm_sum
              fun i hi ↦ (mem_ball_iff_norm.1 (mem_iInter₂.1 hω i hi)).le
    filter_upwards [hind.ae_frequently_sum_sub_mem_of_not_summable hX
      (S := fun j ↦ Finset.range (m * j)) (monotone_nat_of_le_succ hsub)
      (s := fun _ ↦ {y : E | m * (‖x‖ / 2) ≤ ‖y‖})
      (fun _ ↦ measurableSet_le measurable_const measurable_norm) fun hs ↦
        (pow_pos hcpos m).not_ge (ge_of_tendsto' hs.tendsto_atTop_zero hle)] with ω hω
    simpa only [partialSum_apply, mem_ofPred_eq] using hω.exists
  filter_upwards [ae_all_iff.2 hblock] with ω hω hbdd
  obtain ⟨C, hC⟩ := hbdd.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / (‖x‖ / 2))
  obtain ⟨j, hj⟩ := hω m
  have h1 := norm_sub_le (partialSum X (m * (j + 1)) ω) (partialSum X (m * j) ω)
  have h2 := hC _ (mem_range_self (m * (j + 1)))
  have h3 := hC _ (mem_range_self (m * j))
  rw [div_lt_iff₀ (half_pos hx0')] at hm
  linarith

end ProbabilityTheory.iIndepFun
