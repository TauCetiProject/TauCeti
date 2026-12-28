/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Terminal value of a supermartingale after a small value

If a real supermartingale `M` with `M_T ≥ 0` takes a value at most `ε` at one of countably many
times before `T`, then its terminal value is small on average on that event:
`E[M_T 1_H] ≤ ε μ(H)`, where `H` is the event that `M_s ≤ ε` at one of these times `s`. This is the
counterpart, for small values of a supermartingale, of Doob's maximal inequality for submartingales.
Letting `ε → 0` shows that a nonnegative supermartingale cannot leave zero.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  Chapter II, §§1 and 3.
-/

public section

open Set

namespace MeasureTheory.Supermartingale

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {M : ι → Ω → ℝ} {T : ι}

private theorem setLIntegral_ofReal_exists_mem_finset_le_le (hM : Supermartingale M ℱ μ)
    (F : Finset ι) (hF : ∀ s ∈ F, s ≤ T) (hT : 0 ≤ᵐ[μ] M T) (ε : ℝ) :
    ∫⁻ ω in {ω | ∃ s ∈ F, M s ω ≤ ε}, ENNReal.ofReal (M T ω) ∂μ ≤
      ENNReal.ofReal ε * μ {ω | ∃ s ∈ F, M s ω ≤ ε} := by
  classical
  induction F using Finset.induction_on_max generalizing T with
  | empty => simp
  | insert t F hlt ih =>
    have htT : t ≤ T := hF t (Finset.mem_insert_self t F)
    have hmeas : ∀ s ≤ t, MeasurableSet[ℱ t] {ω | M s ω ≤ ε} := fun s hs ↦
      measurableSet_le ((hM.stronglyMeasurable s).mono (ℱ.mono hs)).measurable measurable_const
    -- `A` is the event for the times of `F`, and `B` the event that `t` is the first small time.
    set A : Set Ω := {ω | ∃ s ∈ F, M s ω ≤ ε} with hA
    set B : Set Ω := {ω | M t ω ≤ ε} \ A with hB
    have hAt : MeasurableSet[ℱ t] A := by
      simp only [hA, ← exists_prop, ofPred_exists]
      exact F.measurableSet_biUnion fun s hs ↦ hmeas s (hlt s hs).le
    have hBt : MeasurableSet[ℱ t] B := (hmeas t le_rfl).diff hAt
    have hset : {ω | ∃ s ∈ insert t F, M s ω ≤ ε} = A ∪ B := by
      rw [hB, union_sdiff_self, union_comm]
      ext ω
      simp [hA]
    have hdisj : Disjoint A B := disjoint_sdiff_right
    have ht : 0 ≤ᵐ[μ] M t := (condExp_nonneg hT).trans (hM.condExp_ae_le htT)
    rw [hset]
    calc ∫⁻ ω in A ∪ B, ENNReal.ofReal (M T ω) ∂μ
        = ENNReal.ofReal (∫ ω in A ∪ B, M T ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hM.integrable T).integrableOn
            (ae_restrict_of_ae hT)).symm
      _ ≤ ENNReal.ofReal (∫ ω in A ∪ B, M t ω ∂μ) :=
          ENNReal.ofReal_le_ofReal (hM.setIntegral_le htT (hAt.union hBt))
      _ = ∫⁻ ω in A ∪ B, ENNReal.ofReal (M t ω) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal (hM.integrable t).integrableOn
            (ae_restrict_of_ae ht)
      _ = ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂μ + ∫⁻ ω in B, ENNReal.ofReal (M t ω) ∂μ :=
          lintegral_union (ℱ.le t _ hBt) hdisj
      _ ≤ ENNReal.ofReal ε * μ A + ENNReal.ofReal ε * μ B := by
          refine add_le_add (ih (fun s hs ↦ (hlt s hs).le) ht) ?_
          rw [← setLIntegral_const]
          exact setLIntegral_mono' (ℱ.le t _ hBt) fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.1
      _ = ENNReal.ofReal ε * μ (A ∪ B) := by
          rw [measure_union hdisj (ℱ.le t _ hBt), mul_add]

/-- **A supermartingale which has been small stays small on average.** Let `M` be a real
supermartingale with `M_T ≥ 0` almost everywhere, let `S` be a countable set of times `≤ T`, and let
`H` be the event that `M_s ≤ ε` for some `s ∈ S`. Then `E[M_T 1_H] ≤ ε μ(H)`. The measure need
only be σ-finite on each σ-algebra of the filtration, and `T` need not belong to `S`. -/
theorem setLIntegral_ofReal_exists_mem_le_le (hM : Supermartingale M ℱ μ) {S : Set ι}
    (hS : S.Countable) (hST : ∀ s ∈ S, s ≤ T) (hT : 0 ≤ᵐ[μ] M T) (ε : ℝ) :
    ∫⁻ ω in {ω | ∃ s ∈ S, M s ω ≤ ε}, ENNReal.ofReal (M T ω) ∂μ ≤
      ENNReal.ofReal ε * μ {ω | ∃ s ∈ S, M s ω ≤ ε} := by
  have hmeas {R : Set ι} (hR : R.Countable) : MeasurableSet {ω | ∃ s ∈ R, M s ω ≤ ε} := by
    simp only [← exists_prop, ofPred_exists]
    exact .biUnion hR fun s _ ↦
      measurableSet_le ((hM.stronglyMeasurable s).mono (ℱ.le s)).measurable measurable_const
  -- Pass from finite subsets of `S` to `S`, for the measure with density `M_T`.
  rw [← withDensity_apply _ (hmeas hS), ← one_mul (μ.withDensity _ _)]
  refine TauCeti.mul_measure_le_of_forall_finset (G := fun R ↦ {ω | ∃ s ∈ R, M s ω ≤ ε})
    (fun _ _ h _ ⟨s, hs, hsε⟩ ↦ ⟨s, h hs, hsε⟩) hS ?_ fun F hF ↦ ?_
  · ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨s, hs, hsε⟩ ↦ ⟨⟨{s}, by simpa using hs⟩, s, by simp, hsε⟩,
      fun ⟨F, s, hs, hsε⟩ ↦ ⟨s, F.property hs, hsε⟩⟩
  · rw [one_mul, withDensity_apply _ (hmeas F.countable_toSet)]
    refine (hM.setLIntegral_ofReal_exists_mem_finset_le_le F (fun s hs ↦ hST s (hF hs)) hT ε).trans
      ?_
    gcongr with ω s
    exact fun hs ↦ hF hs

end MeasureTheory.Supermartingale
