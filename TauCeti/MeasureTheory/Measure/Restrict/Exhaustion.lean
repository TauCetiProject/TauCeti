/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Trim
import TauCeti.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-!
# Restrictions along an exhaustion

A measure that is not almost everywhere constant stays so on some set of a countable directed
family exhausting the space (`TauCeti.exists_forall_not_ae_eq_restrict_of_directed`). For
instance, a probability measure on a metric space that is not a point mass is not almost surely
constant on some closed ball about any given point. Truncation arguments use this to fix a bounded
region on which a variable keeps positive variance.

Similarly, the spanning sets of a σ-finite trimmed measure localize a set that is not measurable
modulo null sets for a sub-σ-algebra to a measurable set of finite measure
(`TauCeti.exists_subset_measure_ne_top_not_eventuallyMeasurableSet_inter`), and extend a bound
`μ (A ∩ B) ≤ c μ(A)` from the `m`-measurable sets `A` of finite measure to all `m`-measurable sets
(`TauCeti.measure_inter_le_mul_of_forall_measure_lt_top`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **A measure that is not almost everywhere constant stays so on a large set.** If `μ` is not
almost everywhere equal to a constant and `s` is a nonempty countable directed family of sets
covering the space, then the restriction of `μ` to some `s i` is not almost everywhere equal to a
constant. -/
theorem exists_forall_not_ae_eq_restrict_of_directed {X ι : Type*} [MeasurableSpace X]
    [Countable ι] [Nonempty ι] {μ : Measure X} {s : ι → Set X} (hs : Directed (· ⊆ ·) s)
    (hcover : ⋃ i, s i = univ) (hμ : ∀ c, ¬∀ᵐ x ∂μ, x = c) :
    ∃ i, ∀ c, ¬∀ᵐ x ∂μ.restrict (s i), x = c := by
  by_contra! h
  choose c hc using h
  -- Some `s j` has positive mass, since otherwise `μ = 0` is almost everywhere constant.
  obtain ⟨j, hj⟩ : ∃ j, μ.restrict (s j) ≠ 0 := by
    by_contra! h0
    refine hμ (c (Classical.arbitrary ι)) (ae_iff.2 (measure_mono_null (subset_univ _) ?_))
    rw [← hcover]
    exact measure_iUnion_null fun i ↦ by simpa using congrArg (· univ) (h0 i)
  -- The constant on any set containing `s j` agrees with the one on `s j`.
  have hcj : ∀ k, s j ⊆ s k → c k = c j := fun k hk ↦ by
    have := ae_neBot.2 hj
    obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_of_ae_restrict_of_subset hk (hc k)).and (hc j)).exists
    exact hx1.symm.trans hx2
  refine hμ (c j) ?_
  rw [← Measure.restrict_univ (μ := μ), ← hcover, ae_restrict_iUnion_iff]
  intro i
  obtain ⟨k, hik, hjk⟩ := hs i j
  exact ae_restrict_of_ae_restrict_of_subset hik (hcj k hjk ▸ hc k)

/-- **Localizing a set that is not measurable modulo null sets.** Let `m ≤ mΩ` with `μ.trim m`
σ-finite, and let `G ⊆ F` with `F` measurable for `m`. If `G` agrees `μ`-almost everywhere with
no `m`-measurable set, then neither does `G ∩ S` for some `m`-measurable `S ⊆ F` of finite
measure. -/
theorem exists_subset_measure_ne_top_not_eventuallyMeasurableSet_inter {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {F G : Set Ω} (hF : MeasurableSet[m] F) (hGF : G ⊆ F)
    (hG : ¬ EventuallyMeasurableSet m (ae μ) G) :
    ∃ S ⊆ F, MeasurableSet[m] S ∧ μ S ≠ ⊤ ∧ ¬ EventuallyMeasurableSet m (ae μ) (G ∩ S) := by
  by_contra! h
  set T : ℕ → Set Ω := fun n ↦ F ∩ spanningSets (μ.trim hm) n
  have hT (n : ℕ) : EventuallyMeasurableSet m (ae μ) (G ∩ T n) :=
    h (T n) inter_subset_left (hF.inter (measurableSet_spanningSets _ n))
      (measure_ne_top_of_subset inter_subset_right (measure_spanningSets_trim_lt_top hm μ n).ne)
  have hGT : G = ⋃ n, G ∩ T n := by
    rw [← inter_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ, inter_eq_left.2 hGF]
  exact hG (hGT ▸ EventuallyMeasurableSet.iUnion hT)

/-- **Extending a relative bound from sets of finite measure.** Let `m ≤ mΩ` with `μ.trim m`
σ-finite. If `μ (A ∩ B) ≤ c μ(A)` for every `m`-measurable set `A` of finite measure, then the same
bound holds for every `m`-measurable set `A`. -/
theorem measure_inter_le_mul_of_forall_measure_lt_top {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {B : Set Ω} {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → μ A < ∞ → μ (A ∩ B) ≤ c * μ A) {A : Set Ω}
    (hA : MeasurableSet[m] A) : μ (A ∩ B) ≤ c * μ A := by
  -- Exhaust `A` by the sets `A ∩ Sₙ` of finite measure, where `Sₙ` are the spanning sets of
  -- `μ.trim hm`.
  set T : ℕ → Set Ω := fun n ↦ A ∩ spanningSets (μ.trim hm) n
  have hmono : Monotone T := fun _ _ hmn ↦ inter_subset_inter_right A (monotone_spanningSets _ hmn)
  have hunion : ⋃ n, T n = A := by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  calc μ (A ∩ B)
      = ⨆ n, μ (T n ∩ B) := by
        rw [← (hmono.inter monotone_const).measure_iUnion, ← iUnion_inter, hunion]
    _ ≤ ⨆ n, c * μ (T n) := iSup_mono fun n ↦ h _ (hA.inter (measurableSet_spanningSets _ n))
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_trim_lt_top hm μ n))
    _ = c * μ A := by rw [← ENNReal.mul_iSup, ← hmono.measure_iUnion, hunion]

end TauCeti
