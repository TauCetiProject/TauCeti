/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovBranching.Family
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The root split of a Markov branching family

The branching equation is equivalent to prescribing the root-split law and, on every split of
positive mass, prescribing the tree's conditional law as an independent graft. The joint formula
also applies to splits of mass zero. This gives a way to identify the splitting law from the tree
law and to verify the branching equation for families constructed by other means.

The splitting and grafting interpretation is as in Pagnard, [*Local limits of Markov Branching
trees and their volume growth*](https://arxiv.org/pdf/1608.06968v1), §2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.ButcherTree

variable {b : Size} {A : Set ℕ} {q : ℕ → Measure (Multiset ℕ)} {T : ℕ → Measure ButcherTree}
  {n : ℕ}

/-- The joint mass of a root split and a tree event is the split mass times the graft mass of
the event, including when the split mass is zero. -/
theorem IsFamily.joint_rootSplit (h : IsFamily b A q T) (hn : n ∈ A) (s : Multiset ℕ)
    (E : Set ButcherTree) :
    T n (rootSplit b ⁻¹' {s} ∩ E) = q n {s} * graftLaw T s.toList E := by
  rw [h.branch n hn, Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ u, ({s} : Set (Multiset ℕ)).indicator (fun _ ↦ graftLaw T s.toList E) u ∂q n := by
      apply lintegral_congr_ae
      filter_upwards [h.ae_allowed n hn] with u hu
      have hf : ∀ᵐ t ∂graftLaw T u.toList, rootSplit b t = u := by
        simpa only [Multiset.coe_toList] using
          ae_rootSplit_graftLaw (b := b) (ℓ := u.toList) fun i hi ↦
            h.ae_size i (hu.mem (Multiset.mem_toList.mp hi))
      by_cases hs : u = s
      · subst u
        rw [indicator_of_mem (mem_singleton s)]
        exact Measure.measure_inter_eq_of_ae (hf.mono fun t ht ↦ by simp [ht])
      · rw [indicator_of_notMem (by simpa using hs)]
        exact measure_eq_zero_iff_ae_notMem.2 (hf.mono fun t ht ↦ by simp [ht, hs])
    _ = _ := by rw [lintegral_indicator_const (measurableSet_singleton s), mul_comm]

/-- The root-split law at an admissible size is the splitting law of the family. -/
theorem IsFamily.map_rootSplit (h : IsFamily b A q T) (hn : n ∈ A) :
    (T n).map (rootSplit b) = q n := by
  apply Measure.ext_of_singleton
  intro s
  rw [Measure.map_apply .of_discrete (measurableSet_singleton s), ← inter_univ (_ ⁻¹' {s}),
    h.joint_rootSplit hn]
  by_cases hs : q n {s} = 0
  · simp [hs]
  · have hallowed : Allowed b A n s := (ae_iff_of_countable.mp (h.ae_allowed n hn)) s hs
    have := isProbabilityMeasure_graftLaw (T := T) (ℓ := s.toList) fun i hi ↦
      h.isProbabilityMeasure i (hallowed.mem (Multiset.mem_toList.mp hi))
    simp

/-- Given a root split of nonzero mass, the conditional tree law is the graft of the independent
child laws at the sizes in that split. -/
theorem IsFamily.cond_rootSplit (h : IsFamily b A q T) (hn : n ∈ A) {s : Multiset ℕ}
    (hs : q n {s} ≠ 0) : (T n)[|rootSplit b ⁻¹' {s}] = graftLaw T s.toList := by
  have := h.isProbabilityMeasure_split n hn
  ext E
  rw [cond_apply .of_discrete, h.joint_rootSplit hn,
    ← Measure.map_apply .of_discrete (measurableSet_singleton s), h.map_rootSplit hn,
    ← mul_assoc, ENNReal.inv_mul_cancel hs (measure_ne_top _ _), one_mul]

/-- For probability laws carried by the prescribed sizes and a valid splitting rule, the
root-split laws and the conditional tree laws at positive-mass splits characterize the Markov
branching property. -/
theorem isFamily_iff_map_rootSplit_and_cond (hq : Valid b A q)
    (hT : ∀ n ∈ A, IsProbabilityMeasure (T n))
    (hsize : ∀ n ∈ A, ∀ᵐ t ∂T n, size b t = n) :
    IsFamily b A q T ↔
      (∀ n ∈ A, (T n).map (rootSplit b) = q n) ∧
      (∀ n ∈ A, ∀ s, q n {s} ≠ 0 → (T n)[|rootSplit b ⁻¹' {s}] = graftLaw T s.toList) := by
  constructor
  · exact fun h ↦ ⟨fun _ hn ↦ h.map_rootSplit hn, fun _ hn _ hs ↦ h.cond_rootSplit hn hs⟩
  · rintro ⟨hmap, hcond⟩
    refine ⟨hq, hT, hsize, fun n hn ↦ ?_⟩
    have := hT n hn
    ext E hE
    rw [Measure.bind_apply hE Measurable.of_discrete.aemeasurable, lintegral_countable',
      ← tsum_measure_inter_preimage_singleton (μ := T n) (a := rootSplit b) .of_discrete E]
    refine tsum_congr fun s ↦ ?_
    rw [inter_comm, ← cond_mul_eq_inter .of_discrete E (T n),
      ← Measure.map_apply .of_discrete (measurableSet_singleton s), hmap n hn]
    obtain hs | hs := eq_or_ne (q n {s}) 0
    · simp [hs]
    · rw [hcond n hn s hs]

end TauCeti.ButcherTree
