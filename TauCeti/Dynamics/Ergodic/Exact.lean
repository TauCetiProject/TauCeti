/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import Mathlib.Dynamics.Ergodic.Ergodic
import TauCeti.MeasureTheory.MeasurableSpace.Iterate
import TauCeti.Probability.Martingale.Convergence

/-!
# Exact measure-preserving maps

A map is exact if the intersection of its iterated pullback σ-algebras is trivial
modulo null sets. For a probability measure this is equivalent to mixing uniformly
in the second event, for each fixed first event. The second event can therefore
be an intersection whose times depend on the gaps. This gives mixing of every
finite order without an invertibility assumption.

* `TauCeti.isExact_iff` unpacks the pullback tail condition.
* `TauCeti.isExact_iff_uniform` characterizes exactness by uniform decorrelation.
* `TauCeti.IsExact.isMixingOfOrder` gives all orders, including strong mixing at order one.
* `TauCeti.IsExact.ergodic` gives ergodicity without a finiteness assumption.

## References

* O. Sarig, *Introduction to the transfer operator method*, Appendix A.2.
* The gap decomposition follows the proof for invertible K-systems in
  `TauCeti.Dynamics.Ergodic.KSystem.Mixing`. Here the tail is taken over all events.
-/

public section

open MeasureTheory Filter Set Topology

namespace TauCeti

variable {X : Type*} [m : MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- A measure-preserving map is exact when every event measurable for all the
iterated pullbacks is null or conull. -/
structure IsExact (T : X → X) (μ : Measure X) : Prop extends MeasurePreserving T μ μ where
  /-- The pullback tail is trivial. -/
  tail_zero_one : ∀ ⦃A : Set X⦄, MeasurableSet[⨅ n : ℕ, m.comap (T^[n])] A →
    μ A = 0 ∨ μ Aᶜ = 0

/-- Exactness consists of measure preservation and triviality of the pullback tail. -/
theorem isExact_iff : IsExact T μ ↔ MeasurePreserving T μ μ ∧
    ∀ A : Set X, MeasurableSet[⨅ n : ℕ, m.comap (T^[n])] A → μ A = 0 ∨ μ Aᶜ = 0 :=
  ⟨fun h ↦ ⟨h.toMeasurePreserving, fun _ hA ↦ h.tail_zero_one hA⟩,
    fun h ↦ ⟨h.1, fun _ ↦ h.2 _⟩⟩

/-- Strictly invariant events belong to the pullback tail. No finiteness is needed. -/
theorem IsExact.ergodic (h : IsExact T μ) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq h.toMeasurePreserving fun A hA hinv ↦ ?_
  apply eventuallyEmptyOrUniv_iff'.mpr
  apply Or.imp ae_eq_empty.mpr ae_eq_univ.mpr
  apply h.tail_zero_one
  exact MeasurableSpace.measurableSet_iInf.mpr fun n ↦
    MeasurableSpace.measurableSet_comap.mpr
      ⟨A, hA, Function.IsFixedPt.preimage_iterate hinv n⟩

variable [IsZeroOrProbabilityMeasure μ]

/-- At sufficiently large times the same error bound works for every future event. -/
theorem IsExact.eventually_forall (h : IsExact T μ) {A : Set X} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Set X, MeasurableSet B →
      |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ ε := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε.le
  have ha := MeasurableSpace.antitone_comap_iterate (measurable_iff_comap_le.mp h.measurable)
  have hz : m.comap (T^[0]) ≤ m := measurable_iff_comap_le.mp measurable_id
  have htriv (s : Set X) (hs : MeasurableSet[⨅ n : ℕ, m.comap (T^[n])] s) :
      μ s = 0 ∨ μ s = 1 :=
    (h.tail_zero_one hs).imp_right (prob_compl_eq_zero_iff (hz s
      (MeasurableSpace.measurableSet_iInf.mp hs 0))).mp
  obtain ⟨N, hN⟩ := exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
    ha hz htriv hA hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro B hB
  have hb : MeasurableSet[m.comap (T^[n])] ((T^[n]) ⁻¹' B) := ⟨B, hB, rfl⟩
  have hv := hN _ (ha hn _ hb)
  rwa [(h.toMeasurePreserving.iterate n).measureReal_preimage hB.nullMeasurableSet] at hv

/-- The uniformity allows the future event representing a fixed tail event to vary
with the time. This forces the tail event's probability to equal its square. -/
theorem isExact_iff_uniform : IsExact T μ ↔ MeasurePreserving T μ μ ∧
    ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ B : Set X, MeasurableSet B →
        |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ ε := by
  refine ⟨fun h ↦ ⟨h.toMeasurePreserving, fun _ hA _ ↦ h.eventually_forall hA⟩, ?_⟩
  rintro ⟨hT, h⟩
  refine ⟨hT, fun A htail ↦ ?_⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have hw (n : ℕ) : ∃ B : Set X, MeasurableSet B ∧ (T^[n]) ⁻¹' B = A :=
    MeasurableSpace.measurableSet_comap.mp (MeasurableSpace.measurableSet_iInf.mp htail n)
  obtain ⟨B₀, hB₀, he₀⟩ := hw 0
  have hA : MeasurableSet A := he₀ ▸ (hB₀.preimage (hT.iterate 0).measurable)
  have he : μ.real A - μ.real A * μ.real A = 0 := by
    by_contra hne
    have hpos := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := (h A hA _ (half_pos hpos)).exists
    obtain ⟨B, hB, hpre⟩ := hw n
    have hmass : μ.real A = μ.real B := by
      rw [← hpre, (hT.iterate n).measureReal_preimage hB.nullMeasurableSet]
    have hh := hn B hB
    rw [hpre, inter_self, ← hmass] at hh
    exact (not_lt_of_ge hh) (half_lt_self hpos)
  have hp : μ.real A * (1 - μ.real A) = 0 := by rw [mul_sub, mul_one, he]
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h)
  · exact Or.inr ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      ((probReal_compl_eq_one_sub hA).trans h))

/-- Exact maps are mixing of every order. The first event is fixed while the
intersection of all later events depends on the remaining gaps. -/
theorem IsExact.isMixingOfOrder (h : IsExact T μ) (k : ℕ) : IsMixingOfOrder T μ k := by
  induction k with
  | zero => exact isMixingOfOrder_zero_iff.mpr h.toMeasurePreserving
  | succ k ih =>
    refine ⟨h.toMeasurePreserving, fun A hA ↦ ?_⟩
    let D (g : Fin k → ℕ) := ⋂ j : Fin (k + 1), T^[Fin.partialSum g j] ⁻¹' A j.succ
    have hm (g : Fin k → ℕ) : MeasurableSet (D g) :=
      MeasurableSet.iInter fun j ↦ (hA j.succ).preimage (h.measurable.iterate _)
    have hsplit (g : Fin (k + 1) → ℕ) :
        ⋂ i, T^[Fin.partialSum g i] ⁻¹' A i = A 0 ∩ T^[g 0] ⁻¹' D (Fin.tail g) := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_inter_iff, D, Fin.forall_fin_succ,
        Fin.partialSum_zero, Function.iterate_zero_apply, Fin.partialSum_succ']
      simp only [add_comm (g 0), Function.iterate_add_apply, Function.iterate_zero_apply]
    have ht : Tendsto (fun g : Fin (k + 1) → ℕ ↦ μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ j : Fin (k + 1), μ.real (A j.succ))) :=
      (ih.tendsto_measureReal_iInter fun j ↦ hA j.succ).comp
        (tendsto_pi.2 fun j ↦ tendsto_eval_pi _ j.succ)
    have he : Tendsto (fun g : Fin (k + 1) → ℕ ↦
        μ.real (A 0 ∩ T^[g 0] ⁻¹' D (Fin.tail g)) - μ.real (A 0) * μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [(tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) 0).eventually
        (h.eventually_forall (hA 0) (half_pos hε))] with g hg
      rw [Real.dist_eq, sub_zero]
      exact (hg _ (hm _)).trans_lt (half_lt_self hε)
    have hlim := he.add (ht.const_mul (μ.real (A 0)))
    rw [zero_add, ← Fin.prod_univ_succ (fun i ↦ μ.real (A i))] at hlim
    refine hlim.congr fun g ↦ ?_
    rw [hsplit, sub_add_cancel]

end TauCeti
