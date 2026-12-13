/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.KSystem
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
import Mathlib.MeasureTheory.Measure.Trim
import TauCeti.MeasureTheory.Measure.CorrelationApproximation
import TauCeti.MeasureTheory.MeasurableSpace.Iterate
import TauCeti.MeasureTheory.SetAlgebra
import TauCeti.Probability.Martingale.Convergence

/-!
# K-systems are mixing of all orders

Let `e` be an invertible map with measurable inverse preserving a probability measure `μ` (or
`μ = 0`), and let `K` be a K σ-algebra for `e` (`TauCeti.IsKSigmaAlgebra`). Then `e` is mixing of
every order (`TauCeti.IsKSigmaAlgebra.isMixingOfOrder`, `TauCeti.IsKSystem.isMixingOfOrder`).

The pullbacks `K.comap (e^[n])` decrease to a `μ`-trivial tail, so by Lévy's downward theorem
every measurable set `A` is asymptotically independent of them
(`TauCeti.exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf`). For sets
`A₁, …, A_k` measurable for `K.comap (e.symm^[m])`, the event
`⋂ i ≥ 1, e^[n_i - n_1] ⁻¹' A_i` pulled back along `e^[n_1]` is measurable for
`K.comap (e^[n_1 - m])`, which gives the induction step on the order. The sets measurable for some
`K.comap (e.symm^[m])` form a ring generating the σ-algebra modulo null sets, and the general case
follows by approximation (`TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing`, applied to
the restriction of `μ` to the σ-algebra this ring generates).

## Main results

* `TauCeti.IsKSigmaAlgebra.isMixingOfOrder`, `TauCeti.IsKSystem.isMixingOfOrder`: a
  measure-preserving K-system with measurable inverse is mixing of every order.
* `TauCeti.isMixingOfOrder_of_isKSystem`: the same for a measurable equivalence.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Definition 3.8, p. 96, for K-systems.
* V. A. Rokhlin, *Lectures on the entropy theory of measure-preserving transformations*,
  Russian Math. Surveys 22 (1967), no. 5, 1–52, for K-automorphisms and their mixing of all
  orders.
-/

public section

open MeasureTheory Filter Topology Set

namespace TauCeti

variable {X : Type*} {K : MeasurableSpace X} {mX : MeasurableSpace X} {e : X ≃ X}
  {μ : Measure X}

namespace IsKSigmaAlgebra

/-- Correlations of sets measurable for one `K.comap (e.symm^[m])` converge to the product of
their measures as the gaps tend to infinity. -/
theorem tendsto_measureReal_iInter_of_measurableSet_comap [IsZeroOrProbabilityMeasure μ]
    (hK : IsKSigmaAlgebra e μ K) (he : MeasurePreserving e μ μ) (he' : Measurable e.symm)
    (m : ℕ) : ∀ (k : ℕ) ⦃A : Fin (k + 1) → Set X⦄,
      (∀ i, MeasurableSet[K.comap (e.symm^[m])] (A i)) →
      Tendsto (fun g : Fin k → ℕ ↦ μ.real (⋂ i, e^[Fin.partialSum g i] ⁻¹' A i))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, μ.real (A i)))
  | 0, A, hA =>
    (isMixingOfOrder_zero_iff.2 he).tendsto_measureReal_iInter fun i ↦
      he'.comap_iterate_le hK.le m _ (hA i)
  | k + 1, A, hA => by
    have hAm (i) : MeasurableSet (A i) := he'.comap_iterate_le hK.le m _ (hA i)
    -- The later sets, read along the tail of the gap vector.
    set D : (Fin k → ℕ) → Set X := fun g ↦ ⋂ j : Fin (k + 1), e^[Fin.partialSum g j] ⁻¹' A j.succ
      with hD
    have hsplit (g : Fin (k + 1) → ℕ) :
        ⋂ i, e^[Fin.partialSum g i] ⁻¹' A i = A 0 ∩ e^[g 0] ⁻¹' D (Fin.tail g) := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_inter_iff, hD, Fin.forall_fin_succ,
        Fin.partialSum_zero, Function.iterate_zero_apply, Fin.partialSum_succ']
      simp only [add_comm (g 0), Function.iterate_add_apply, Function.iterate_zero_apply]
    have hDm (g : Fin k → ℕ) : MeasurableSet[K.comap (e.symm^[m])] (D g) :=
      MeasurableSet.iInter fun j ↦
        MeasurableSpace.comap_iterate_comap_symm_iterate_le hK.comap_le m _ _
          ⟨A j.succ, hA j.succ, rfl⟩
    have hIH : Tendsto (fun g : Fin (k + 1) → ℕ ↦ μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ j : Fin (k + 1), μ.real (A j.succ))) :=
      (tendsto_measureReal_iInter_of_measurableSet_comap hK he he' m k
        fun j ↦ hA j.succ).comp (tendsto_pi.2 fun j ↦ tendsto_eval_pi _ j.succ)
    -- The first set decorrelates from everything read far enough in the future.
    have hdec : Tendsto (fun g : Fin (k + 1) → ℕ ↦
        μ.real (A 0 ∩ e^[g 0] ⁻¹' D (Fin.tail g)) - μ.real (A 0) * μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
        (MeasurableSpace.antitone_comap_iterate hK.comap_le)
        (by simpa [MeasurableSpace.comap_id] using hK.le)
        hK.measure_zero_or_one_of_measurableSet_iInf_comap (hAm 0) (half_pos hε)
      filter_upwards [(tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) 0).eventually
        (eventually_ge_atTop (m + N))] with g hg
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hg
      have hB : MeasurableSet[K.comap (e^[N])] (e^[g 0] ⁻¹' D (Fin.tail g)) := by
        have h := MeasurableSpace.le_def.1
          ((MeasurableSpace.comap_iterate_add_comap_symm_iterate e K m (N + j)).le.trans
            (MeasurableSpace.antitone_comap_iterate hK.comap_le (Nat.le_add_right N j))) _
          ⟨D (Fin.tail g), hDm _, rfl⟩
        rwa [← add_assoc, ← hj] at h
      have hmass : μ.real (e^[g 0] ⁻¹' D (Fin.tail g)) = μ.real (D (Fin.tail g)) :=
        (he.iterate (g 0)).measureReal_preimage
          (he'.comap_iterate_le hK.le m _ (hDm _)).nullMeasurableSet
      rw [Real.dist_eq, sub_zero, ← hmass]
      exact (hN _ hB).trans_lt (half_lt_self hε)
    have hlim := hdec.add (hIH.const_mul (μ.real (A 0)))
    rw [zero_add, ← Fin.prod_univ_succ (fun i ↦ μ.real (A i))] at hlim
    refine hlim.congr fun g ↦ ?_
    rw [hsplit]
    ring

/-- Correlations of sets measurable for the σ-algebra generated by all `K.comap (e.symm^[m])`
converge to the product of their measures as the gaps tend to infinity. -/
theorem tendsto_measureReal_iInter_of_measurableSet_iSup_comap [IsZeroOrProbabilityMeasure μ]
    (hK : IsKSigmaAlgebra e μ K) (he : MeasurePreserving e μ μ) (he' : Measurable e.symm)
    (k : ℕ) ⦃B : Fin (k + 1) → Set X⦄
    (hB : ∀ i, MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] (B i)) :
    Tendsto (fun g : Fin k → ℕ ↦ μ.real (⋂ i, e^[Fin.partialSum g i] ⁻¹' B i))
      (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, μ.real (B i))) := by
  -- `μ` restricted to the σ-algebra generated by the backward pullbacks of `K`. (The σ-algebra is
  -- spelled out rather than named, since a local σ-algebra would become a local instance.)
  have hGle : (⨆ m : ℕ, K.comap (e.symm^[m])) ≤ mX := iSup_le (he'.comap_iterate_le hK.le)
  have hν {s : Set X} (hs : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] s) :
      (μ.trim hGle).real s = μ.real s := by
    simp only [measureReal_def, trim_measurableSet_eq hGle hs]
  have hGe (p : ℕ) : (⨆ m : ℕ, K.comap (e.symm^[m])).comap (e^[p]) ≤
      ⨆ m : ℕ, K.comap (e.symm^[m]) := by
    rw [MeasurableSpace.comap_iSup]
    exact iSup_mono fun m ↦ MeasurableSpace.comap_iterate_comap_symm_iterate_le hK.comap_le m p
  have hpres (g : Fin k → ℕ) (i : Fin (k + 1)) ⦃s : Set X⦄
      (hs : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] s) :
      μ.trim hGle (e^[Fin.partialSum g i] ⁻¹' s) = μ.trim hGle s := by
    simp only [trim_measurableSet_eq hGle (hGe _ _ ⟨s, hs, rfl⟩), trim_measurableSet_eq hGle hs]
    exact (he.iterate _).measure_preimage (hGle _ hs).nullMeasurableSet
  -- The sets measurable for some `K.comap (e.symm^[m])` form a ring, on which the induction
  -- applies.
  have hring : IsSetRing (⋃ m : ℕ, {s | MeasurableSet[K.comap (e.symm^[m])] s}) :=
    (isSetAlgebra_iUnion_of_directed_le
      (fun m ↦ @isSetAlgebra_measurableSet X (K.comap (e.symm^[m])))
      (Monotone.directed_le fun _ _ hab _ hs ↦
        MeasurableSpace.monotone_comap_symm_iterate hK.comap_le hab _ hs)).isSetRing
  have hcover : ∃ D : Set (Set X), D.Countable ∧
      D ⊆ ⋃ m : ℕ, {s | MeasurableSet[K.comap (e.symm^[m])] s} ∧ μ.trim hGle (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _,
      singleton_subset_iff.2 (mem_iUnion.2 ⟨0, @MeasurableSet.univ X (K.comap (e.symm^[0]))⟩),
      by simp⟩
  have hring_lim ⦃C : Fin (k + 1) → Set X⦄
      (hC : ∀ i, C i ∈ ⋃ m : ℕ, {s | MeasurableSet[K.comap (e.symm^[m])] s}) :
      Tendsto (fun g : Fin k → ℕ ↦ (μ.trim hGle).real (⋂ i, e^[Fin.partialSum g i] ⁻¹' C i))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, (μ.trim hGle).real (C i))) := by
    choose m hm using fun i ↦ mem_iUnion.1 (hC i)
    have hCm (i) : MeasurableSet[K.comap (e.symm^[∑ j, m j])] (C i) :=
      MeasurableSpace.monotone_comap_symm_iterate hK.comap_le
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)) _ (hm i)
    have hCG (i) : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] (C i) :=
      le_iSup (fun m ↦ K.comap (e.symm^[m])) _ _ (hCm i)
    rw [Finset.prod_congr rfl fun i _ ↦ hν (hCG i)]
    exact (hK.tendsto_measureReal_iInter_of_measurableSet_comap he he' _ k hCm).congr
      fun g ↦ (hν (MeasurableSet.iInter fun i ↦ hGe _ _ ⟨C i, hCG i, rfl⟩)).symm
  -- Only the ambient σ-algebra and the measure are passed explicitly: they are not the instance.
  have key := (@tendsto_measureReal_iInter_preimage_of_isSetRing X
    (⨆ m : ℕ, K.comap (e.symm^[m])) (μ.trim hGle) _) hpres hring hcover
    (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm hring_lim hB
  rw [Finset.prod_congr rfl fun i _ ↦ hν (hB i)] at key
  exact key.congr fun g ↦ hν (MeasurableSet.iInter fun i ↦ hGe _ _ ⟨B i, hB i, rfl⟩)

/-- **K-systems are mixing of all orders.** If `K` is a K σ-algebra for an invertible map `e`
preserving a probability measure `μ` (or `μ = 0`), and `e.symm` is measurable, then `e` is
mixing of every order `k`. -/
theorem isMixingOfOrder [IsZeroOrProbabilityMeasure μ] (hK : IsKSigmaAlgebra e μ K)
    (he : MeasurePreserving e μ μ) (he' : Measurable e.symm) (k : ℕ) :
    IsMixingOfOrder e μ k := by
  refine ⟨he, fun A hA ↦ ?_⟩
  -- Replace each `A i` by a set measurable for `⨆ m, K.comap (e.symm^[m])`, equal to it
  -- modulo `μ`.
  choose B hBG hAB using fun i ↦ hK.generates (A i) (hA i)
  rw [Finset.prod_congr rfl fun i _ ↦ measureReal_congr (hAB i)]
  exact (hK.tendsto_measureReal_iInter_of_measurableSet_iSup_comap he he' k hBG).congr
    fun g ↦ (measureReal_congr (EventuallyEqSet.iInter fun i ↦
      (he.iterate _).quasiMeasurePreserving.preimage_ae_eq (hAB i))).symm

end IsKSigmaAlgebra

/-- **K-systems are mixing of all orders.** An invertible map with measurable inverse that
preserves a probability measure `μ` (or `μ = 0`) and is a K-system for `μ` is mixing of every
order `k`. -/
theorem IsKSystem.isMixingOfOrder [IsZeroOrProbabilityMeasure μ] (h : IsKSystem e μ)
    (he : MeasurePreserving e μ μ) (he' : Measurable e.symm) (k : ℕ) :
    IsMixingOfOrder e μ k := by
  obtain ⟨_, hK⟩ := isKSystem_iff.1 h
  exact hK.isMixingOfOrder he he' k

/-- **K-systems are mixing of all orders**, for a measurable equivalence preserving a probability
measure (or `μ = 0`). -/
theorem isMixingOfOrder_of_isKSystem [IsZeroOrProbabilityMeasure μ] {e : X ≃ᵐ X}
    (h : IsKSystem e.toEquiv μ) (he : MeasurePreserving e μ μ) (k : ℕ) :
    IsMixingOfOrder e μ k :=
  h.isMixingOfOrder he e.symm.measurable k

end TauCeti
