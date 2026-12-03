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
-/

public section

open MeasureTheory Filter Topology Set

namespace TauCeti

variable {X : Type*} {K : MeasurableSpace X} {mX : MeasurableSpace X} {e : X ≃ X}
  {μ : Measure X}

/-- Pulling `K.comap (e.symm^[m])` back along `e^[m + j]` gives `K.comap (e^[j])`. -/
theorem comap_iterate_add_comap_symm_iterate (e : X ≃ X) (K : MeasurableSpace X) (m j : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[m + j]) = K.comap (e^[j]) := by
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, Function.iterate_add_apply]
  exact e.left_inv.iterate m _

namespace IsKSigmaAlgebra

/-- The pullbacks `K.comap (e^[n])` of a K σ-algebra decrease. -/
theorem antitone_comap_iterate (hK : IsKSigmaAlgebra e μ K) :
    Antitone fun n : ℕ ↦ K.comap (e^[n]) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hK.comap_le

/-- The pullbacks `K.comap (e.symm^[n])` of a K σ-algebra increase. -/
theorem monotone_comap_symm_iterate (hK : IsKSigmaAlgebra e μ K) :
    Monotone fun n : ℕ ↦ K.comap (e.symm^[n]) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  calc K = (K.comap e).comap e.symm := by
        rw [MeasurableSpace.comap_comp, e.self_comp_symm, MeasurableSpace.comap_id]
    _ ≤ K.comap e.symm := MeasurableSpace.comap_mono hK.comap_le

/-- Pulling back along `e` maps each `K.comap (e.symm^[m])` into itself. -/
theorem comap_comap_symm_iterate_le (hK : IsKSigmaAlgebra e μ K) (m : ℕ) :
    (K.comap (e.symm^[m])).comap e ≤ K.comap (e.symm^[m]) := by
  have hcomm : Function.Commute (⇑e.symm) (⇑e) := fun x ↦ by simp
  rw [MeasurableSpace.comap_comp, (hcomm.iterate_left m).comp_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hK.comap_le

/-- Pulling back along the forward iterates maps each `K.comap (e.symm^[m])` into itself. -/
theorem comap_iterate_comap_symm_iterate_le (hK : IsKSigmaAlgebra e μ K) (m p : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[p]) ≤ K.comap (e.symm^[m]) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (hK.comap_comap_symm_iterate_le m)).trans ih

/-- For a measurable inverse, the σ-algebras `K.comap (e.symm^[m])` are sub-σ-algebras. -/
theorem comap_symm_iterate_le (hK : IsKSigmaAlgebra e μ K) (he : Measurable e.symm) (m : ℕ) :
    K.comap (e.symm^[m]) ≤ mX :=
  (MeasurableSpace.comap_mono hK.le).trans (he.iterate m).comap_le

/-- The tail of a K σ-algebra is trivial for a probability measure (or `μ = 0`), in the form
used by Lévy's downward theorem. -/
theorem tail_zero_or_one [IsZeroOrProbabilityMeasure μ] (hK : IsKSigmaAlgebra e μ K) (s : Set X)
    (hs : MeasurableSet[⨅ n : ℕ, K.comap (e^[n])] s) : μ s = 0 ∨ μ s = 1 := by
  have hle : (⨅ n : ℕ, K.comap (e^[n])) ≤ mX :=
    (iInf_le _ 0).trans (by simpa [MeasurableSpace.comap_id] using hK.le)
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact Or.inl rfl
  rcases hK.tail_trivial s hs with h | h
  · exact Or.inl h
  · exact Or.inr ((prob_compl_eq_zero_iff (hle s hs)).1 h)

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
      hK.comap_symm_iterate_le he' m _ (hA i)
  | k + 1, A, hA => by
    have hAm (i) : MeasurableSet (A i) := hK.comap_symm_iterate_le he' m _ (hA i)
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
        hK.comap_iterate_comap_symm_iterate_le m _ _ ⟨A j.succ, hA j.succ, rfl⟩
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
        hK.antitone_comap_iterate (by simpa [MeasurableSpace.comap_id] using hK.le)
        hK.tail_zero_or_one (hAm 0) (half_pos hε)
      filter_upwards [(tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) 0).eventually
        (eventually_ge_atTop (m + N))] with g hg
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hg
      have hB : MeasurableSet[K.comap (e^[N])] (e^[g 0] ⁻¹' D (Fin.tail g)) := by
        have h := MeasurableSpace.le_def.1
          ((comap_iterate_add_comap_symm_iterate e K m (N + j)).le.trans
            (hK.antitone_comap_iterate (Nat.le_add_right N j))) _
          ⟨D (Fin.tail g), hDm _, rfl⟩
        rwa [← add_assoc, ← hj] at h
      have hmass : μ.real (e^[g 0] ⁻¹' D (Fin.tail g)) = μ.real (D (Fin.tail g)) :=
        (he.iterate (g 0)).measureReal_preimage
          (hK.comap_symm_iterate_le he' m _ (hDm _)).nullMeasurableSet
      rw [Real.dist_eq, sub_zero, ← hmass]
      exact (hN _ hB).trans_lt (half_lt_self hε)
    have hlim := hdec.add (hIH.const_mul (μ.real (A 0)))
    rw [zero_add, ← Fin.prod_univ_succ (fun i ↦ μ.real (A i))] at hlim
    refine hlim.congr fun g ↦ ?_
    rw [hsplit]
    ring

/-- **K-systems are mixing of all orders.** If `K` is a K σ-algebra for an invertible map `e`
preserving a probability measure `μ` (or `μ = 0`), and `e.symm` is measurable, then `e` is
mixing of every order `k`. -/
theorem isMixingOfOrder [IsZeroOrProbabilityMeasure μ] (hK : IsKSigmaAlgebra e μ K)
    (he : MeasurePreserving e μ μ) (he' : Measurable e.symm) (k : ℕ) :
    IsMixingOfOrder e μ k := by
  refine ⟨he, fun A hA ↦ ?_⟩
  -- The σ-algebra generated by the backward pullbacks of `K`, and `μ` restricted to it. (It is
  -- spelled out rather than named, since a local σ-algebra would become a local instance.)
  have hGle : (⨆ m : ℕ, K.comap (e.symm^[m])) ≤ mX := iSup_le (hK.comap_symm_iterate_le he')
  have hν {s : Set X} (hs : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] s) :
      (μ.trim hGle).real s = μ.real s := by
    simp only [measureReal_def, trim_measurableSet_eq hGle hs]
  have hGe (p : ℕ) : (⨆ m : ℕ, K.comap (e.symm^[m])).comap (e^[p]) ≤
      ⨆ m : ℕ, K.comap (e.symm^[m]) := by
    rw [MeasurableSpace.comap_iSup]
    exact iSup_mono fun m ↦ hK.comap_iterate_comap_symm_iterate_le m p
  -- Replace each `A i` by a set measurable for this σ-algebra, equal to it modulo `μ`.
  choose B hBG hAB using fun i ↦ hK.generates (A i) (hA i)
  have hcorr (g : Fin k → ℕ) : μ.real (⋂ i, e^[Fin.partialSum g i] ⁻¹' A i) =
      μ.real (⋂ i, e^[Fin.partialSum g i] ⁻¹' B i) :=
    measureReal_congr (EventuallyEqSet.iInter fun i ↦
      (he.iterate _).quasiMeasurePreserving.preimage_ae_eq (hAB i))
  have hprod : ∏ i, (μ.trim hGle).real (B i) = ∏ i, μ.real (A i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hν (hBG i), measureReal_congr (hAB i)]
  have hinter (g : Fin k → ℕ) : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])]
      (⋂ i, e^[Fin.partialSum g i] ⁻¹' B i) :=
    MeasurableSet.iInter fun i ↦ hGe _ _ ⟨B i, hBG i, rfl⟩
  -- On the ring of sets measurable for some `K.comap (e.symm^[m])`, use the induction.
  have key := @tendsto_measureReal_iInter_preimage_of_isSetRing X
    (⨆ m : ℕ, K.comap (e.symm^[m])) (μ.trim hGle) _ (Fin k → ℕ) (Fin (k + 1)) _
    (Filter.pi fun _ ↦ atTop) (fun g i ↦ e^[Fin.partialSum g i]) ?_
    (⋃ m : ℕ, {s | MeasurableSet[K.comap (e.symm^[m])] s}) ?_ ?_
    (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm ?_ B hBG
  · rw [hprod] at key
    exact key.congr fun g ↦ by rw [hν (hinter g), hcorr]
  · intro g i s hs
    simp only [trim_measurableSet_eq hGle (hGe _ _ ⟨s, hs, rfl⟩), trim_measurableSet_eq hGle hs]
    exact (he.iterate _).measure_preimage (hGle _ hs).nullMeasurableSet
  · refine ⟨mem_iUnion.2 ⟨0, @MeasurableSet.empty X (K.comap (e.symm^[0]))⟩, ?_, ?_⟩
    · rintro s t hs ht
      obtain ⟨a, ha⟩ := mem_iUnion.1 hs
      obtain ⟨b, hb⟩ := mem_iUnion.1 ht
      exact mem_iUnion.2 ⟨max a b,
        (hK.monotone_comap_symm_iterate (le_max_left a b) _ ha).union
        (hK.monotone_comap_symm_iterate (le_max_right a b) _ hb)⟩
    · rintro s t hs ht
      obtain ⟨a, ha⟩ := mem_iUnion.1 hs
      obtain ⟨b, hb⟩ := mem_iUnion.1 ht
      exact mem_iUnion.2 ⟨max a b,
        (hK.monotone_comap_symm_iterate (le_max_left a b) _ ha).diff
        (hK.monotone_comap_symm_iterate (le_max_right a b) _ hb)⟩
  · refine ⟨{univ}, countable_singleton _, ?_, by simp⟩
    rw [singleton_subset_iff]
    exact mem_iUnion.2 ⟨0, @MeasurableSet.univ X (K.comap (e.symm^[0]))⟩
  · intro C hC
    choose m hm using fun i ↦ mem_iUnion.1 (hC i)
    have hCm (i) : MeasurableSet[K.comap (e.symm^[∑ j, m j])] (C i) :=
      hK.monotone_comap_symm_iterate
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)) _ (hm i)
    have hCG (i) : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])] (C i) :=
      le_iSup (fun m ↦ K.comap (e.symm^[m])) _ _ (hCm i)
    have hCinter (g : Fin k → ℕ) : MeasurableSet[⨆ m : ℕ, K.comap (e.symm^[m])]
        (⋂ i, e^[Fin.partialSum g i] ⁻¹' C i) :=
      MeasurableSet.iInter fun i ↦ hGe _ _ ⟨C i, hCG i, rfl⟩
    rw [Finset.prod_congr rfl fun i _ ↦ hν (hCG i)]
    exact (hK.tendsto_measureReal_iInter_of_measurableSet_comap he he' _ k hCm).congr
      fun g ↦ (hν (hCinter g)).symm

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
