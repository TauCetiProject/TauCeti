/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
import TauCeti.MeasureTheory.MeasurableSpace.Iterate
import TauCeti.Probability.Martingale.Convergence

/-!
# Mixing of all orders from a trivial tail

Let `f` preserve `μ`, and let `K` be a sub-σ-algebra with `K.comap f ≤ K` whose tail
`⨅ n, K.comap (f^[n])` consists of sets of measure `0` or `1`. Then the correlations of finitely
many `K`-measurable sets, read at times whose gaps tend to infinity, converge to the product of
their measures (`MeasureTheory.MeasurePreserving.tendsto_measureReal_iInter_of_zero_or_one_iInf`).

The pullbacks `K.comap (f^[n])` decrease to the tail, so by Lévy's downward theorem every
measurable set is asymptotically independent of them
(`TauCeti.exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf`). For
`K`-measurable sets `A₀, …, A_k` and times `0 = n_0 ≤ n_1 ≤ … ≤ n_k`, the event
`⋂ i ≥ 1, f^[n_i - n_1] ⁻¹' A_i` is `K`-measurable, so its pullback along `f^[n_1]` is measurable
for `K.comap (f^[n_1])`. This gives the induction step on the number of sets.

With `K` the whole σ-algebra this shows that exact maps are mixing of every order
(`TauCeti.IsExact.isMixingOfOrder`); with `K` a pullback of a K σ-algebra it is the main step of
the same result for K-systems (`TauCeti.IsKSigmaAlgebra.isMixingOfOrder`).
-/

public section

open MeasureTheory Filter Topology Set TauCeti

namespace MeasureTheory.MeasurePreserving

variable {X : Type*} {K : MeasurableSpace X} {mX : MeasurableSpace X} {f : X → X}
  {μ : Measure X}

/-- **A trivial tail gives mixing of all orders.** Let `f` preserve `μ`, and let `K` be a
sub-σ-algebra that pulling back along `f` maps into itself and whose tail `⨅ n, K.comap (f^[n])`
consists of sets of measure `0` or `1`. Then correlations of `K`-measurable sets converge to the
product of their measures as the gaps tend to infinity. -/
theorem tendsto_measureReal_iInter_of_zero_or_one_iInf (hf : MeasurePreserving f μ μ)
    (hle : K ≤ mX) (hcomap : K.comap f ≤ K)
    (htriv : ∀ s, MeasurableSet[⨅ n : ℕ, K.comap (f^[n])] s → μ s = 0 ∨ μ s = 1) :
    ∀ (k : ℕ) ⦃A : Fin (k + 1) → Set X⦄, (∀ i, MeasurableSet[K] (A i)) →
      Tendsto (fun g : Fin k → ℕ ↦ μ.real (⋂ i, f^[Fin.partialSum g i] ⁻¹' A i))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ i, μ.real (A i)))
  | 0, A, hA =>
    (isMixingOfOrder_zero_iff.2 hf).tendsto_measureReal_iInter fun i ↦ hle _ (hA i)
  | k + 1, A, hA => by
    have hanti : Antitone fun n : ℕ ↦ K.comap (f^[n]) :=
      MeasurableSpace.antitone_comap_iterate hcomap
    have hzero : K.comap (f^[0]) = K := MeasurableSpace.comap_id
    -- The later sets, read along the tail of the gap vector.
    set D : (Fin k → ℕ) → Set X := fun g ↦ ⋂ j : Fin (k + 1), f^[Fin.partialSum g j] ⁻¹' A j.succ
      with hD
    have hsplit (g : Fin (k + 1) → ℕ) :
        ⋂ i, f^[Fin.partialSum g i] ⁻¹' A i = A 0 ∩ f^[g 0] ⁻¹' D (Fin.tail g) := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_inter_iff, hD, Fin.forall_fin_succ,
        Fin.partialSum_zero, Function.iterate_zero_apply, Fin.partialSum_succ']
      simp only [add_comm (g 0), Function.iterate_add_apply, Function.iterate_zero_apply]
    have hDm (g : Fin k → ℕ) : MeasurableSet[K] (D g) :=
      MeasurableSet.iInter fun j ↦
        ((hanti (Nat.zero_le _)).trans hzero.le) _ ⟨A j.succ, hA j.succ, rfl⟩
    have hIH : Tendsto (fun g : Fin (k + 1) → ℕ ↦ μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 (∏ j : Fin (k + 1), μ.real (A j.succ))) :=
      (tendsto_measureReal_iInter_of_zero_or_one_iInf hf hle hcomap htriv k
        fun j ↦ hA j.succ).comp (tendsto_pi.2 fun j ↦ tendsto_eval_pi _ j.succ)
    -- The first set decorrelates from everything read far enough in the future.
    have hdec : Tendsto (fun g : Fin (k + 1) → ℕ ↦
        μ.real (A 0 ∩ f^[g 0] ⁻¹' D (Fin.tail g)) - μ.real (A 0) * μ.real (D (Fin.tail g)))
        (Filter.pi fun _ ↦ atTop) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
        hanti (hzero.le.trans hle) htriv (hle _ (hA 0)) (half_pos hε)
      filter_upwards [(tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) 0).eventually
        (eventually_ge_atTop N)] with g hg
      have hB : MeasurableSet[K.comap (f^[N])] (f^[g 0] ⁻¹' D (Fin.tail g)) :=
        hanti hg _ ⟨D (Fin.tail g), hDm _, rfl⟩
      have hmass : μ.real (f^[g 0] ⁻¹' D (Fin.tail g)) = μ.real (D (Fin.tail g)) :=
        (hf.iterate (g 0)).measureReal_preimage (hle _ (hDm _)).nullMeasurableSet
      rw [Real.dist_eq, sub_zero, ← hmass]
      exact (hN _ hB).trans_lt (half_lt_self hε)
    have hlim := hdec.add (hIH.const_mul (μ.real (A 0)))
    rw [zero_add, ← Fin.prod_univ_succ (fun i ↦ μ.real (A i))] at hlim
    refine hlim.congr fun g ↦ ?_
    rw [hsplit]
    ring

end MeasureTheory.MeasurePreserving
