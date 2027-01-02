/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Existence
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.RandomMeasure.CountLaw

/-!
# Cox processes on bounded windows

A Cox process, or doubly stochastic Poisson process, directed by a random locally finite measure
`Λ` is a point process `N` which is, conditionally on `Λ`, a Poisson process with intensity `Λ`.
This file states the property through finitely many bounded windows, without conditional
distributions: for pairwise disjoint measurable windows `A₁, …, Aₙ` with compact closure and every
measurable set `C` of locally finite measures,

`P(Λ ∈ C, N(A₁) = k₁, …, N(Aₙ) = kₙ) = 𝔼[∏ᵢ Poisson(Λ(Aᵢ)){kᵢ}; Λ ∈ C]`.

The event `Λ ∈ C` cannot be omitted: without it, the identities only describe the law of `N`, and
they would also hold for a copy of `N` that is independent of `Λ`.

On a weakly locally compact σ-compact space with a countably generated σ-algebra,
`exists_poissonPointKernel` gives the unique kernel `κ` of Poisson laws indexed by intensity.
The window characterizations below instead assume a σ-compact R₁ space with measurable open
sets. For the joint law and mixture we take such a kernel as given and assume `P` is finite.
The deterministic case assumes `P` is a probability measure and needs no kernel.

## Main definitions

* `TauCeti.Probability.IsCoxOnWindows P Λ N`: the Cox property of `N` with director `Λ`, tested on
  bounded windows jointly with the events of `Λ`.

## Main results

* `TauCeti.Probability.isCoxOnWindows_iff_map_eq_compProd`: the Cox property holds if and only if
  the joint law of `(Λ, N)` is the composition-product of the law of `Λ` with the Poisson kernel.
* `TauCeti.Probability.IsCoxOnWindows.map_eq_bind`: the law of a Cox process is the mixture of the
  Poisson laws over the law of its director.
* `TauCeti.Probability.isCoxOnWindows_const_iff`: a Cox process with a deterministic director is a
  Poisson process.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Lemma 13.4 and Definition 13.5, p. 129.
* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 5.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {Λ : Ω → LocallyFiniteMeasure S} {N : Ω → PointMeasure S}

/-- **The Cox property on bounded windows**: `N` is a Cox process with director `Λ` if both are
measurable and, for pairwise disjoint measurable windows `A i` with compact closure, counts `k i`
and a measurable set `C` of locally finite measures, the probability that `Λ ∈ C` and that every
`A i` contains exactly `k i` points of `N` is the integral over `{Λ ∈ C}` of the product of the
Poisson probabilities of the `k i` with the random means `Λ (A i)`. -/
def IsCoxOnWindows (P : Measure Ω) (Λ : Ω → LocallyFiniteMeasure S) (N : Ω → PointMeasure S) :
    Prop :=
  Measurable Λ ∧ Measurable N ∧
    ∀ (n : ℕ) (A : Fin n → Set S) (k : Fin n → ℕ) (C : Set (LocallyFiniteMeasure S)),
      (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) → Pairwise (Disjoint on A) →
        MeasurableSet C →
          P {ω | Λ ω ∈ C ∧ ∀ i, (N ω).count (A i) = (k i : ℕ∞)} =
            ∫⁻ ω in Λ ⁻¹' C, ∏ i, poissonMeasure ((Λ ω : Measure S) (A i)).toNNReal {k i} ∂P

/-- The Cox property on bounded windows, unfolded to its window identities. -/
theorem isCoxOnWindows_iff :
    IsCoxOnWindows P Λ N ↔ Measurable Λ ∧ Measurable N ∧
      ∀ (n : ℕ) (A : Fin n → Set S) (k : Fin n → ℕ) (C : Set (LocallyFiniteMeasure S)),
        (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) → Pairwise (Disjoint on A) →
          MeasurableSet C →
            P {ω | Λ ω ∈ C ∧ ∀ i, (N ω).count (A i) = (k i : ℕ∞)} =
              ∫⁻ ω in Λ ⁻¹' C, ∏ i, poissonMeasure ((Λ ω : Measure S) (A i)).toNNReal {k i} ∂P :=
  (Iff.rfl)

namespace IsCoxOnWindows

/-- The director of a Cox process is measurable. -/
theorem measurable_director (h : IsCoxOnWindows P Λ N) : Measurable Λ :=
  (isCoxOnWindows_iff.1 h).1

/-- A Cox process is measurable as a map into the point measures. -/
theorem measurable (h : IsCoxOnWindows P Λ N) : Measurable N :=
  (isCoxOnWindows_iff.1 h).2.1

/-- The window identities of a Cox process, for windows indexed by any finite type. -/
theorem measure_setOf_mem_and_forall_count_eq (h : IsCoxOnWindows P Λ N) {ι : Type*} [Fintype ι]
    {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i)) (hAc : ∀ i, IsCompact (closure (A i)))
    (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) {C : Set (LocallyFiniteMeasure S)}
    (hC : MeasurableSet C) :
    P {ω | Λ ω ∈ C ∧ ∀ i, (N ω).count (A i) = k i} =
      ∫⁻ ω in Λ ⁻¹' C, ∏ i, poissonMeasure ((Λ ω : Measure S) (A i)).toNNReal {k i} ∂P := by
  let e := (Fintype.equivFin ι).symm
  have he := (isCoxOnWindows_iff.1 h).2.2 _ (A ∘ e) (k ∘ e) C (fun i ↦ ⟨hA _, hAc _⟩)
    (fun i j hij ↦ hd (e.injective.ne hij)) hC
  simp only [comp_apply] at he
  simp_rw [fun ω ↦ e.prod_comp fun i ↦ poissonMeasure ((Λ ω : Measure S) (A i)).toNNReal {k i}]
    at he
  rw [← he]
  congr 1 with ω
  simp [e.forall_congr_left]

end IsCoxOnWindows

section Kernel

variable {κ : Kernel (LocallyFiniteMeasure S) (PointMeasure S)}

/-- The mass that the composition-product with the Poisson kernel gives to the event of a window
identity is the right-hand side of the identity. -/
private theorem compProd_prod_setOf_forall_count_eq [SFinite P]
    (hκ : ∀ l, IsPoissonPointProcess (κ l) id (l : Measure S)) (hΛ : Measurable Λ)
    {n : ℕ} {A : Fin n → Set S} (hA : ∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i)))
    (hd : Pairwise (Disjoint on A)) (k : Fin n → ℕ) {C : Set (LocallyFiniteMeasure S)}
    (hC : MeasurableSet C) :
    (P.map Λ ⊗ₘ κ) (C ×ˢ {ξ | ∀ i, ξ.count (A i) = (k i : ℕ∞)}) =
      ∫⁻ ω in Λ ⁻¹' C, ∏ i, poissonMeasure ((Λ ω : Measure S) (A i)).toNNReal {k i} ∂P := by
  have := isMarkovKernel_of_isPoissonPointProcess hκ
  have hE := PointMeasure.measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ k i)
  rw [Measure.compProd_apply_prod hC hE, setLIntegral_map hC (κ.measurable_coe hE) hΛ]
  exact lintegral_congr fun ω ↦ (hκ (Λ ω)).measure_setOf_forall_count_eq (fun i ↦ (hA i).1)
    (fun i ↦ (hκ (Λ ω)).measure_lt_top_of_isCompact_closure (hA i).1 (hA i).2) hd k

/-- **The joint-law form of the Cox property**: on a σ-compact R₁ space whose open sets are
measurable, and for the Poisson kernel `κ`, a point process `N` is a Cox process with director `Λ`
on bounded windows if and only if the joint law of `(Λ, N)` is `(P.map Λ) ⊗ₘ κ`. -/
theorem isCoxOnWindows_iff_map_eq_compProd [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] [IsFiniteMeasure P]
    (hκ : ∀ l, IsPoissonPointProcess (κ l) id (l : Measure S))
    (hΛ : Measurable Λ) (hN : Measurable N) :
    IsCoxOnWindows P Λ N ↔ P.map (fun ω ↦ (Λ ω, N ω)) = P.map Λ ⊗ₘ κ := by
  have := isMarkovKernel_of_isPoissonPointProcess hκ
  have hΛN : Measurable fun ω ↦ (Λ ω, N ω) := hΛ.prodMk hN
  constructor
  · intro h
    refine Measure.ext_prod fun {C B} hC hB ↦ ?_
    -- For fixed `C`, compare the laws of the point measure on the events `Λ ∈ C` and `l ∈ C`.
    have hlaw : (P.restrict (Λ ⁻¹' C)).map N =
        ((P.map Λ ⊗ₘ κ).restrict (C ×ˢ univ)).map Prod.snd := by
      refine PointMeasure.map_eq_of_forall_measure_count_eq hN.aemeasurable
        measurable_snd.aemeasurable fun n A k hA hd ↦ ?_
      have hE := PointMeasure.measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ k i)
      have hEN : MeasurableSet {ω | ∀ i, (N ω).count (A i) = (k i : ℕ∞)} := hN hE
      have hr := Measure.map_snd_restrict_prod_apply (P.map Λ ⊗ₘ κ) C univ hE
      rw [Measure.map_apply measurable_snd hE, inter_univ] at hr
      rw [Measure.restrict_apply hEN, inter_comm]
      exact (h.measure_setOf_mem_and_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ (hA i).2)
        hd k hC).trans (hr.trans (compProd_prod_setOf_forall_count_eq hκ hΛ hA hd k hC)).symm
    have hB' := congrArg (fun Q ↦ Q B) hlaw
    rw [Measure.map_apply hΛN (hC.prod hB), mk_preimage_prod]
    simpa only [Measure.map_apply hN hB, Measure.restrict_apply (hN hB),
      Measure.map_snd_restrict_prod_apply _ C univ hB, inter_univ, inter_comm] using hB'
  · intro h
    refine isCoxOnWindows_iff.2 ⟨hΛ, hN, fun n A k C hA hd hC ↦ ?_⟩
    have hE := PointMeasure.measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ k i)
    rw [← compProd_prod_setOf_forall_count_eq hκ hΛ hA hd k hC, ← h,
      Measure.map_apply hΛN (hC.prod hE)]
    -- The event is, by definition, the preimage of `C ×ˢ {ξ | …}` under `(Λ, N)`.
    rfl

/-- **The law of a Cox process is a mixture of Poisson laws**: it is the average of the Poisson
kernel over the law of the director. -/
theorem IsCoxOnWindows.map_eq_bind [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [IsFiniteMeasure P] (hκ : ∀ l, IsPoissonPointProcess (κ l) id (l : Measure S))
    (h : IsCoxOnWindows P Λ N) : P.map N = (P.map Λ).bind κ := by
  have := isMarkovKernel_of_isPoissonPointProcess hκ
  rw [← Measure.snd_compProd, ← (isCoxOnWindows_iff_map_eq_compProd hκ h.measurable_director
    h.measurable).1 h, Measure.snd_map_prodMk h.measurable_director h.measurable]

end Kernel

/-- **Cox processes with a deterministic director are Poisson processes**: on a σ-compact R₁ space
whose open sets are measurable, the Cox property with constant director `l`, tested on bounded
windows, is the Poisson property with intensity `l`. -/
@[simp]
theorem isCoxOnWindows_const_iff [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [IsProbabilityMeasure P] {l : LocallyFiniteMeasure S} :
    IsCoxOnWindows P (fun _ ↦ l) N ↔ IsPoissonPointProcess P N (l : Measure S) := by
  constructor
  · intro h
    -- Compare `N` with the sampling model of the Poisson random measure with intensity `l`.
    have hQ := Measure.isPoissonRandomMeasure_poissonLaw (l : Measure S)
    have hN := PointMeasure.measurable_toMeasure.comp h.measurable
    refine hQ.of_identDistrib hN ⟨aemeasurable_id, hN.aemeasurable, Eq.symm ?_⟩
    refine Measure.map_eq_of_forall_measure_eval_eq_natCast hN.aemeasurable aemeasurable_id
      (fun A _ hAc ↦ ae_of_all _ fun ω ↦ ⟨_, by
        rw [← PointMeasure.coe_count, ← (N ω).natCast_toNat_count hAc]⟩)
      fun n A k hA hd ↦ ?_
    have hw := h.measure_setOf_mem_and_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ (hA i).2) hd k
      .univ
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const,
      measure_univ, mul_one, PointMeasure.count_eq_iff, ENat.toENNReal_coe] at hw
    exact hw.trans (hQ.measure_setOf_forall_eval_eq (fun i ↦ (hA i).1)
      (fun i ↦ (measure_mono subset_closure).trans_lt (hA i).2.measure_lt_top) hd k).symm
  · intro h
    refine isCoxOnWindows_iff.2 ⟨measurable_const, h.measurable, fun n A k C hA hd _ ↦ ?_⟩
    have hP := h.measure_setOf_forall_count_eq (fun i ↦ (hA i).1)
      (fun i ↦ h.measure_lt_top_of_isCompact_closure (hA i).1 (hA i).2) hd k
    by_cases hl : l ∈ C <;> simp [hl, hP]

end TauCeti.Probability
