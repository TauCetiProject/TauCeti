/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess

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

The laws of the Poisson processes with intensity `λ` form a Markov kernel `κ` from the locally
finite measures to the point measures. It is the only kernel with these fibres, and the window
identities hold exactly when the pair `(Λ, N)` has the law `(P.map Λ) ⊗ₘ κ`.

## Main definitions

* `TauCeti.Probability.IsCoxOnWindows P Λ N`: the Cox property of `N` with director `Λ`, tested on
  bounded windows jointly with the events of `Λ`.

## Main results

* `TauCeti.Probability.exists_poissonPointKernel`: there is exactly one kernel whose value at each
  locally finite measure `l` is the law of a Poisson process with intensity `l`.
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

/-- A kernel whose fibres are laws of Poisson processes is a Markov kernel. -/
private theorem isMarkovKernel_of_isPoissonPointProcess
    (hκ : ∀ l, IsPoissonPointProcess (κ l) id (l : Measure S)) : IsMarkovKernel κ :=
  ⟨fun l ↦ IsPoissonRandomMeasure.isProbabilityMeasure (hκ l)⟩

/-- **The Poisson kernel**: on a weakly locally compact σ-compact space with an arbitrary σ-algebra,
there is a kernel whose value at every locally finite measure `l` is the law of a Poisson process
with intensity `l`, and it is the only such kernel. -/
theorem exists_poissonPointKernel [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S] :
    ∃ κ : Kernel (LocallyFiniteMeasure S) (PointMeasure S),
      (∀ l : LocallyFiniteMeasure S, IsPoissonPointProcess (κ l) id (l : Measure S)) ∧
        ∀ κ' : Kernel (LocallyFiniteMeasure S) (PointMeasure S),
          (∀ l, IsPoissonPointProcess (κ' l) id (l : Measure S)) → κ' = κ := by
  have hex (l : LocallyFiniteMeasure S) := Measure.exists_isPoissonPointProcess (l : Measure S)
  choose Q _ hQ using hex
  have hm : Measurable Q := by
    simpa only [Measure.map_id] using
      IsPoissonPointProcess.measurable_map LocallyFiniteMeasure.measurable_toMeasure hQ
  refine ⟨⟨Q, hm⟩, hQ, fun κ' hκ' ↦ Kernel.ext fun l ↦ ?_⟩
  simpa only [Measure.map_id, Kernel.coe_mk] using ((hκ' l).identDistrib (hQ l)).map_eq

/-- Prescribing the counts of finitely many measurable windows is a measurable event. -/
private theorem measurableSet_setOf_forall_count_eq {n : ℕ} {A : Fin n → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (k : Fin n → ℕ) :
    MeasurableSet {ξ : PointMeasure S | ∀ i, ξ.count (A i) = (k i : ℕ∞)} := by
  rw [ofPred_forall]
  exact .iInter fun i ↦ PointMeasure.measurable_count (hA i) (measurableSet_singleton _)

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
  have hE := measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) k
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
      have hE := measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) k
      have hEN : MeasurableSet {ω | ∀ i, (N ω).count (A i) = (k i : ℕ∞)} := hN hE
      have hEs : MeasurableSet {p : LocallyFiniteMeasure S × PointMeasure S |
        ∀ i, p.2.count (A i) = (k i : ℕ∞)} := measurable_snd hE
      rw [Measure.restrict_apply hEN, Measure.restrict_apply hEs]
      convert (h.measure_setOf_mem_and_forall_count_eq (fun i ↦ (hA i).1) (fun i ↦ (hA i).2)
        hd k hC).trans (compProd_prod_setOf_forall_count_eq hκ hΛ hA hd k hC).symm using 2
      · ext ω
        simp [and_comm]
      · ext p
        simp [and_comm]
    have hB' := congrArg (fun Q ↦ Q B) hlaw
    simp only [Measure.map_apply hN hB, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (hN hB), Measure.restrict_apply (measurable_snd hB)] at hB'
    rw [Measure.map_apply hΛN (hC.prod hB), mk_preimage_prod, inter_comm, hB', prod_eq,
      prod_eq, preimage_univ, inter_univ, inter_comm]
  · intro h
    refine isCoxOnWindows_iff.2 ⟨hΛ, hN, fun n A k C hA hd hC ↦ ?_⟩
    have hE := measurableSet_setOf_forall_count_eq (fun i ↦ (hA i).1) k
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
