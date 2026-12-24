/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Laws of finite sums of independent random variables

This file identifies the law of a finite sum of independent random variables with common law
`μ` as the corresponding convolution power of `μ`.

An independent natural-valued count gives the mixture of these convolution powers. This is
the random-sum construction underlying compound Poisson laws; the count may have any law,
and zero counts select the empty sum.

For a finite product of copies of a σ-finite measure `μ`, the law of the sum of the coordinates is
the convolution power as well (`MeasureTheory.Measure.map_sum_pi_eq_convolutionPower`). The file
gives the mass of the event that this sum lies in a set (`MeasureTheory.Measure.pi_setOf_sum_mem`),
and of this event together with a prescribed value of one coordinate
(`MeasureTheory.Measure.pi_setOf_eq_and_sum_mem`).
-/

public section

noncomputable section

open MeasureTheory
open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω}
  {μ : Measure α} {X : ι → Ω → α}

/-- A finite sum of independent random variables with common law `μ` has law the corresponding
convolution power of `μ`. -/
theorem iIndepFun.hasLaw_finset_sum_convolutionPower (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (s : Finset ι) :
    HasLaw (∑ i ∈ s, X i) (μ.convolutionPower s.card) P := by
  classical
  have := hindep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Measure.convolutionPower_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ => by simp)
  | @insert i s hi ih =>
      have hindep' : IndepFun (∑ j ∈ s, X j) (X i) P :=
        hindep.indepFun_finsetSum_of_notMem₀ (fun j => (hX j).aemeasurable) hi
      have : IsProbabilityMeasure μ := (hX i).isProbabilityMeasure_iff.mp ‹_›
      have hsum := IndepFun.hasLaw_add ih (hX i) hindep'
      simpa [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Measure.convolutionPower_succ, add_comm] using hsum

/-- The sum of a finite independent family with common law `μ` has law the convolution power
indexed by the cardinality of the family. -/
theorem iIndepFun.hasLaw_sum_convolutionPower [Fintype ι] (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    HasLaw (∑ i, X i) (μ.convolutionPower (Fintype.card ι)) P := by
  simpa using hindep.hasLaw_finset_sum_convolutionPower hX Finset.univ

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The sum of the coordinates of a finite product law has the corresponding convolution law. -/
theorem hasLaw_sum_pi_convolutionPower {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityTheory.HasLaw (fun x : Fin n → α ↦ ∑ i, x i) (μ.convolutionPower n)
      (Measure.pi fun _ ↦ μ) := by
  simpa only [Finset.sum_fn, id_eq, Fintype.card_fin] using
    (ProbabilityTheory.iIndepFun_pi
      (fun _ : Fin n ↦ measurable_id.aemeasurable)).hasLaw_sum_convolutionPower
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw)

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

/-- Under an infinite product of copies of `μ`, the sum of the coordinates in a finite set `s` has
law the convolution power of `μ` of exponent `s.card`. -/
theorem hasLaw_finset_sum_infinitePi_convolutionPower {ι : Type*} (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Finset ι) :
    ProbabilityTheory.HasLaw (fun x : ι → α ↦ ∑ i ∈ s, x i) (μ.convolutionPower s.card)
      (Measure.infinitePi fun _ ↦ μ) := by
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)
  simpa only [Finset.sum_fn] using
    hiid.iIndepFun.hasLaw_finset_sum_convolutionPower hiid.hasLaw s

/-- Summing the coordinates of a finite product of a σ-finite measure gives its convolution
power indexed by the cardinality of the product. This includes the empty product. -/
theorem map_sum_pi_eq_convolutionPower {ι : Type*} [Fintype ι] (μ : Measure α) [SigmaFinite μ] :
    (Measure.pi fun _ : ι ↦ μ).map (fun x ↦ ∑ i, x i) =
      μ.convolutionPower (Fintype.card ι) := by
  have hfin (n : ℕ) : (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ ∑ i, x i) =
      μ.convolutionPower n := by
    induction n with
    | zero => simp
    | succ n ih =>
      -- Split off the first coordinate.
      have hsum : (fun x : Fin (n + 1) → α ↦ ∑ i, x i) =
          (fun p : α × α ↦ p.1 + p.2) ∘ Prod.map id (fun x : Fin n → α ↦ ∑ i, x i) ∘
            MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0 :=
        funext fun x ↦ Fin.sum_univ_succAbove x 0
      rw [hsum, ← map_map (by fun_prop) (by fun_prop), ← map_map (by fun_prop) (by fun_prop),
        (measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0).map_eq,
        ← map_prod_map _ _ measurable_id (by fun_prop), map_id, ih, convolutionPower_succ', conv]
  have he := (TauCeti.measurePreserving_pi_comp_equiv (fun _ : ι ↦ μ)
    (Fintype.equivFin ι).symm).map_eq
  rw [← hfin, ← he, map_map (by fun_prop) (by fun_prop)]
  congr 1
  exact funext fun x ↦ ((Fintype.equivFin ι).symm.sum_comp x).symm

/-- Under a finite product of copies of a σ-finite measure `μ`, the event that the sum of the
coordinates lies in a measurable set `T` has the mass of `T` under the convolution power of `μ`
indexed by the cardinality of the product. -/
theorem pi_setOf_sum_mem {ι : Type*} [Fintype ι] (μ : Measure α) [SigmaFinite μ] {T : Set α}
    (hT : MeasurableSet T) :
    Measure.pi (fun _ : ι ↦ μ) {x | ∑ i, x i ∈ T} = μ.convolutionPower (Fintype.card ι) T :=
  have hlaw : ProbabilityTheory.HasLaw (fun x : ι → α ↦ ∑ i, x i)
      (μ.convolutionPower (Fintype.card ι)) (Measure.pi fun _ ↦ μ) :=
    ⟨by fun_prop, map_sum_pi_eq_convolutionPower μ⟩
  hlaw.measure_eq (p := (· ∈ T)) hT

/-- **A prescribed coordinate and the sum.** Under a finite product of copies of a σ-finite measure
`μ`, the event that the coordinate at `i` is `a` and that the sum of all coordinates lies in a
measurable set `T` has mass `μ {a}` times the mass, under the convolution power of `μ` for the other
coordinates, of the values that `a` completes to an element of `T`. It does not depend on `i`. -/
theorem pi_setOf_eq_and_sum_mem {ι : Type*} [Fintype ι] (μ : Measure α) [SigmaFinite μ]
    (i : ι) (a : α) {T : Set α} (hT : MeasurableSet T) :
    Measure.pi (fun _ : ι ↦ μ) {x | x i = a ∧ ∑ j, x j ∈ T} =
      μ {a} * μ.convolutionPower (Fintype.card ι - 1) {r | a + r ∈ T} := by
  classical
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := Set.card_ne_eq i
  have hT' : MeasurableSet {r | a + r ∈ T} := measurable_const_add a hT
  rw [← hcard, ← pi_setOf_sum_mem μ hT', ← prod_prod,
    ← (TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ μ) i).measure_preimage_equiv]
  congr 1
  ext x
  have hsum : ∑ j, x j = x i + ∑ j : {j // j ≠ i}, x j := Fintype.sum_eq_add_sum_subtype_ne x i
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
    MeasurableEquiv.piSplitAt_apply, hsum]
  exact and_congr_right fun h ↦ by rw [h]

/-- Summing an independent sequence up to a separately drawn natural-valued count gives the
mixture of convolution powers against the count law. No finiteness assumption on that law
or moment assumption on the jumps is required. -/
theorem map_sum_range_prod_infinitePi (ρ : Measure ℕ) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun z => ∑ i ∈ Finset.range z.1, z.2 i) = ρ.bind μ.convolutionPower := by
  classical
  have hsum : Measurable (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i
  rw [prod_eq_of_sfinite, map_bind Measurable.map_prodMk_left.aemeasurable
    hsum.aemeasurable]
  congr 1
  funext n
  rw [map_map hsum measurable_prodMk_left]
  simpa only [Finset.card_range, Function.comp_def] using
    (hasLaw_finset_sum_infinitePi_convolutionPower μ (Finset.range n)).map_eq

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {ρ : Measure ℕ}
  {X : ℕ → Ω → α} {N : Ω → ℕ}

/-- A random prefix sum of iid jumps has the mixture of convolution powers as its law when
the count is independent of the entire jump sequence. Almost-everywhere measurability of
the jumps suffices. -/
theorem iIndepFun.hasLaw_sum_range_bind (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hN : HasLaw N ρ P)
    (hNX : IndepFun N (fun ω i => X i ω) P) :
    HasLaw (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) (ρ.bind μ.convolutionPower) P := by
  classical
  have := hindep.isProbabilityMeasure
  have := (hX 0).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  have hseq : AEMeasurable (fun ω i => X i ω) P :=
    aemeasurable_pi_iff.2 fun i => (hX i).aemeasurable
  have hpair := hNX.hasLaw_prod hN (hindep.hasLaw_infinitePi hX hseq)
  have hsum : Measurable (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i
  have hlaw : HasLaw (fun z : ℕ × (ℕ → α) => ∑ i ∈ Finset.range z.1, z.2 i)
      (ρ.bind μ.convolutionPower) (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)) :=
    ⟨hsum.aemeasurable, Measure.map_sum_range_prod_infinitePi ρ μ⟩
  exact hlaw.fun_comp hpair

end ProbabilityTheory
