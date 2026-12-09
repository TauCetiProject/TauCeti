/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.CoverCount
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.MeasureTheory.Function.MeasurableSelection

/-!
# Weighted counting for dynamical covers

A finite dynamical cover bounds the entropy of a separated itinerary plus the mean of an
integrable weight. The bound is the log-sum-exp of the weights at the cover centers, plus the
weight oscillation on a dynamical ball and a binary-label cost. For orbit sums of a continuous
potential, this gives the finite-cover estimate used in the pressure variational lower bound.
-/

public section

open Dynamics Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X]

variable {μ : Measure X} [IsProbabilityMeasure μ]

private theorem labelEntropy_iteratedPartitionLabel_le_add_log_two
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : X → X}
    (hT : Measurable T) {ζ : X → ι ⊕ Unit} (hζ : Measurable ζ)
    {U : SetRel X X} (h : IsInlSeparated ζ U) {n m : ℕ}
    {a : X → Fin m} (ha : Measurable a) (c : Fin m → X)
    (hc : ∀ x, (x, c (a x)) ∈ dynEntourage T U n) :
    labelEntropy μ (iteratedPartitionLabel T ζ n) ≤ labelEntropy μ a + n * Real.log 2 := by
  let I := iteratedPartitionLabel T ζ n
  let p : X → Fin n → Bool := fun x k ↦ (I x k).isLeft
  have hI : Measurable I := measurable_iteratedPartitionLabel hT hζ n
  have hp : Measurable p := measurable_pi_iff.2 fun k ↦
    (measurable_of_finite (Sum.isLeft : ι ⊕ Unit → Bool)).comp ((measurable_pi_iff.1 hI) k)
  have hf : I.FactorsThrough (fun x ↦ (a x, p x)) := by
    intro x y hxy
    have haeq : a x = a y := congrArg Prod.fst hxy
    have hpeq := congrArg Prod.snd hxy
    exact h.iteratedPartitionLabel_eq (hc x) (haeq ▸ hc y) (congrFun hpeq)
  let g := Function.extend (fun x ↦ (a x, p x)) I (fun _ _ ↦ Sum.inr ())
  have heq : g ∘ (fun x ↦ (a x, p x)) = I := hf.extend_comp _
  have hcomp : countablePartitionEntropy μ I ≤
      countablePartitionEntropy μ (fun x ↦ (a x, p x)) := by
    rw [← heq]
    exact countablePartitionEntropy_comp_le _ g
  have hbound := hcomp.trans (countablePartitionEntropy_pair_le_add ha hp)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨countablePartitionEntropy_ne_top μ a, countablePartitionEntropy_ne_top μ p⟩) hbound
  rw [ENNReal.toReal_add (countablePartitionEntropy_ne_top μ a)
    (countablePartitionEntropy_ne_top μ p),
    toReal_countablePartitionEntropy, toReal_countablePartitionEntropy,
    toReal_countablePartitionEntropy] at hreal
  refine hreal.trans (add_le_add le_rfl ?_)
  have hcard := (labelEntropy_nonneg_le_log_card (μ := μ) hp).2
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] using hcard

/-- A finite dynamical cover bounds itinerary entropy plus the mean of the potential. The
oscillation term controls the difference between a point and its chosen cover center. -/
theorem IsInlSeparated.labelEntropy_iteratedPartitionLabel_add_integral_le
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : X → X}
    (hT : Measurable T) {ζ : X → ι ⊕ Unit} (hζ : Measurable ζ)
    {U : SetRel X X} (h : IsInlSeparated ζ U) {n : ℕ} {s : Finset X}
    (hs : IsDynCoverOf T univ U n s)
    (hm : ∀ y ∈ s, MeasurableSet {x | (x, y) ∈ dynEntourage T U n})
    {W : X → ℝ} (hW : Integrable W μ) {δ : ℝ}
    (hosc : ∀ x y, (x, y) ∈ dynEntourage T U n → W x ≤ W y + δ) :
    labelEntropy μ (iteratedPartitionLabel T ζ n) + (∫ x, W x ∂μ) ≤
      n * Real.log 2 + δ + Real.log (∑ y ∈ s, Real.exp (W y)) := by
  classical
  let e := (Fintype.equivFin s).symm
  let c (i : Fin (Fintype.card s)) : X := e i
  let F (i : Fin (Fintype.card s)) := {x | (x, c i) ∈ dynEntourage T U n}
  obtain ⟨a, ha, hac⟩ := exists_measurable_mem_fin_cover (fun i ↦ hm _ (e i).property)
    (fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := hs (mem_univ x)
      exact ⟨e.symm ⟨y, hy⟩, by simpa only [F, c, Equiv.apply_symm_apply, mem_ofPred_eq] using hxy⟩)
  have hH := labelEntropy_iteratedPartitionLabel_le_add_log_two (μ := μ) hT hζ h ha c hac
  have hG := labelEntropy_add_integral_le_log_sum_exp (μ := μ) ha (W ∘ c)
  have hI : Integrable (fun x ↦ W (c (a x))) μ :=
    (Integrable.of_finite (μ := Measure.map a μ) (f := W ∘ c)).comp_aemeasurable
      ha.aemeasurable
  have hE := integral_mono hW (hI.add (integrable_const δ)) fun x ↦ hosc x _ (hac x)
  rw [integral_add' hI (integrable_const δ), integral_const, probReal_univ,
    one_smul] at hE
  have he : ∑ i, Real.exp (W (c i)) = ∑ y ∈ s, Real.exp (W y) := by
    rw [← Finset.sum_coe_sort s (fun y ↦ Real.exp (W y))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Function.comp_apply, he] at hG
  linarith

end TauCeti
