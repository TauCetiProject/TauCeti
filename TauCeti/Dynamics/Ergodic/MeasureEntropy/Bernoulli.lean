/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Probability.Ergodic.Bernoulli.Shift
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Independent
import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Entropy of a countable Bernoulli shift

The Kolmogorov–Sinai entropy of the one-sided or two-sided Bernoulli shift is the entropy
of the alphabet law. The coordinate-zero label generates in the relevant time directions,
and its forward iterates are independent. Finite coarsenings that retain any prescribed
finite set of symbols give the lower bound even when the alphabet entropy is infinite.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal Function

namespace TauCeti

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

omit [Countable A] in
private theorem countablePartitionEntropy_eval_infinitePi {ι : Type*} (i : ι)
    (p : Measure A) [IsProbabilityMeasure p] :
    countablePartitionEntropy (Measure.infinitePi fun _ : ι ↦ p) (fun x ↦ x i) =
      countablePartitionEntropy p id := by
  have h : MeasurePreserving (fun x : ι → A ↦ x i) (Measure.infinitePi fun _ : ι ↦ p) p :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ i⟩
  simpa only [Function.id_comp] using countablePartitionEntropy_comp_of_measurePreserving h
    (a := id) measurable_id

private theorem measureEntropy_eq_of_iIndepFun_of_entropy_ne_top {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {a : X → A} (ha : Measurable a)
    (hind : iIndepFun (fun k x ↦ a (T^[k] x)) μ)
    (hfin : countablePartitionEntropy μ a ≠ ∞ →
      measureEntropy μ T = partitionEntropyRate μ T a) :
    measureEntropy μ T = countablePartitionEntropy μ a := by
  rcases eq_or_ne (countablePartitionEntropy μ a) ∞ with htop | hne
  · rw [htop]
    exact top_le_iff.1 (htop ▸ countablePartitionEntropy_le_measureEntropy_of_iIndepFun hT ha hind)
  · exact (hfin hne).trans (partitionEntropyRate_of_iIndepFun hT ha hind)

/-- The one-sided countable Bernoulli shift has the entropy of the alphabet law, with value
`∞` when the sum of the single-symbol entropies diverges. -/
theorem measureEntropy_bernoulliShift (p : Measure A) [IsProbabilityMeasure p] :
    measureEntropy (Measure.infinitePi fun _ : ℕ ↦ p) (shift A) =
      countablePartitionEntropy p id := by
  let ρ := Measure.infinitePi fun _ : ℕ ↦ p
  let a (x : ℕ → A) := x 0
  have hT : MeasurePreserving (shift A) ρ ρ :=
    (Measure.ergodic_shift_infinitePi_const p).toMeasurePreserving
  have ha : Measurable a := measurable_pi_apply 0
  have hH : countablePartitionEntropy ρ a = countablePartitionEntropy p id :=
    countablePartitionEntropy_eval_infinitePi 0 p
  have hind : iIndepFun (fun k x ↦ a ((shift A)^[k] x)) ρ := by
    simpa only [a, shift_iterate_apply, zero_add, id_eq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ p) (X := fun _ ↦ id) fun _ ↦ measurable_id)
  rw [← hH]
  refine measureEntropy_eq_of_iIndepFun_of_entropy_ne_top hT ha hind fun hfin ↦ ?_
  have hgen (s : Set (ℕ → A)) (hs : MeasurableSet s) :
      ∃ t : Set (ℕ → A), MeasurableSet[⨆ k : ℕ,
        MeasurableSpace.comap (fun x ↦ a ((shift A)^[k] x)) inferInstance] t ∧ s =ᵐ[ρ] t := by
    have he : (⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ a ((shift A)^[k] x)) inferInstance) =
        (inferInstance : MeasurableSpace (ℕ → A)) := by
      simp only [a, shift_iterate_apply, zero_add, MeasurableSpace.pi]
    exact ⟨s, he.symm ▸ hs, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  exact measureEntropy_eq_partitionEntropyRate_of_generator hT ha hfin hgen

open SymbolicDynamics.FullShift in
omit [MeasurableSingletonClass A] [Countable A] in
private theorem eval_zero_shiftEquiv_zpow (x : ℤ → A) (k : ℤ) :
    ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0 = x k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [Equiv.Perm.coe_pow, shift_iterate]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def]
    simp [MeasurableEquiv.coe_toEquiv_symm, shift_iterate]

open SymbolicDynamics.FullShift in
/-- The two-sided countable Bernoulli shift has the entropy of the alphabet law, including
infinite entropy. -/
theorem measureEntropy_bernoulliShift_twoSided (p : Measure A) [IsProbabilityMeasure p] :
    measureEntropy (Measure.infinitePi fun _ : ℤ ↦ p) (SymbolicDynamics.FullShift.shift (1 : ℤ)) =
      countablePartitionEntropy p id := by
  let ρ := Measure.infinitePi fun _ : ℤ ↦ p
  let e := shiftEquiv (A := A) (1 : ℤ)
  let a (x : ℤ → A) := x 0
  have hT : MeasurePreserving e ρ ρ := measurePreserving_shiftEquiv p 1
  have ha : Measurable a := measurable_pi_apply 0
  have hH : countablePartitionEntropy ρ a = countablePartitionEntropy p id :=
    countablePartitionEntropy_eval_infinitePi 0 p
  have hind : iIndepFun (fun k x ↦ a (e^[k] x)) ρ := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℤ ↦ p) (X := fun _ ↦ id)
      fun _ ↦ measurable_id).precomp (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ))
    simpa [a, e, shift_iterate, shift_apply] using h
  have he' : measureEntropy ρ e = countablePartitionEntropy ρ a := by
    refine measureEntropy_eq_of_iIndepFun_of_entropy_ne_top hT ha hind fun hfin ↦ ?_
    have hgen (s : Set (ℤ → A)) (hs : MeasurableSet s) :
        ∃ t : Set (ℤ → A), MeasurableSet[⨆ k : ℤ,
          MeasurableSpace.comap (fun x ↦ a ((e.toEquiv ^ k) x)) inferInstance] t ∧ s =ᵐ[ρ] t := by
      have he : (⨆ k : ℤ, MeasurableSpace.comap (fun x ↦ a ((e.toEquiv ^ k) x)) inferInstance) =
          (inferInstance : MeasurableSpace (ℤ → A)) := by
        simp only [a, e, eval_zero_shiftEquiv_zpow, MeasurableSpace.pi]
      exact ⟨s, he.symm ▸ hs, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
    exact measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator e hT ha hfin hgen
  simpa only [e, coe_shiftEquiv, hH] using he'

end TauCeti
