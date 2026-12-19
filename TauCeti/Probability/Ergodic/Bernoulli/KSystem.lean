/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Ergodic.KSystem
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Process.Tail.InfinitePi

/-!
# Two-sided Bernoulli shifts are K-systems

* `TauCeti.isKSigmaAlgebra_shiftEquiv_one_infinitePi_const_cylinderEvents_Ici`: for the
  two-sided Bernoulli shift `(T x) n = x (n + 1)` on `ℤ → A`, the future `σ(x n : n ≥ 0)`
  (Mathlib's `cylinderEvents (Ici 0)`) is a K σ-algebra (`TauCeti.IsKSigmaAlgebra`), its tail
  being trivial by Kolmogorov's zero-one law. Hence two-sided Bernoulli shifts are K-systems
  (`TauCeti.isKSystem_shiftEquiv_one_infinitePi_const`).
* `TauCeti.not_comap_shiftEquiv_one_cylinderEvents_Iic_le`: on an alphabet with measurable
  singletons and two distinct points, the past `σ(x n : n ≤ 0)` is not mapped into itself by
  the shift.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift

namespace TauCeti

variable {A : Type*} [mA : MeasurableSpace A]

/-- **Two-sided Bernoulli shifts.** For every probability law `p` on `A`, the future
`σ(x n : n ≥ 0)` is a K σ-algebra for the two-sided shift `(T x) n = x (n + 1)` on
`infinitePi p`. (When `p` is not a probability measure, `infinitePi p` is `0` and the statement
holds trivially.) -/
theorem isKSigmaAlgebra_shiftEquiv_one_infinitePi_const_cylinderEvents_Ici (p : Measure A) :
    IsKSigmaAlgebra (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p)
      (cylinderEvents (Ici 0)) where
  le := cylinderEvents_le_pi
  comap_le := by
    rw [comap_shiftEquiv_cylinderEvents]
    refine cylinderEvents_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp only [mem_Ici] at hi ⊢
    omega
  generates s hs := by
    refine ⟨s, ?_, by rfl⟩
    rw [← cylinderEvents_univ] at hs
    refine MeasureTheory.cylinderEvents_le_iff.2 (fun k _ ↦ ?_) s hs
    refine Measurable.mono ?_ (le_iSup _ k.natAbs) le_rfl
    rw [comap_shiftEquiv_symm_iterate_cylinderEvents]
    refine measurable_cylinderEvent_apply ⟨k + k.natAbs, ?_, ?_⟩
    · rw [mem_Ici]
      omega
    · simp only [smul_neg, nsmul_one]
      omega
  tail_trivial s hs := by
    by_cases hp : IsProbabilityMeasure p
    swap
    · rw [MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hp (h 0)]
      exact Or.inl rfl
    -- The tail of the future is a tail event of the product: each finite `Λ` lies below some `n`.
    have ht : MeasurableSet[Probability.tailEvents] s := by
      refine Probability.measurableSet_tailEvents_iff.2 fun Λ ↦ ?_
      obtain ⟨m, hm⟩ := Λ.bddAbove
      have hn := MeasurableSpace.measurableSet_iInf.1 hs (m.toNat + 1)
      rw [comap_shiftEquiv_iterate_cylinderEvents] at hn
      refine cylinderEvents_mono ?_ s hn
      rintro _ ⟨i, hi, rfl⟩ hΛ
      have := hm hΛ
      simp only [mem_Ici, nsmul_one] at hi this
      omega
    rcases Probability.infinitePi_eq_zero_or_one_of_measurableSet_tailEvents
        (P := fun _ : ℤ ↦ p) ht with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff (Probability.tailEvents_le_pi s ht)).2 h)

/-- **Two-sided Bernoulli shifts are K-systems** (Sarig2023, Proposition 3.5). -/
theorem isKSystem_shiftEquiv_one_infinitePi_const (p : Measure A) :
    IsKSystem (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p) :=
  isKSystem_iff.2 ⟨cylinderEvents (Ici 0),
    isKSigmaAlgebra_shiftEquiv_one_infinitePi_const_cylinderEvents_Ici p⟩

/-- On an alphabet with measurable singletons and two distinct points, the past
`σ(x n : n ≤ 0)` is not mapped into itself by pulling back along the two-sided shift
`(T x) n = x (n + 1)`. -/
theorem not_comap_shiftEquiv_one_cylinderEvents_Iic_le [MeasurableSingletonClass A] {a b : A}
    (hab : a ≠ b) :
    ¬ MeasurableSpace.comap (shiftEquiv (A := A) (1 : ℤ)).toEquiv (cylinderEvents (Iic 0)) ≤
      cylinderEvents (Iic 0) := by
  intro h
  rw [comap_shiftEquiv_cylinderEvents] at h
  have h1 : (1 : ℤ) ∈ (1 + ·) '' Iic (0 : ℤ) := ⟨0, mem_Iic.2 le_rfl, add_zero 1⟩
  have hmem : MeasurableSet[cylinderEvents (Iic 0)] {x : ℤ → A | x 1 = a} :=
    h _ (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ A) h1 (measurableSet_singleton a))
  have hdep := hmem.dependsOn_of_cylinderEvents (x := fun _ ↦ a)
    (y := Function.update (fun _ ↦ a) 1 b) fun i hi ↦ ?_
  · simp only [mem_ofPred_eq, Function.update_self, eq_iff_iff] at hdep
    exact hab (hdep.1 trivial).symm
  · rw [mem_Iic] at hi
    rw [Function.update_of_ne (by omega)]

end TauCeti
