/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Generating
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator

/-!
# A future partition inside contracting leaves computes total entropy

Suppose equality of future labels puts two points of a conull set on one
contracting orbit. Then the two-sided labels generate by recurrence.
For a countable observation of finite entropy the Kolmogorov–Sinai theorem
identifies its entropy rate with total entropy.
-/

public section

open MeasureTheory MeasurableSpace MulAction Set
open scoped Topology ENNReal

namespace TauCeti

variable {X V Z : Type*} [MeasurableSpace X] [mZ : MeasurableSpace Z] {b : X → Z}

variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [OpensMeasurableSpace X] [StandardBorelSpace X]
  [Group V] [TopologicalSpace V] [MulAction V X] [ContinuousSMul V X]
  {μ : Measure X} [IsProbabilityMeasure μ] (A : ExpandingAction μ V)
  [Countable Z] [MeasurableSingletonClass Z]

/-- Suppose the countable label has finite entropy. If equal future labels force points
of a conull set onto one contracting orbit, the entropy rate of the label equals the
measure entropy of `A.T.symm`. -/
theorem ExpandingAction.measureEntropy_eq_partitionEntropyRate_of_mem_orbit (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u,
      futureLabel A.T.symm b y = futureLabel A.T.symm b x → y ∈ orbit V x) :
    TauCeti.measureEntropy μ A.T.symm = TauCeti.partitionEntropyRate μ A.T.symm b := by
  let a := A.T.symm.twoSidedLabel b
  have hi (x y : X) : a (A.T.symm y) = a (A.T.symm x) ↔ a y = a x := by
    simp only [funext_iff, a, MeasurableEquiv.twoSidedLabel_shift]
    exact ⟨fun h k ↦ by simpa using h (k - 1), fun h k ↦ h (k + 1)⟩
  have hs : ∀ x ∈ u, ∀ y ∈ u, a y = a x → y ∈ orbit V x := by
    intro x hx y hy h
    apply ho x hx y hy
    apply funext
    intro n
    have he := congrFun h ((n + 1 : ℕ) : ℤ)
    simp only [a, MeasurableEquiv.twoSidedLabel_apply, zpow_natCast, Equiv.Perm.coe_pow] at he
    rw [futureLabel_apply, futureLabel_apply]
    exact he
  have he : MeasurableSpace.comap a inferInstance = ⨆ k : ℤ,
      mZ.comap (fun x ↦ b ((A.T.symm.toEquiv ^ k) x)) := by
    rw [show a = _ from A.T.symm.twoSidedLabel_def b]
    exact MeasurableSpace.comap_process_pi (fun k : ℤ ↦ fun x ↦ b ((A.T.symm.toEquiv ^ k) x))
  apply TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator
    A.T.symm A.preserving_symm hb hfin
  rw [← he]
  have := nonempty_of_isProbabilityMeasure μ
  exact A.exists_measurableSet_comap_ae_eq_of_mem_orbit
    (A.T.symm.measurable_twoSidedLabel hb) hi hu hs

end TauCeti
