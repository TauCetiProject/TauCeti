/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Probability.GraphicalModel.CondIndep
import TauCeti.Data.Finset.Pi
import TauCeti.Probability.Independence.Conditional

/-!
# Conditional independence for finite measures on configurations

`TauCeti.GraphicalModel.ofNNReal_margin_measure_singleton` identifies point-mass margins with
restriction-fiber masses. For a finite measure with measurable coordinate singletons,
`TauCeti.GraphicalModel.condIndep_iff_condIndepFun` identifies the point-mass conditional
independence identity with conditional independence of the coordinate restrictions, without
requiring disjoint coordinate sets.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The margin of the point masses of a finite measure is the mass of the restriction fiber. -/
@[simp] theorem ofNNReal_margin_measure_singleton
    [MeasurableSpace (∀ v, X v)] [MeasurableSingletonClass (∀ v, X v)]
    (μ : Measure (∀ v, X v)) [IsFiniteMeasure μ]
    (T : Finset V) (x : ∀ v, X v) :
    (↑(margin (fun y => (μ {y}).toNNReal) T x) : ℝ≥0∞) = μ (T.restrict ⁻¹' {T.restrict x}) := by
  classical
  have hfiber : ↑(univ.filter (fun y : ∀ v, X v => ∀ v ∈ T, y v = x v)) =
      T.restrict ⁻¹' {T.restrict x} := by
    ext y
    simp only [mem_coe, mem_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff, Finset.restrict, Subtype.forall]
  rw [margin_def, ENNReal.ofNNReal_finsetSum]
  simp only [ENNReal.coe_toNNReal (measure_ne_top μ _), sum_measure_singleton, hfiber]

/-- For a finite measure on finite configurations with measurable coordinate singletons,
the point-mass identity `CondIndep` is Mathlib conditional independence of the restrictions.
No disjointness of `A`, `B`, and `S` is required. -/
theorem condIndep_iff_condIndepFun [∀ v, MeasurableSpace (X v)]
    [∀ v, MeasurableSingletonClass (X v)] {μ : Measure (∀ v, X v)} [IsFiniteMeasure μ]
    {A B S : Finset V} :
    CondIndep (fun x => (μ {x}).toNNReal) A B S ↔
      A.restrict ⟂ᵢ[S.restrict, Finset.measurable_restrict S; μ] B.restrict := by
  rw [condIndep_iff, condIndepFun_iff_measure_fibers
    (Finset.measurable_restrict A) (Finset.measurable_restrict B) (Finset.measurable_restrict S)]
  refine forall_congr' fun x => ?_
  rw [← ENNReal.coe_inj, ENNReal.coe_mul, ENNReal.coe_mul]
  simp only [ofNNReal_margin_measure_singleton, Finset.preimage_singleton_restrict_union_eq_inter,
    Set.inter_comm, Set.inter_assoc]

end TauCeti.GraphicalModel
