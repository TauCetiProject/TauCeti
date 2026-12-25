/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AEStabilizer
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup

/-!
# The Mautner phenomenon for a single event

If `s` preserves a null measurable event of finite measure up to null sets, then
the subgroup contracted by conjugation by `s` also preserves it up to null sets.
The proof applies `MeasureTheory.NullMeasurableSet.mem_aestabilizer_of_tendsto_mul_mul`
to powers of `s`. The related proof `TauCeti.preimage_smul_ae_eq_of_tendsto_conj`
uses an invariant event and a sequence of conjugating elements.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over
  local fields on homogeneous spaces, Invent. Math. 116 (1994), §10, pp. 386–387.
  The generalized Mautner argument motivates the event version here.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open Set Filter MulAction TauCeti
open TauCeti.ContinuousAut (conj)
open scoped ENNReal

namespace MeasureTheory.NullMeasurableSet

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {A : Set X}

/-- The Mautner phenomenon for a single event. If `s` preserves the event up to
a null set, then so does each element contracted by conjugation by `s`. -/
theorem contractingSubgroup_le_aestabilizer [IsTopologicalGroup G]
    (hA : NullMeasurableSet A μ) (hf : μ A ≠ ∞) {s : G}
    (hs : s ∈ aestabilizer G μ A) : contractingSubgroup (conj s) ≤ aestabilizer G μ A := by
  intro g hg
  have ht := mem_contractingSubgroup.mp hg
  simp only [ContinuousAut.iterate_conj] at ht
  have hp (n : ℕ) := (aestabilizer G μ A).pow_mem hs n
  refine hA.mem_aestabilizer_of_tendsto_mul_mul (u := fun n ↦ (s ^ n)⁻¹) (v := fun n ↦ s ^ n)
    hf ht (.of_forall fun n ↦ Subgroup.inv_mem _ (hp n)) (.of_forall hp) ?_
  simpa [mul_assoc] using (tendsto_const_nhds (x := g) (f := atTop (α := ℕ)))

end MeasureTheory.NullMeasurableSet
