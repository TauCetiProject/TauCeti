/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Util.AssertNoSorry

/-! # Separability of `lp E p` over a countable index

Pure-kernel Mathlib extension proving separability and second-countability of dependent sequence
spaces lp E p over countable index types.

## Implementation Notes

Because fibers are bare NormedAddCommGroups, the proof spans coordinate ranges over Z and wraps
p != top inside Fact.
-/

@[expose] public section

open TopologicalSpace

namespace PhysProof

/-- Establishes `lp` (lp) in Separability of `lp E p` over a countable index. -/
theorem lp.separableSpace_of_countable {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SeparableSpace (lp E p) := by
  classical
  let s : Set (lp E p) := ⋃ i, Set.range (lp.single p i)
  have hsep : IsSeparable s :=
    IsSeparable.iUnion fun i => isSeparable_range (lp.isometry_single i).continuous
  have hspan : IsSeparable (Submodule.span ℤ s : Set (lp E p)) := hsep.span
  have hdense : Dense (Submodule.span ℤ s : Set (lp E p)) := by
    intro f
    have hsum := lp.hasSum_single hp f
    refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun t => ?_)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span (Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩)
  exact hdense.isSeparable_iff.1 hspan

/-- Establishes `lp` (lp) in Separability of `lp E p` over a countable index. -/
theorem lp.secondCountableTopology_of_countable {ι : Type*} [Countable ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SecondCountableTopology (lp E p) := by
  have := lp.separableSpace_of_countable (E := E) hp
  exact UniformSpace.secondCountable_of_separable (lp E p)

instance lp.instSeparableSpace {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] [hp : Fact (p ≠ ⊤)] : SeparableSpace (lp E p) :=
  lp.separableSpace_of_countable hp.out

instance lp.instSecondCountableTopology {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] [hp : Fact (p ≠ ⊤)] : SecondCountableTopology (lp E p) :=
  lp.secondCountableTopology_of_countable hp.out

example : SeparableSpace (lp (fun _ : ℕ => ℂ) 2) :=
  lp.separableSpace_of_countable (by norm_num)

example : SeparableSpace (lp (fun _ : ℕ => ℂ) 2) :=
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

example : SecondCountableTopology (lp (fun _ : ℕ => ℂ) 2) :=
  lp.secondCountableTopology_of_countable (by norm_num)

example : SeparableSpace (lp (fun n : ℕ => Fin n → ℂ) 2) :=
  lp.separableSpace_of_countable (by norm_num)

end PhysProof

end
