/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningFunction
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import TauCeti.Topology.ConnectedComponents

/-!
# Defining functions for components of regular sublevels

A component of a regular sublevel is relatively clopen. Removing the other components leaves
an open neighbourhood on which the original function defines precisely the chosen component.
`TauCeti.exists_contMDiffMap_regular_definingFunction` globalizes this local defining function
without changing its nonpositive or strict negative locus.
-/

public section

open Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : M → ℝ} {a : ℝ}

/-- Every component of a regular sublevel of a `C^n` function, `1 ≤ n`, on a Hausdorff,
sigma-compact, finite-dimensional smooth manifold without boundary has a global regular `C^n`
defining function. Its strict negative locus is the component intersected with `{f < a}`. -/
theorem IsRegularValue.exists_contMDiffMap_regular_definingFunction_connectedComponentIn
    [T2Space M] [SigmaCompactSpace M] {n : ℕ∞} (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hf : ContMDiff I 𝓘(ℝ) n f) (hn : (1 : ℕ∞ω) ≤ n) (p : M) :
    ∃ g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯, IsRegularValue I 𝓘(ℝ) g 0 ∧
      {x | g x ≤ 0} = connectedComponentIn {x | f x ≤ a} p ∧
      {x | g x < 0} = connectedComponentIn {x | f x ≤ a} p ∩ {x | f x < a} := by
  let D := {x | f x ≤ a}
  let C := connectedComponentIn D p
  have : LocallyPathConnectedSpace D :=
    hreg.locallyPathConnectedSpace_setOfPred_le (isOpen_lt hf.continuous continuous_const)
      (fun _ _ ↦ (hf.of_le hn).contMDiffAt) fun _ _ ↦ BoundarylessManifold.isInteriorPoint
  have hD : IsClosed D := isClosed_le hf.continuous continuous_const
  have hCclosed : IsClosed C := hD.connectedComponentIn
  have hother : IsClosed (D \ C) := hD.sdiff_connectedComponentIn p
  have hlocal : {x | x ∈ (D \ C)ᶜ ∧ f x - a ≤ 0} = C := by
    simp only [sub_nonpos, ofPred_and, ofPred_mem_eq]
    rw [← sdiff_eq_compl_inter, sdiff_sdiff_cancel_left (connectedComponentIn_subset D p)]
  have hclosedLocal : IsClosed {x | x ∈ (D \ C)ᶜ ∧ f x - a ≤ 0} := by
    rw [hlocal]
    exact hCclosed
  obtain ⟨g, hg, -, hgle, hglt, -⟩ :=
    exists_contMDiffMap_regular_definingFunction (I := I) hother.isOpen_compl
      (hf.sub contMDiff_const).contMDiffOn hclosedLocal
      (fun x _ hx ↦ (isRegularPoint_sub_const a (f x)).comp
        (hreg.isRegularPoint (sub_eq_zero.mp hx)))
  refine ⟨g, hg, (Set.ext hgle).trans hlocal, ?_⟩
  have hlt : {x | f x < a} ⊆ D := fun _ hx ↦ (mem_ofPred_eq.mp hx).le
  have hlocal' : (D \ C)ᶜ ∩ D = C := by
    simpa only [sub_nonpos, ofPred_and, ofPred_mem_eq] using hlocal
  calc
    {x | g x < 0} = (D \ C)ᶜ ∩ {x | f x < a} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, hglt, sub_neg]
    _ = ((D \ C)ᶜ ∩ D) ∩ {x | f x < a} := by
      rw [inter_assoc, inter_eq_right.mpr hlt]
    _ = _ := congrArg (· ∩ {x | f x < a}) hlocal'

end TauCeti
