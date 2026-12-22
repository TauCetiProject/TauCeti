/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum

/-!
# Countable generation of Hilbert direct sums

A countable Hilbert direct sum of countably generated Hilbert C⋆-modules is countably generated,
by the images of the generators of the summands (`CStarModule.IsCountablyGenerated.hilbertSum`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 6.
-/

public section

open TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- A countable Hilbert direct sum of countably generated Hilbert C⋆-modules is countably
generated. -/
theorem CStarModule.IsCountablyGenerated.hilbertSum [Countable ι]
    (h : ∀ i, CStarModule.IsCountablyGenerated A (E i)) :
    CStarModule.IsCountablyGenerated A (hilbertSum A E) := by
  classical
  choose s hs hd using fun i ↦ CStarModule.isCountablyGenerated_iff.mp (h i)
  refine CStarModule.isCountablyGenerated_of_topologicalClosure_eq_top
    (s := ⋃ i, hilbertSum.single A E i '' s i)
    (Set.countable_iUnion fun i ↦ (hs i).image _) ?_
  refine hilbertSum.eq_top_of_isClosed_of_single_mem (Submodule.isClosed_topologicalClosure _)
    fun i x ↦ ?_
  -- The vectors sent into the closed span by the inclusion form a closed subspace of `E i`
  -- containing the generated one, which is dense.
  refine (hd i).induction (P := fun x ↦ hilbertSum.single A E i x ∈ Submodule.topologicalClosure _)
    (fun z hz ↦ Submodule.le_topologicalClosure _ ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage (hilbertSum.single A E i).continuous) x
  refine Submodule.span_induction (fun z ⟨a, y, hy, hz⟩ ↦ ?_) ?_ (fun _ _ _ _ h₁ h₂ ↦ ?_)
    (fun c _ _ h₁ ↦ ?_) hz
  · refine Submodule.subset_span ⟨a, _, Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩, ?_⟩
    rw [← hz, AdjointableMap.map_smul_coeff]
  · simp
  · rw [map_add]
    exact add_mem h₁ h₂
  · rw [map_smul]
    exact Submodule.smul_mem _ c h₁
