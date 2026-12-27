/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated

/-!
# Countable generation of a direct sum of two Hilbert C⋆-modules

The direct sum `C⋆ᵐᵒᵈ(A, E × F)` of two Hilbert C⋆-modules is countably generated if and only if
`E` and `F` are.

## Main statements

* `CStarModule.IsCountablyGenerated.prod`: the direct sum of two countably generated modules is
  countably generated.
* `CStarModule.isCountablyGenerated_prod_iff`: countable generation of a direct sum.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open TauCeti TauCeti.AdjointableMap WithCStarModule
open scoped WithCStarModule

namespace CStarModule

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- The direct sum of two countably generated Hilbert C⋆-modules is countably generated, by the
two families of generators together. -/
theorem IsCountablyGenerated.prod (hE : IsCountablyGenerated A E)
    (hF : IsCountablyGenerated A F) : IsCountablyGenerated A C⋆ᵐᵒᵈ(A, E × F) := by
  obtain ⟨s, hs, hsd⟩ := isCountablyGenerated_iff.1 hE
  obtain ⟨t, ht, htd⟩ := isCountablyGenerated_iff.1 hF
  refine isCountablyGenerated_of_topologicalClosure_eq_top
    ((hs.image (inl A E F)).union (ht.image (inr A E F))) (eq_top_iff.2 fun z _ ↦ ?_)
  set P := (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ inl A E F '' s ∪ inr A E F '' t,
    a • x = z}).topologicalClosure
  have hPc : IsClosed (P : Set C⋆ᵐᵒᵈ(A, E × F)) := Submodule.isClosed_topologicalClosure _
  have hl (x : E) : inl A E F x ∈ P := by
    refine hsd.induction (P := fun x ↦ inl A E F x ∈ P) (fun x hx ↦ ?_)
      (hPc.preimage (map_continuous (inl A E F))) x
    refine Submodule.span_induction ?_ (by simp only [map_zero, zero_mem])
      (fun x y _ _ hx hy ↦ by simpa only [map_add] using add_mem hx hy)
      (fun c x _ hx ↦ by simpa only [map_smul] using P.smul_mem c hx) hx
    rintro _ ⟨a, x, hx, rfl⟩
    exact Submodule.le_topologicalClosure _ <| Submodule.subset_span
      ⟨a, _, Or.inl ⟨x, hx, rfl⟩, ((inl A E F).map_smul_coeff a x).symm⟩
  have hr (y : F) : inr A E F y ∈ P := by
    refine htd.induction (P := fun y ↦ inr A E F y ∈ P) (fun y hy ↦ ?_)
      (hPc.preimage (map_continuous (inr A E F))) y
    refine Submodule.span_induction ?_ (by simp only [map_zero, zero_mem])
      (fun x y _ _ hx hy ↦ by simpa only [map_add] using add_mem hx hy)
      (fun c x _ hx ↦ by simpa only [map_smul] using P.smul_mem c hx) hy
    rintro _ ⟨a, y, hy, rfl⟩
    exact Submodule.le_topologicalClosure _ <| Submodule.subset_span
      ⟨a, _, Or.inr ⟨y, hy, rfl⟩, ((inr A E F).map_smul_coeff a y).symm⟩
  rw [← inl_fst_add_inr_snd z]
  exact add_mem (hl _) (hr _)

/-- A direct sum of two Hilbert C⋆-modules is countably generated if and only if both summands
are. -/
theorem isCountablyGenerated_prod_iff : IsCountablyGenerated A C⋆ᵐᵒᵈ(A, E × F) ↔
    IsCountablyGenerated A E ∧ IsCountablyGenerated A F :=
  ⟨fun h ↦ ⟨h.of_adjoint_comp_self_eq_id adjoint_inl_comp_inl,
    h.of_adjoint_comp_self_eq_id adjoint_inr_comp_inr⟩, fun h ↦ h.1.prod h.2⟩

end CStarModule
