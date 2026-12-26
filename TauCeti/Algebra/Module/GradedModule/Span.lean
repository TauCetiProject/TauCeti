/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Internal

/-!
# Spans of homogeneous elements over graded scalars

A family of homogeneous vectors generates a homogeneous submodule even when its scalar ring
has nonzero graded pieces. The span is taken over the full scalar ring, while the grading
pieces are submodules over the smaller base semiring. This permits applying graded Nakayama
to generators whose degrees vary.
-/

public section

namespace TauCeti.InternalGrading

variable {k A M ιA ι : Type*} [DecidableEq ιA] [DecidableEq ι] [VAdd ιA ι]
  [Semiring k] [Semiring A] [Module k A] [AddCommMonoid M] [Module k M] [Module A M]
  (𝒜 : ιA → Submodule k A) [DirectSum.Decomposition 𝒜]
  {G : InternalGrading k M ι} [SetLike.GradedSMul 𝒜 G.piece]

include 𝒜 in
/-- The span over a graded scalar semiring of homogeneous elements is homogeneous, even when
the grading pieces are submodules only over the smaller scalar semiring. The degrees of the scalars
only need to act on the degrees of the module. -/
theorem isHomogeneous_span_of_gradedSMul (s : Set M)
    (hs : ∀ x ∈ s, ∃ d, x ∈ G.piece d) :
    _root_.DirectSum.SetLike.IsHomogeneous G.piece (Submodule.span A s) := by
  classical
  intro p x hx
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hx
  rw [DirectSum.coe_decompose_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨d, hd⟩ := hs (g i) (g i).property
  rw [← _root_.DirectSum.sum_support_decompose 𝒜 (c i), Finset.sum_smul,
    DirectSum.coe_decompose_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have h := SetLike.GradedSMul.smul_mem (_root_.DirectSum.decompose 𝒜 (c i) j).property hd
  by_cases hp : j +ᵥ d = p
  · subst hp
    rw [_root_.DirectSum.decompose_of_mem_same _ h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g i).property)
  · rw [_root_.DirectSum.decompose_of_mem_ne _ h hp]
    exact Submodule.zero_mem _

end TauCeti.InternalGrading
