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

variable {k A M : Type*} [Semiring k] [Semiring A] [Module k A]
  [AddCommMonoid M] [Module k M] [Module A M]
  (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜]
  {G : InternalGrading k M ℤ} [SetLike.GradedSMul 𝒜 G.piece]

include 𝒜 in
/-- The span over a graded scalar semiring of homogeneous elements is homogeneous, even when
the grading pieces are submodules only over the smaller scalar semiring. -/
theorem isHomogeneous_span_of_gradedSMul (s : Set M)
    (hs : ∀ x ∈ s, ∃ d, x ∈ G.piece d) :
    _root_.DirectSum.SetLike.IsHomogeneous G.piece (Submodule.span A s) := by
  classical
  intro p x hx
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hx
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨d, hd⟩ := hs (g i) (g i).property
  have h := _root_.DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 G.piece hd
    (a := c i) (i := p - d)
  rw [sub_add_cancel] at h
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (g i).property)

end TauCeti.InternalGrading
