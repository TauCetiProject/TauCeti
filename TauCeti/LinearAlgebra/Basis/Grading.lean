/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# Coordinates in a homogeneous basis over a graded ring

If a basis vector has degree `d`, its coordinate functional has degree `-d`.
The coefficient ring may have nonzero graded pieces away from degree zero. Thus a
homogeneous vector of degree `p` has its corresponding coordinate in degree `p-d`,
rather than a coordinate that necessarily vanishes when `p ≠ d`.
-/

public section

namespace Module.Basis

open TauCeti

variable {k A M I : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [Module A M]
  (b : Basis I A M) (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (G : InternalGrading k M ℤ) [SetLike.GradedSMul 𝒜 G.piece]
  {d : I → ℤ}

/-- A coordinate functional for a homogeneous basis has the negative of its basis vector's
degree, over the whole graded coefficient ring. -/
theorem isHomogeneous_coord_of_mem (hb : ∀ i, b i ∈ G.piece (d i)) (i : I) :
    LinearMap.IsHomogeneous (b.coord i) G.piece 𝒜 (-d i) := by
  classical
  let H := InternalGrading.ofDecomposition 𝒜
  have heq : G.homogeneousPartOfGradedSMul H 𝒜 (b.coord i) (-d i) = b.coord i := by
    apply b.ext
    intro j
    rw [G.homogeneousPartOfGradedSMul_apply_of_mem H 𝒜 _ _ (hb j)]
    by_cases h : j = i
    · subst j
      simp only [coord_apply, repr_self, Finsupp.single_eq_same]
      exact DirectSum.decompose_of_mem_same H.piece (by
        simpa only [H, InternalGrading.ofDecomposition_piece, add_neg_cancel] using
          SetLike.one_mem_graded 𝒜)
    · simp [coord_apply, h]
  rw [← heq]
  simpa only [H, InternalGrading.ofDecomposition_piece] using
    G.isHomogeneous_homogeneousPartOfGradedSMul H 𝒜 (b.coord i) (-d i)

end Module.Basis
