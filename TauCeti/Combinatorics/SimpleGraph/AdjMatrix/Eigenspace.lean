/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Covering
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# The automorphism action on adjacency eigenspaces

A graph isomorphism transports functions by composition with its inverse and intertwines the
adjacency operators. Consequently each adjacency eigenspace carries a linear representation of
the automorphism group, with action `φ • f = f ∘ φ.symm`. These representations express the
constraints that the adjacency spectrum imposes on graph symmetry, including when the
eigenspaces are one-dimensional.

The adjacency calculation uses the pullback theorem for graph coverings. The eigenspaces and
representations are Mathlib's `Module.End.eigenspace` and `Representation`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §1.6.
-/

public section

open Matrix

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Transport by a graph isomorphism intertwines adjacency operators. -/
theorem Iso.adjMatrix_mulVec_comp_symm {R : Type*} [NonAssocSemiring R]
    (e : G ≃g H) (f : V → R) :
    H.adjMatrix R *ᵥ (f ∘ e.symm) = (G.adjMatrix R *ᵥ f) ∘ e.symm :=
  e.symm.isCovering.adjMatrix_mulVec_comp_eq f

/-- Graph isomorphisms transport adjacency eigenspaces, preserving the eigenvalue. -/
theorem Iso.comp_symm_mem_adjEigenspace_iff {R : Type*} [CommRing R]
    (e : G ≃g H) (θ : R) (f : V → R) :
    f ∘ e.symm ∈ Module.End.eigenspace (H.adjMatrix R).mulVecLin θ ↔
      f ∈ Module.End.eigenspace (G.adjMatrix R).mulVecLin θ := by
  simp only [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    e.adjMatrix_mulVec_comp_symm, ← Pi.smul_comp]
  exact (Function.Surjective.injective_comp_right e.symm.surjective).eq_iff

variable (G) (R : Type*) [CommRing R]

/-- The linear representation of graph automorphisms on an adjacency eigenspace.
An automorphism acts by composition with its inverse. -/
def adjEigenspaceRepresentation (θ : R) :
    Representation R (G ≃g G) (Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) where
  toFun φ :=
    { toFun := fun f ↦ ⟨(f : V → R) ∘ φ.symm,
        (φ.comp_symm_mem_adjEigenspace_iff θ f).mpr f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; rfl
  map_mul' φ ψ := by ext f x; rfl

/-- Evaluation of the automorphism representation on an adjacency eigenfunction. -/
@[simp]
theorem adjEigenspaceRepresentation_apply (θ : R) (φ : G ≃g G)
    (f : Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) (x : V) :
    (G.adjEigenspaceRepresentation R θ φ f : V → R) x = (f : V → R) (φ.symm x) := (rfl)

end SimpleGraph
