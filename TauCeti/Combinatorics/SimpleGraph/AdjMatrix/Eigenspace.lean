/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Covering
public import TauCeti.RepresentationTheory.FunLeft
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The automorphism action on adjacency eigenspaces

A graph isomorphism transports functions by composition with its inverse and intertwines the
adjacency operators. Consequently each adjacency eigenspace carries a linear representation of
the automorphism group, with action `φ • f = f ∘ φ.symm`. The file proves eigenspace transport and
defines the representation on each eigenspace. These actions are intended for studying graph
automorphisms when the adjacency spectrum is simple.

The adjacency calculation uses the pullback theorem for graph coverings. The eigenspaces and
representations are Mathlib's `Module.End.eigenspace` and `Representation`. Each representation is
the `Representation.subrepresentation` of `Representation.funLeft`, the translation of functions
`V → R` by the automorphism group acting on `V`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §1.6.
-/

public section

open Matrix

namespace SimpleGraph

/-- The translation representation of graph automorphisms on functions acts by composition with
the inverse automorphism. -/
private theorem funLeft_trivial_apply_eq_comp_symm {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} (φ : G ≃g G) (f : V → R) :
    (Representation.trivial R (G ≃g G) R).funLeft V φ f = f ∘ φ.symm := by
  ext x
  rw [Representation.funLeft_apply, Representation.trivial_apply, RelIso.smul_def]
  -- Inversion in the automorphism group `G ≃g G` is `RelIso.symm` by definition.
  rfl

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms transport adjacency eigenspaces, preserving the eigenvalue. -/
@[simp 1100]
theorem Iso.comp_symm_mem_adjEigenspace_iff {R : Type*} [CommRing R]
    (e : G ≃g H) (θ : R) (f : V → R) :
    f ∘ e.symm ∈ Module.End.eigenspace (H.adjMatrix R).mulVecLin θ ↔
      f ∈ Module.End.eigenspace (G.adjMatrix R).mulVecLin θ := by
  simpa only [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    Embedding.coe_toHom, RelIso.coe_toRelEmbedding] using
    (e.symm.isCovering.adjMatrix_mulVec_comp_iff (θ := θ) (u := f))

variable (G) (R : Type*) [CommRing R]

/-- The linear representation of graph automorphisms on an adjacency eigenspace.
An automorphism acts by composition with its inverse. It is the subrepresentation, on the
eigenspace, of the translation representation `Representation.funLeft` on functions `V → R`. -/
def adjEigenspaceRepresentation (θ : R) :
    Representation R (G ≃g G) (Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) :=
  ((Representation.trivial R (G ≃g G) R).funLeft V).subrepresentation _ fun φ f hf ↦ by
    rw [Submodule.mem_comap, funLeft_trivial_apply_eq_comp_symm]
    exact (φ.comp_symm_mem_adjEigenspace_iff θ f).mpr hf

/-- Evaluation of the automorphism representation on an adjacency eigenfunction. -/
@[simp]
theorem adjEigenspaceRepresentation_apply (θ : R) (φ : G ≃g G)
    (f : Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) (x : V) :
    (G.adjEigenspaceRepresentation R θ φ f : V → R) x = (f : V → R) (φ.symm x) := by
  rw [adjEigenspaceRepresentation, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply, funLeft_trivial_apply_eq_comp_symm, Function.comp_apply]

end SimpleGraph
