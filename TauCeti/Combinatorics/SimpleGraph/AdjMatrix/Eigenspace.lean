/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Covering
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# The automorphism action on adjacency eigenspaces

A graph isomorphism transports functions by composition with its inverse and intertwines the
adjacency operators. Consequently each adjacency eigenspace carries a linear representation of
the automorphism group, with action `φ • f = f ∘ φ.symm`. The file proves eigenspace transport and
defines the representation on each eigenspace. These actions are intended for studying graph
automorphisms when the adjacency spectrum is simple.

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
An automorphism acts by composition with its inverse. -/
def adjEigenspaceRepresentation (θ : R) :
    Representation R (G ≃g G) (Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) where
  toFun φ := (LinearMap.funLeft R R φ.symm).restrict
    (fun f hf ↦ by
      simpa only [LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk] using
        (φ.comp_symm_mem_adjEigenspace_iff θ f).mpr hf)
  map_one' := by
    ext f x
    simp [LinearMap.coe_restrict_apply, LinearMap.funLeft_apply, RelIso.one_def]
  map_mul' φ ψ := by
    ext f x
    simp only [mul_apply_eq_comp, LinearMap.restrict_apply, LinearMap.funLeft_apply,
      Subtype.coe_mk, RelIso.mul_def, RelIso.symm_trans_apply]

/-- Evaluation of the automorphism representation on an adjacency eigenfunction. -/
@[simp]
theorem adjEigenspaceRepresentation_apply (θ : R) (φ : G ≃g G)
    (f : Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) (x : V) :
    (G.adjEigenspaceRepresentation R θ φ f : V → R) x = (f : V → R) (φ.symm x) := (rfl)

end SimpleGraph
