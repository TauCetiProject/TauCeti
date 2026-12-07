/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Covering
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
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
representations are Mathlib's `Module.End.eigenspace` and `Representation`. Each representation is
the `Representation.subrepresentation` of Mathlib's `DomMulAct` action on functions `V → R`.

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
An automorphism acts by composition with its inverse. It is the subrepresentation, on the
eigenspace, of the action of `(G ≃g G)ᵈᵐᵃ` on functions `V → R`, pulled back along inversion. -/
def adjEigenspaceRepresentation (θ : R) :
    Representation R (G ≃g G) (Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) :=
  Representation.subrepresentation
    ((Representation.ofDistribMulAction R (G ≃g G)ᵈᵐᵃ (V → R)).comp
      (MonoidHom.mk' (fun φ ↦ DomMulAct.mk φ⁻¹) fun φ ψ ↦ by
        rw [_root_.mul_inv_rev, DomMulAct.mk_mul]))
    _ fun φ f hf ↦ by
      rw [Submodule.mem_comap, MonoidHom.comp_apply, MonoidHom.mk'_apply,
        Representation.ofDistribMulAction_apply_apply]
      convert (φ.comp_symm_mem_adjEigenspace_iff θ f).mpr hf using 1
      ext x
      rw [DomMulAct.smul_apply, Equiv.symm_apply_apply, RelIso.smul_def]
      -- `φ⁻¹` is `φ.symm` by definition of the group structure on `G ≃g G`.
      rfl

/-- Evaluation of the automorphism representation on an adjacency eigenfunction. -/
@[simp]
theorem adjEigenspaceRepresentation_apply (θ : R) (φ : G ≃g G)
    (f : Module.End.eigenspace (G.adjMatrix R).mulVecLin θ) (x : V) :
    (G.adjEigenspaceRepresentation R θ φ f : V → R) x = (f : V → R) (φ.symm x) := by
  rw [adjEigenspaceRepresentation, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply, MonoidHom.comp_apply, MonoidHom.mk'_apply,
    Representation.ofDistribMulAction_apply_apply, DomMulAct.smul_apply,
    Equiv.symm_apply_apply, RelIso.smul_def]
  -- `φ⁻¹` is `φ.symm` by definition of the group structure on `G ≃g G`.
  rfl

end SimpleGraph
