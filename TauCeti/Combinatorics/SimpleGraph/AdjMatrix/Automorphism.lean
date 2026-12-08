/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Analysis.Matrix.Eigenvalues.SimpleSpectrum
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Graph automorphisms and adjacency matrices

Using Mathlib's `SimpleGraph.adjMatrix` and `Equiv.Perm.permMatrix`,
`SimpleGraph.permMatrix_mul_adjMatrix_comm_iff` characterizes automorphisms of a finite
simple graph as the vertex permutations whose matrices commute with its adjacency matrix.

An isomorphism `φ : G ≃g G'` intertwines the adjacency matrices: transporting a function `f` on
the vertices of `G` to the function `f ∘ φ⁻¹` on the vertices of `G'` commutes with multiplication
by the adjacency matrices (`SimpleGraph.Iso.adjMatrix_mulVec_comp_symm`). In particular every
automorphism maps each eigenspace of the adjacency matrix to itself
(`SimpleGraph.adjMatrix_mulVec_comp_symm`), so the automorphism group acts linearly on each
eigenspace: `SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace as a subrepresentation
of the representation of `G ≃g G` on functions on the vertices.

If every real adjacency eigenvalue is simple, the permutation matrices of the automorphisms lie in
the commutant of the adjacency matrix, which is then commutative and consists of symmetric
matrices. Hence every automorphism is an involution or the identity
(`SimpleGraph.mul_self_eq_one_of_injective_adjEigenvalues`) and any two automorphisms commute
(`SimpleGraph.commute_of_injective_adjEigenvalues`): the automorphism group is an elementary
abelian `2`-group.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993),
  Proposition 15.2 and Theorem 15.4.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.6 and
  Corollary 1.6.1.
-/

public section

namespace SimpleGraph

/-- Over a nontrivial coefficient semiring (not necessarily associative), the permutation matrix of
`σ` commutes with the adjacency matrix of `G` exactly when `σ` preserves adjacency.
See Biggs, *Algebraic Graph Theory*, Proposition 15.2, and Brouwer–Haemers,
*Spectra of Graphs*, §1.6. -/
theorem permMatrix_mul_adjMatrix_comm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [NonAssocSemiring R] [Nontrivial R]
    (σ : Equiv.Perm V) :
    σ.permMatrix R * G.adjMatrix R = G.adjMatrix R * σ.permMatrix R ↔
      ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  constructor
  · intro h x y
    have hxy : G.adjMatrix R (σ x) (σ y) = G.adjMatrix R x y := by
      simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using
        congrArg (fun M : Matrix V V R => M x (σ y)) h
    have hOne : (G.adjMatrix R (σ x) (σ y) = 1) = (G.adjMatrix R x y = 1) :=
      congrArg (fun a : R => a = 1) hxy
    simpa only [adjMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, eq_iff_iff]
      using hOne
  · intro h
    ext x y
    have hxy : G.Adj (σ x) y ↔ G.Adj x (σ.symm y) := by
      simpa only [Equiv.apply_symm_apply] using h x (σ.symm y)
    simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, hxy]

/-- The permutation matrix of an automorphism of `G` commutes with the adjacency matrix of `G`,
over any (not necessarily associative) semiring. -/
theorem Iso.commute_adjMatrix_permMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R] (φ : G ≃g G) :
    Commute (G.adjMatrix R) (Equiv.Perm.permMatrix R φ.toEquiv) := by
  rw [commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  have hxy : G.Adj (φ x) y ↔ G.Adj x (φ.symm y) := by
    simpa only [φ.apply_symm_apply] using φ.map_adj_iff (v := x) (w := φ.symm y)
  simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, RelIso.coe_fn_toEquiv]
  exact if_congr hxy.symm rfl rfl

open Matrix

section Eigenspace

variable {V W R : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- A graph isomorphism `φ : G ≃g G'` intertwines the adjacency matrices: multiplying the
transported function `f ∘ φ⁻¹` by the adjacency matrix of `G'` transports the product of `f` with
the adjacency matrix of `G`. -/
theorem Iso.adjMatrix_mulVec_comp_symm [NonAssocSemiring R] (φ : G ≃g G') (f : V → R) :
    G'.adjMatrix R *ᵥ (f ∘ φ.symm) = (G.adjMatrix R *ᵥ f) ∘ φ.symm := by
  have h : G'.adjMatrix R = (G.adjMatrix R).submatrix φ.symm φ.symm :=
    (φ.symm.toEmbedding.submatrix_adjMatrix R).symm
  rw [h, ← RelIso.coe_fn_toEquiv φ.symm, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id]

variable (G)

/-- An automorphism maps each eigenspace of the adjacency matrix to itself: if `f` is an
eigenvector for `θ`, then so is `f ∘ φ⁻¹`. -/
theorem adjMatrix_mulVec_comp_symm [NonAssocSemiring R] (φ : G ≃g G) {θ : R} {f : V → R}
    (hf : G.adjMatrix R *ᵥ f = θ • f) :
    G.adjMatrix R *ᵥ (f ∘ φ.symm) = θ • (f ∘ φ.symm) := by
  rw [φ.adjMatrix_mulVec_comp_symm, hf, Pi.smul_comp]

omit [Fintype V] [DecidableRel G.Adj] in
/-- In the representation of `G ≃g G` on functions on the vertices, the automorphism `φ` acts by
`f ↦ f ∘ φ⁻¹`. -/
private theorem funLeft_trivial_apply_eq_comp_symm [Semiring R] (φ : G ≃g G) (f : V → R) :
    (Representation.trivial R (G ≃g G) R).funLeft V φ f = f ∘ φ.symm := by
  rw [Representation.funLeft_trivial_apply]
  ext x
  rw [RelIso.smul_def, Function.comp_apply, φ.symm_apply_eq.mpr (φ.apply_inv_self x).symm]

variable (R) [CommRing R]

/-- The automorphism group of `G` acts linearly on each eigenspace of the adjacency matrix of `G`:
the eigenspace of `θ` is a subrepresentation of the representation of `G ≃g G` on functions
`f : V → R` in which `φ` acts by `f ↦ f ∘ φ⁻¹`. -/
def adjEigenspaceSubrepresentation (θ : R) :
    Subrepresentation ((Representation.trivial R (G ≃g G) R).funLeft V) where
  toSubmodule := Module.End.eigenspace (G.adjMatrix R).mulVecLin θ
  apply_mem_toSubmodule φ f hf := by
    simp only [Module.End.mem_eigenspace_iff, mulVecLin_apply,
      funLeft_trivial_apply_eq_comp_symm] at hf ⊢
    exact G.adjMatrix_mulVec_comp_symm φ hf

variable {G R}

/-- The underlying submodule of `SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace of
the adjacency matrix. -/
@[simp]
theorem adjEigenspaceSubrepresentation_toSubmodule (θ : R) :
    (G.adjEigenspaceSubrepresentation R θ).toSubmodule =
      Module.End.eigenspace (G.adjMatrix R).mulVecLin θ :=
  (rfl)

/-- A function lies in `SimpleGraph.adjEigenspaceSubrepresentation` exactly when it is an
eigenvector of the adjacency matrix for `θ`, or zero. -/
@[simp]
theorem mem_adjEigenspaceSubrepresentation {θ : R} {f : V → R} :
    f ∈ G.adjEigenspaceSubrepresentation R θ ↔ G.adjMatrix R *ᵥ f = θ • f :=
  Module.End.mem_eigenspace_iff

/-- An automorphism `φ` acts on the eigenspace by `f ↦ f ∘ φ⁻¹`. -/
@[simp]
theorem coe_adjEigenspaceSubrepresentation_toRepresentation_apply {θ : R} (φ : G ≃g G)
    (f : (G.adjEigenspaceSubrepresentation R θ).toSubmodule) :
    ((G.adjEigenspaceSubrepresentation R θ).toRepresentation φ f : V → R) = f ∘ φ.symm :=
  (Subrepresentation.toRepresentation_apply_coe.mp rfl).symm.trans
    (funLeft_trivial_apply_eq_comp_symm G φ (f : V → R))

end Eigenspace

section SimpleSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Multiplication of automorphisms is composition of the underlying permutations. -/
private theorem toEquiv_mul (φ ψ : G ≃g G) : (φ * ψ).toEquiv = φ.toEquiv * ψ.toEquiv :=
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The identity automorphism has the identity permutation as underlying permutation. -/
private theorem toEquiv_one : (1 : G ≃g G).toEquiv = 1 :=
  rfl

/-- Simplicity of the sorted adjacency eigenvalues is simplicity of the eigenvalues of the real
adjacency matrix indexed by the vertices. -/
private theorem injective_eigenvalues_of_injective_adjEigenvalues
    (h : Function.Injective G.adjEigenvalues) :
    Function.Injective (G.isHermitian_adjMatrix ℝ).eigenvalues := by
  rwa [(G.isHermitian_adjMatrix ℝ).injective_eigenvalues_iff, ← adjEigenvalues_def]

/-- **Simple spectrum.** If every adjacency eigenvalue of `G` is simple, every automorphism of `G`
is an involution or the identity. -/
theorem mul_self_eq_one_of_injective_adjEigenvalues (h : Function.Injective G.adjEigenvalues)
    (φ : G ≃g G) : φ * φ = 1 := by
  have hP := ((G.isHermitian_adjMatrix ℝ).isHermitian_of_commute_of_injective_eigenvalues
    (injective_eigenvalues_of_injective_adjEigenvalues h)
    (φ.commute_adjMatrix_permMatrix ℝ)).eq
  rw [conjTranspose_permMatrix, Equiv.Perm.permMatrix_inj] at hP
  -- `hP : φ⁻¹ = φ` as permutations, so `φ * φ = 1`.
  refine RelIso.toEquiv_injective ?_
  rw [toEquiv_mul, toEquiv_one, mul_eq_one_iff_eq_inv, hP]

/-- **Simple spectrum.** If every adjacency eigenvalue of `G` is simple, any two automorphisms of
`G` commute: with `SimpleGraph.mul_self_eq_one_of_injective_adjEigenvalues`, the automorphism group
is an elementary abelian `2`-group. -/
theorem commute_of_injective_adjEigenvalues (h : Function.Injective G.adjEigenvalues)
    (φ ψ : G ≃g G) : φ * ψ = ψ * φ := by
  have hPQ := ((G.isHermitian_adjMatrix ℝ).commute_of_injective_eigenvalues
    (injective_eigenvalues_of_injective_adjEigenvalues h) (φ.commute_adjMatrix_permMatrix ℝ)
    (ψ.commute_adjMatrix_permMatrix ℝ)).eq
  rw [← permMatrix_mul, ← permMatrix_mul, Equiv.Perm.permMatrix_inj] at hPQ
  -- `hPQ : ψ * φ = φ * ψ` as permutations.
  refine RelIso.toEquiv_injective ?_
  rw [toEquiv_mul, toEquiv_mul, hPQ]

end SimpleSpectrum

end SimpleGraph
