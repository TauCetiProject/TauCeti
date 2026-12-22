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
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
import TauCeti.Algebra.Order.Group.End
import TauCeti.Analysis.Matrix.Eigenvalues.SimpleSpectrum
import TauCeti.Combinatorics.SimpleGraph.Covering
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Graph automorphisms and adjacency matrices

Using Mathlib's `SimpleGraph.adjMatrix` and `Equiv.Perm.permMatrix`,
`SimpleGraph.permMatrix_mul_adjMatrix_comm_iff` characterizes automorphisms of a finite
simple graph as the vertex permutations whose matrices commute with its adjacency matrix.

Graph isomorphisms preserve the entries of the powers of the adjacency matrix, the numbers of walks
(`SimpleGraph.Iso.adjMatrix_pow_apply`), so in an edge-transitive graph these powers are constant on
the edges (`SimpleGraph.IsEdgeTransitive.exists_adjMatrix_pow_apply_eq`).

An isomorphism is a covering (`SimpleGraph.Iso.isCovering_toHom`), so eigenvectors pull back along
it. In particular every automorphism `φ` maps each eigenspace of the adjacency matrix to itself by
`f ↦ f ∘ φ⁻¹` (`SimpleGraph.adjMatrix_mulVec_comp_symm`), so the automorphism group acts linearly
on each eigenspace: `SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace as a
subrepresentation of the representation of `G ≃g G` on functions on the vertices, built with
`Representation.genEigenspaceSubrepresentation` since the adjacency matrix commutes with that
action.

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

/-- If a vertex permutation `σ` preserves adjacency, its permutation matrix commutes with the
adjacency matrix of `G`, over any (not necessarily associative) semiring. -/
theorem commute_adjMatrix_permMatrix_of_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R]
    {σ : Equiv.Perm V} (h : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) :
    Commute (G.adjMatrix R) (σ.permMatrix R) := by
  rw [commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  have hxy : G.Adj (σ x) y ↔ G.Adj x (σ.symm y) := by
    simpa only [Equiv.apply_symm_apply] using h x (σ.symm y)
  simp only [Matrix.submatrix_apply, id_eq, adjMatrix_apply, hxy]

/-- Over a nontrivial coefficient semiring (not necessarily associative), the permutation matrix of
`σ` commutes with the adjacency matrix of `G` exactly when `σ` preserves adjacency.
See Biggs, *Algebraic Graph Theory*, Proposition 15.2, and Brouwer–Haemers,
*Spectra of Graphs*, §1.6. -/
theorem permMatrix_mul_adjMatrix_comm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [NonAssocSemiring R] [Nontrivial R]
    (σ : Equiv.Perm V) :
    σ.permMatrix R * G.adjMatrix R = G.adjMatrix R * σ.permMatrix R ↔
      ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ (commute_adjMatrix_permMatrix_of_adj_iff R h).eq.symm⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h
  have hxy : G.adjMatrix R (σ x) (σ y) = G.adjMatrix R x y := by
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using
      congrArg (fun M : Matrix V V R => M x (σ y)) h
  have hOne : (G.adjMatrix R (σ x) (σ y) = 1) = (G.adjMatrix R x y = 1) :=
    congrArg (fun a : R => a = 1) hxy
  simpa only [adjMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, eq_iff_iff]
    using hOne

/-- The permutation matrix of an automorphism of `G` commutes with the adjacency matrix of `G`,
over any (not necessarily associative) semiring. -/
theorem Iso.commute_adjMatrix_permMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R] (φ : G ≃g G) :
    Commute (G.adjMatrix R) (Equiv.Perm.permMatrix R φ.toEquiv) :=
  commute_adjMatrix_permMatrix_of_adj_iff R fun _ _ ↦ φ.map_adj_iff

/-- Graph isomorphisms preserve the entries of the powers of the adjacency matrix, that is, the
numbers of walks of each length between two vertices. -/
@[simp]
theorem Iso.adjMatrix_pow_apply {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Semiring R] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] (φ : G ≃g H) (m : ℕ) (x y : V) :
    (H.adjMatrix R ^ m) (φ x) (φ y) = (G.adjMatrix R ^ m) x y := by
  have h := map_pow (Matrix.reindexRingEquiv R (φ : V ≃ W)) (G.adjMatrix R) m
  rw [Matrix.coe_reindexRingEquiv, φ.reindex_adjMatrix R] at h
  simp [← h]

/-- In an edge-transitive graph every power of the adjacency matrix is constant on the edges: the
number of walks of length `m` from `x` to `y` is the same for all adjacent pairs `x`, `y`. -/
theorem IsEdgeTransitive.exists_adjMatrix_pow_apply_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] {G : SimpleGraph V} [DecidableRel G.Adj] (he : G.IsEdgeTransitive) (m : ℕ) :
    ∃ c : R, ∀ x y, G.Adj x y → (G.adjMatrix R ^ m) x y = c := by
  by_cases h : ∃ x y, G.Adj x y
  · obtain ⟨x, y, hxy⟩ := h
    refine ⟨(G.adjMatrix R ^ m) x y, fun i j hij ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := isEdgeTransitive_iff.1 he _ (G.mem_edgeSet.2 hxy) _ (G.mem_edgeSet.2 hij)
    rcases Sym2.eq_iff.1 (by simpa using hφ) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact φ.adjMatrix_pow_apply m x y
    · -- The entries of the power are walk counts, which are symmetric over `ℕ`.
      have hsymm := congrArg (Nat.cast : ℕ → R) (((G.isSymm_adjMatrix (α := ℕ)).pow m).apply x y)
      rw [φ.adjMatrix_pow_apply]
      simpa only [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] using hsymm
  · exact ⟨0, fun i j hij ↦ (h ⟨i, j, hij⟩).elim⟩

open Matrix

section Eigenspace

variable {V R : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G)

/-- An automorphism maps each eigenspace of the adjacency matrix to itself: if `f` is an
eigenvector for `θ`, then so is `f ∘ φ⁻¹`. -/
theorem adjMatrix_mulVec_comp_symm [NonAssocSemiring R] (φ : G ≃g G) {θ : R} {f : V → R}
    (hf : G.adjMatrix R *ᵥ f = θ • f) :
    G.adjMatrix R *ᵥ (f ∘ φ.symm) = θ • (f ∘ φ.symm) :=
  φ.symm.isCovering_toHom.adjMatrix_mulVec_comp hf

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
    Subrepresentation ((Representation.trivial R (G ≃g G) R).funLeft V) :=
  ((Representation.trivial R (G ≃g G) R).funLeft V).genEigenspaceSubrepresentation
    (S := (G.adjMatrix R).mulVecLin) (fun φ ↦ LinearMap.ext fun f ↦ by
      simp only [mul_apply_eq_comp, mulVecLin_apply, funLeft_trivial_apply_eq_comp_symm]
      exact φ.symm.isCovering_toHom.adjMatrix_mulVec_comp_eq f) θ 1

variable {G R}

/-- The underlying submodule of `SimpleGraph.adjEigenspaceSubrepresentation` is the eigenspace of
the adjacency matrix. -/
@[simp]
theorem adjEigenspaceSubrepresentation_toSubmodule (θ : R) :
    (G.adjEigenspaceSubrepresentation R θ).toSubmodule =
      Module.End.eigenspace (G.adjMatrix R).mulVecLin θ :=
  Representation.toSubmodule_genEigenspaceSubrepresentation _ _ θ 1

/-- A function lies in `SimpleGraph.adjEigenspaceSubrepresentation` exactly when it is an
eigenvector of the adjacency matrix for `θ`, or zero. -/
@[simp]
theorem mem_adjEigenspaceSubrepresentation {θ : R} {f : V → R} :
    f ∈ G.adjEigenspaceSubrepresentation R θ ↔ G.adjMatrix R *ᵥ f = θ • f :=
  Representation.mem_genEigenspaceSubrepresentation.trans Module.End.mem_eigenspace_iff

/-- An automorphism `φ` acts on the eigenspace by `f ↦ f ∘ φ⁻¹`. Not `@[simp]`:
`Subrepresentation.coe_toRepresentation_apply` already rewrites the left-hand side to the action
on all functions. -/
theorem coe_adjEigenspaceSubrepresentation_toRepresentation_apply {θ : R} (φ : G ≃g G)
    (f : (G.adjEigenspaceSubrepresentation R θ).toSubmodule) :
    ((G.adjEigenspaceSubrepresentation R θ).toRepresentation φ f : V → R) = f ∘ φ.symm :=
  (Subrepresentation.toRepresentation_apply_coe.mp rfl).symm.trans
    (funLeft_trivial_apply_eq_comp_symm G φ (f : V → R))

end Eigenspace

section SimpleSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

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
  rw [RelIso.toEquiv_mul, RelIso.toEquiv_one, mul_eq_one_iff_eq_inv.mpr hP.symm]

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
  rw [RelIso.toEquiv_mul, RelIso.toEquiv_mul, hPQ]

end SimpleSpectrum

end SimpleGraph
