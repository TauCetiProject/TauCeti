/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Automorphism

/-!
# Main eigenvalues and main angles of a graph

Let `G` be a finite simple graph on `n` vertices with real adjacency matrix `A`, and let `𝟙` be
the all-ones vector. For a real number `θ` let `P_θ` be the orthogonal projection of Euclidean
space onto the eigenspace of `A` for `θ`. The number `θ` is a *main eigenvalue* when its
eigenspace is not orthogonal to `𝟙`, that is, when `P_θ 𝟙 ≠ 0`, and the *main angle* of `θ` is
`β_θ = ‖P_θ 𝟙‖ / √n`.

The main eigenvalues and main angles determine the number `N_h = 𝟙ᵀ Aʰ 𝟙` of walks of length `h`,
since expanding `𝟙` in eigenvectors gives `N_h = n ∑_θ β_θ² θʰ`. A graph with at least one vertex
is regular exactly when it has one main eigenvalue. An automorphism of `G` commutes with every
`P_θ` and fixes `𝟙`, so the vectors `P_θ 𝟙` are constant on the orbits of the automorphism group;
as eigenvectors for distinct eigenvalues they are independent, so there are at most as many main
eigenvalues as orbits.

## Main definitions

* `SimpleGraph.adjEigenspace`: the eigenspace of the real adjacency matrix, in Euclidean space.
* `SimpleGraph.adjEigenspaceProjection`: the matrix of the orthogonal projection onto it.
* `SimpleGraph.onesVec`: the all-ones vector of Euclidean space.
* `SimpleGraph.IsMainEigenvalue`, `SimpleGraph.mainAngle`: main eigenvalues and main angles.
* `SimpleGraph.walkCount`: the number of walks of a given length.

## Main results

* `SimpleGraph.toEuclideanLin_adjEigenspaceProjection`: `adjEigenspaceProjection θ` is the matrix
  of the orthogonal projection onto the eigenspace of `θ`.
* `SimpleGraph.isMainEigenvalue_iff_mainAngle_ne_zero`: the main eigenvalues are the numbers with
  nonzero main angle.
* `SimpleGraph.walkCount_eq_sum_mainAngle`: `N_h = n ∑_θ β_θ² θʰ`.
* `SimpleGraph.starProjection_adjEigenspace_piLpCongrLeft`: the projections onto the eigenspaces
  commute with the automorphisms.
* `SimpleGraph.card_isMainEigenvalue_eq_one_iff`, `SimpleGraph.card_isMainEigenvalue_le_card_quot`,
  `SimpleGraph.card_mainEigenvalue`: a graph with a vertex is regular exactly when it has one main
  eigenvalue, and the number of main eigenvalues is at most the number of orbits.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, §1.3,
  Theorem 1.3.5, p. 15, and §3.9, Corollaries 3.9.10 and 3.9.12, pp. 86–87.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Eigenspaces and their projections -/

section Eigenspace

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The eigenspace of the real adjacency matrix of `G` for `θ`, in Euclidean space. It is `0` when
`θ` is not an eigenvalue. -/
noncomputable def adjEigenspace (θ : ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Module.End.eigenspace (toEuclideanLin (G.adjMatrix ℝ)) θ

/-- The defining formula of `SimpleGraph.adjEigenspace`. -/
theorem adjEigenspace_def (θ : ℝ) :
    G.adjEigenspace θ = Module.End.eigenspace (toEuclideanLin (G.adjMatrix ℝ)) θ :=
  (rfl)

/-- The matrix `∑ vᵢ vᵢᵀ` over the vectors `vᵢ` with eigenvalue `θ` in Mathlib's orthonormal basis
of eigenvectors of the real adjacency matrix of `G`. By
`SimpleGraph.toEuclideanLin_adjEigenspaceProjection` it is the matrix of the orthogonal projection
onto the eigenspace of `θ`, so it does not depend on the basis. -/
noncomputable def adjEigenspaceProjection (θ : ℝ) : Matrix V V ℝ :=
  .of fun x y ↦ ∑ i with (G.isHermitian_adjMatrix ℝ).eigenvalues i = θ,
    (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i x *
      (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i y

/-- The entries of `SimpleGraph.adjEigenspaceProjection`. -/
theorem adjEigenspaceProjection_apply (θ : ℝ) (x y : V) :
    G.adjEigenspaceProjection θ x y =
      ∑ i with (G.isHermitian_adjMatrix ℝ).eigenvalues i = θ,
        (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i x *
          (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i y :=
  (rfl)

variable {G} {θ : ℝ} {v : EuclideanSpace ℝ V}

/-- A vector lies in the eigenspace of `θ` exactly when `A v = θ v`. -/
theorem mem_adjEigenspace_iff :
    v ∈ G.adjEigenspace θ ↔ G.adjMatrix ℝ *ᵥ v.ofLp = θ • v.ofLp := by
  rw [adjEigenspace_def, Module.End.mem_eigenspace_iff, ← (WithLp.ofLp_injective 2).eq_iff,
    ofLp_toLpLin, WithLp.ofLp_smul]

variable (G)

/-- Mathlib's orthonormal eigenvector basis is an eigenbasis of the adjacency matrix. -/
private theorem toEuclideanLin_adjMatrix_eigenvectorBasis (i : V) :
    toEuclideanLin (G.adjMatrix ℝ) ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis i) =
      (G.isHermitian_adjMatrix ℝ).eigenvalues i •
        (G.isHermitian_adjMatrix ℝ).eigenvectorBasis i := by
  simp

/-- **The eigenspace projection.** `adjEigenspaceProjection θ` is the matrix of the orthogonal
projection onto the eigenspace of `θ`. -/
theorem toEuclideanLin_adjEigenspaceProjection (θ : ℝ) :
    toEuclideanLin (G.adjEigenspaceProjection θ) =
      ((G.adjEigenspace θ).starProjection : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) := by
  set b := (G.isHermitian_adjMatrix ℝ).eigenvectorBasis with hb
  refine LinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ← b.sum_repr ((G.adjEigenspace θ).starProjection v)]
  ext x
  simp only [adjEigenspace_def, b.repr_starProjection_eigenspace_apply_of_eigenbasis
    G.toEuclideanLin_adjMatrix_eigenvectorBasis, ite_smul, zero_smul, ← sum_filter,
    WithLp.ofLp_sum, Finset.sum_apply, toLpLin_apply, mulVec, dotProduct,
    adjEigenspaceProjection_apply, sum_mul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y _ ↦ by rw [← hb]; ring

/-- Every entry of the eigenvalue list of the adjacency matrix lies in the adjacency spectrum. -/
private theorem eigenvalues_mem_toFinset_adjSpectrum (i : V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues i ∈ G.adjSpectrum.toFinset := by
  rw [Multiset.mem_toFinset, mem_adjSpectrum_iff]
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues_mem_spectrum_real i

/-- The projections of a vector onto the eigenspaces of the adjacency matrix sum to the vector. -/
theorem sum_starProjection_adjEigenspace (v : EuclideanSpace ℝ V) :
    ∑ θ ∈ G.adjSpectrum.toFinset, (G.adjEigenspace θ).starProjection v = v := by
  simpa only [adjEigenspace_def] using
    (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.sum_starProjection_eigenspace_of_eigenbasis
      G.toEuclideanLin_adjMatrix_eigenvectorBasis G.eigenvalues_mem_toFinset_adjSpectrum v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- An automorphism `φ` acts on Euclidean space by `v ↦ v ∘ φ⁻¹`. -/
private theorem piLpCongrLeft_toEquiv_apply [Fintype V] (φ : G ≃g G) (v : EuclideanSpace ℝ V)
    (x : V) : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v x = v (φ.symm x) := by
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  -- The functions `φ.toEquiv.symm` and `φ.symm` are equal by definition.
  exact Equiv.piCongrLeft'_apply (fun _ ↦ ℝ) φ.toEquiv _ x

/-- **Automorphisms commute with the eigenspace projections.** An automorphism `φ` of `G` acts on
Euclidean space by permuting the coordinates, `v ↦ v ∘ φ⁻¹`; the orthogonal projection onto every
eigenspace of the adjacency matrix commutes with this action. -/
theorem starProjection_adjEigenspace_piLpCongrLeft (φ : G ≃g G) (θ : ℝ)
    (v : EuclideanSpace ℝ V) :
    (G.adjEigenspace θ).starProjection
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv
        ((G.adjEigenspace θ).starProjection v) := by
  -- Every automorphism maps the eigenspace into itself, and so does its inverse.
  have hmem (ψ : G ≃g G) {w : EuclideanSpace ℝ V} (hw : w ∈ G.adjEigenspace θ) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ.toEquiv w ∈ G.adjEigenspace θ :=
    mem_adjEigenspace_iff.2 (adjMatrix_mulVec_comp_symm G ψ (mem_adjEigenspace_iff.1 hw))
  have hmap : (G.adjEigenspace θ).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      φ.toEquiv).toLinearEquiv.toLinearMap = G.adjEigenspace θ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun w hw ↦ hmem φ hw) fun w hw ↦ ?_
    refine ⟨_, hmem φ.symm hw, ?_⟩
    ext x
    rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      piLpCongrLeft_toEquiv_apply, piLpCongrLeft_toEquiv_apply]
    exact congrArg w (φ.apply_symm_apply x)
  have h := Submodule.starProjection_map_apply
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv) (G.adjEigenspace θ)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ φ.toEquiv v)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  simpa only [hmap] using h

end Eigenspace

/-! ### Main eigenvalues and main angles -/

/-- The all-ones vector of Euclidean space. -/
def onesVec : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ 1

omit [Fintype V] [DecidableEq V] in
/-- The coordinate function of the all-ones vector is the constant `1`. -/
@[simp]
theorem ofLp_onesVec : (onesVec : EuclideanSpace ℝ V).ofLp = 1 := (rfl)

omit [DecidableEq V] in
/-- The squared norm of the all-ones vector is the number of coordinates. -/
theorem norm_onesVec_sq : ‖(onesVec : EuclideanSpace ℝ V)‖ ^ 2 = Fintype.card V := by
  simp [EuclideanSpace.norm_sq_eq]

variable (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}

/-- `θ` is a **main eigenvalue** of `G` when its eigenspace is not orthogonal to the all-ones
vector. -/
def IsMainEigenvalue (θ : ℝ) : Prop :=
  ∃ v ∈ G.adjEigenspace θ, inner ℝ v onesVec ≠ (0 : ℝ)

/-- The **main angle** `β_θ = ‖P_θ 𝟙‖ / √n` of `θ`, where `P_θ` is the orthogonal projection onto
the eigenspace of `θ` and `n` is the number of vertices. On the empty vertex type it is `0`. -/
noncomputable def mainAngle (θ : ℝ) : ℝ :=
  ‖(G.adjEigenspace θ).starProjection onesVec‖ / √(Fintype.card V)

/-- The defining formula of `SimpleGraph.mainAngle`. -/
theorem mainAngle_def (θ : ℝ) :
    G.mainAngle θ = ‖(G.adjEigenspace θ).starProjection onesVec‖ / √(Fintype.card V) :=
  (rfl)

/-- Main angles are nonnegative. -/
theorem mainAngle_nonneg (θ : ℝ) : 0 ≤ G.mainAngle θ := by
  rw [mainAngle_def]
  positivity

/-- `n β_θ² = ‖P_θ 𝟙‖²`. -/
theorem card_mul_mainAngle_sq (θ : ℝ) :
    Fintype.card V * G.mainAngle θ ^ 2 = ‖(G.adjEigenspace θ).starProjection onesVec‖ ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim ((G.adjEigenspace θ).starProjection onesVec) 0]
  · rw [mainAngle_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

variable {G}

/-- A main eigenvalue is a number with an eigenvector not orthogonal to the all-ones vector. -/
theorem isMainEigenvalue_iff :
    G.IsMainEigenvalue θ ↔ ∃ v ∈ G.adjEigenspace θ, inner ℝ v onesVec ≠ (0 : ℝ) := Iff.rfl

/-- `θ` is a main eigenvalue exactly when the projection of the all-ones vector onto its
eigenspace is nonzero. -/
theorem isMainEigenvalue_iff_starProjection_ne_zero :
    G.IsMainEigenvalue θ ↔ (G.adjEigenspace θ).starProjection onesVec ≠ 0 := by
  rw [ne_eq, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal,
    isMainEigenvalue_iff]
  simp only [not_forall, exists_prop, ne_eq]

/-- `θ` is a main eigenvalue exactly when its main angle is nonzero. -/
theorem isMainEigenvalue_iff_mainAngle_ne_zero : G.IsMainEigenvalue θ ↔ G.mainAngle θ ≠ 0 := by
  rw [isMainEigenvalue_iff_starProjection_ne_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [mainAngle_def, Subsingleton.elim ((G.adjEigenspace θ).starProjection onesVec) 0]
  · have hn : √(Fintype.card V : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    simp [mainAngle_def, hn]

/-- The projection of the all-ones vector onto the eigenspace of a main eigenvalue is an
eigenvector. -/
private theorem IsMainEigenvalue.hasEigenvector (h : G.IsMainEigenvalue θ) :
    Module.End.HasEigenvector (toEuclideanLin (G.adjMatrix ℝ)) θ
      ((G.adjEigenspace θ).starProjection onesVec) :=
  ⟨G.adjEigenspace_def θ ▸ Submodule.starProjection_apply_mem _ _,
    isMainEigenvalue_iff_starProjection_ne_zero.1 h⟩

/-- A main eigenvalue is an eigenvalue of the adjacency matrix. -/
theorem IsMainEigenvalue.mem_adjSpectrum (h : G.IsMainEigenvalue θ) : θ ∈ G.adjSpectrum := by
  rw [mem_adjSpectrum_iff, ← spectrum_toLpLin 2]
  exact (Module.End.hasEigenvalue_of_hasEigenvector h.hasEigenvector).mem_spectrum

/-! ### Walk counts -/

variable (G) in
/-- The number of walks of length `h` in `G`, over all pairs of end vertices. -/
def walkCount (h : ℕ) : ℕ := ∑ x, ∑ y, #(G.finsetWalkLength h x y)

variable (G) in
/-- The defining formula of `SimpleGraph.walkCount`. -/
theorem walkCount_def (h : ℕ) : G.walkCount h = ∑ x, ∑ y, #(G.finsetWalkLength h x y) := (rfl)

variable (G) in
/-- The number of walks of length `h` is `𝟙ᵀ Aʰ 𝟙`, the sum of the entries of `Aʰ`. -/
theorem natCast_walkCount_eq_dotProduct {R : Type*} [Semiring R] (h : ℕ) :
    (G.walkCount h : R) = 1 ⬝ᵥ (G.adjMatrix R ^ h *ᵥ 1) := by
  simp [walkCount_def, dotProduct, mulVec, adjMatrix_pow_apply_eq_card_walk]

variable (G) in
/-- The walks of length `0` are the vertices. -/
@[simp]
theorem walkCount_zero : G.walkCount 0 = Fintype.card V := by
  simpa using G.natCast_walkCount_eq_dotProduct (R := ℕ) 0

variable (G) in
/-- The walks of length `1` are the darts, two for every edge. -/
@[simp]
theorem walkCount_one : G.walkCount 1 = 2 * #G.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  simpa [dotProduct] using G.natCast_walkCount_eq_dotProduct (R := ℕ) 1

variable (G) in
/-- **Walk counts from main angles** (Cvetković–Rowlinson–Simić, Theorem 1.3.5). The number of
walks of length `h` is `n ∑_θ β_θ² θʰ`, the sum over the distinct eigenvalues. Only the main
eigenvalues contribute, by `SimpleGraph.isMainEigenvalue_iff_mainAngle_ne_zero`. -/
theorem walkCount_eq_sum_mainAngle (h : ℕ) :
    (G.walkCount h : ℝ) =
      Fintype.card V * ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 * θ ^ h := by
  have hinner := (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.inner_pow_apply_self_of_eigenbasis
    G.toEuclideanLin_adjMatrix_eigenvectorBasis G.eigenvalues_mem_toFinset_adjSpectrum h onesVec
  have hcount : (G.walkCount h : ℝ) =
      inner ℝ onesVec ((toEuclideanLin (G.adjMatrix ℝ) ^ h) onesVec) := by
    rw [natCast_walkCount_eq_dotProduct, ← toLpLin_pow, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toLpLin, star_trivial, dotProduct_comm, ofLp_onesVec]
  rw [hcount, hinner, mul_sum]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [← mul_assoc, card_mul_mainAngle_sq, adjEigenspace_def, mul_comm, RCLike.ofReal_real_eq_id,
    id_eq]

variable (G) in
/-- The squares of the main angles of the distinct eigenvalues of a graph with at least one vertex
sum to `1`. -/
theorem sum_mainAngle_sq [Nonempty V] :
    ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 = 1 := by
  have h := G.walkCount_eq_sum_mainAngle 0
  simpa [Fintype.card_ne_zero] using h

/-! ### Counting main eigenvalues -/

/-- The all-ones vector is an eigenvector of `G` for `θ` exactly when every degree is `θ`. -/
theorem onesVec_mem_adjEigenspace_iff :
    onesVec ∈ G.adjEigenspace θ ↔ ∀ x, (G.degree x : ℝ) = θ := by
  rw [mem_adjEigenspace_iff, funext_iff]
  simp [adjMatrix_mulVec_apply]

/-- The only main eigenvalue of a `k`-regular graph with at least one vertex is `k`. -/
theorem IsRegularOfDegree.isMainEigenvalue_iff [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) : G.IsMainEigenvalue θ ↔ θ = k := by
  have hk : (onesVec : EuclideanSpace ℝ V) ∈ G.adjEigenspace k :=
    onesVec_mem_adjEigenspace_iff.2 fun x ↦ by rw [hG x]
  constructor
  · rintro ⟨v, hv, hne⟩
    by_contra hθ
    rw [adjEigenspace_def] at hv hk
    exact hne ((isSymmetric_toEuclideanLin_iff.2
      (G.isHermitian_adjMatrix ℝ)).orthogonalFamily_eigenspaces hθ ⟨v, hv⟩ ⟨_, hk⟩)
  · rintro rfl
    refine ⟨_, hk, ?_⟩
    rw [real_inner_self_eq_norm_sq, norm_onesVec_sq]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

variable (G)

/-- **Regularity and main eigenvalues** (Cvetković–Rowlinson–Simić, Corollary 3.9.10). A graph
with at least one vertex is regular exactly when it has exactly one main eigenvalue. -/
theorem card_isMainEigenvalue_eq_one_iff [Nonempty V] [DecidablePred G.IsMainEigenvalue] :
    #{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} = 1 ↔ ∃ k, G.IsRegularOfDegree k := by
  rw [card_eq_one]
  constructor
  · rintro ⟨θ, hθ⟩
    -- All other projections of `𝟙` vanish, so `𝟙` is its projection onto the eigenspace of `θ`.
    have hone := G.sum_starProjection_adjEigenspace onesVec
    rw [← sum_filter_of_ne (p := G.IsMainEigenvalue)
      fun μ _ hμ ↦ isMainEigenvalue_iff_starProjection_ne_zero.2 hμ, hθ, sum_singleton] at hone
    have hmem := onesVec_mem_adjEigenspace_iff.1 (Submodule.starProjection_eq_self_iff.1 hone)
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨G.degree x, fun y ↦ Nat.cast_injective (R := ℝ) ((hmem y).trans (hmem x).symm)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ext fun θ ↦ ?_⟩
    rw [mem_filter, mem_singleton, Multiset.mem_toFinset, ← hk.isMainEigenvalue_iff]
    exact and_iff_right_of_imp IsMainEigenvalue.mem_adjSpectrum

/-- **Main eigenvalues and orbits** (Cvetković–Rowlinson–Simić, Corollary 3.9.12). The number of
main eigenvalues is at most the number of orbits of the automorphism group on the vertices. -/
theorem card_isMainEigenvalue_le_card_quot [DecidablePred G.IsMainEigenvalue] :
    #{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} ≤
      Nat.card (Quot fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) := by
  classical
  let r : V → V → Prop := fun x y ↦ ∃ σ : G ≃g G, σ x = y
  have : Fintype (Quot r) := Fintype.ofFinite _
  -- The projections of `𝟙` are constant on the orbits.
  have hconst (θ : ℝ) (x y : V) (hxy : r x y) : (G.adjEigenspace θ).starProjection onesVec x =
      (G.adjEigenspace θ).starProjection onesVec y := by
    obtain ⟨σ, rfl⟩ := hxy
    have h := G.starProjection_adjEigenspace_piLpCongrLeft σ θ onesVec
    have h1 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.toEquiv (onesVec : EuclideanSpace ℝ V) =
      onesVec := by ext; simp [piLpCongrLeft_toEquiv_apply]
    rw [h1] at h
    have hx := congrArg (fun w : EuclideanSpace ℝ V ↦ w (σ x)) h
    rw [piLpCongrLeft_toEquiv_apply, RelIso.symm_apply_apply] at hx
    exact hx.symm
  let S := {θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ}
  let g (θ : S) : Quot r → ℝ := Quot.lift _ (hconst θ)
  -- As functions on the orbits they are independent, as eigenvectors for distinct eigenvalues.
  have hli : LinearIndependent ℝ g := by
    let L : (Quot r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ V :=
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm ∘ₗ LinearMap.funLeft ℝ ℝ (Quot.mk r)
    refine LinearIndependent.of_comp L ?_
    exact Module.End.eigenvectors_linearIndependent' _ (fun θ : S ↦ (θ : ℝ))
      Subtype.val_injective _ fun θ ↦ (mem_filter.1 θ.property).2.hasEigenvector
  have hle := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle

/-- **Counting main eigenvalues.** A graph with at least one vertex is regular exactly when it has
exactly one main eigenvalue, and the number of main eigenvalues is at most the number of orbits of
the automorphism group. -/
theorem card_mainEigenvalue [Nonempty V] [DecidablePred G.IsMainEigenvalue] :
    (#{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} = 1 ↔ ∃ k, G.IsRegularOfDegree k) ∧
      #{θ ∈ G.adjSpectrum.toFinset | G.IsMainEigenvalue θ} ≤
        Nat.card (Quot fun x y : V ↦ ∃ σ : G ≃g G, σ x = y) :=
  ⟨G.card_isMainEigenvalue_eq_one_iff, G.card_isMainEigenvalue_le_card_quot⟩

end SimpleGraph
