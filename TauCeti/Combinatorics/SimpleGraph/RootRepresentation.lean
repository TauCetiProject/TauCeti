/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GramFactorization
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues

/-!
# The Euclidean representation and root representations of a graph

For a finite simple graph with real adjacency matrix `A`, every adjacency eigenvalue is at least
`-2` exactly when `A + 2I` is positive semidefinite, and exactly when `A + 2I` is the Gram matrix
of a family of vectors in `ℝ^r`, where `r` is the rank of `A + 2I`.

A *root representation* of a graph `G` in a set `Φ ⊆ ℚ^N` (`SimpleGraph.RootRepresentation`)
attaches to each vertex a vector of `Φ` so that the dot products are `2`, `1` and `0` at equal,
adjacent and distinct nonadjacent pairs: the Gram matrix of the vectors is `A + 2I`. Hence a graph
with a root representation has all its adjacency eigenvalues at least `-2`. A root representation
is injective, pulls back along graph embeddings (in particular, it restricts to induced
subgraphs), and transports along graph isomorphisms; graphs with root representations having the
same set of vectors are isomorphic.

## Main results

* `SimpleGraph.forall_neg_two_le_adjEigenvalues_iff`: all adjacency eigenvalues are at least `-2`
  iff `A + 2I` is positive semidefinite, iff `A + 2I` is the Gram matrix of vectors in
  `EuclideanSpace ℝ (Fin (rank (A + 2I)))`.
* `SimpleGraph.RootRepresentation`: root representations in a set `Φ` of rational vectors.
* `SimpleGraph.RootRepresentation.neg_two_le_adjEigenvalues`: a graph with a root representation
  has all its adjacency eigenvalues at least `-2`.
* `SimpleGraph.RootRepresentation.injective`: a root representation is injective.
* `SimpleGraph.RootRepresentation.comap`, `SimpleGraph.RootRepresentation.induce`,
  `SimpleGraph.RootRepresentation.equivOfIso`: pullback along an embedding, restriction to an
  induced subgraph, and transport along an isomorphism.
* `SimpleGraph.RootRepresentation.map`: the image of a root representation under a map preserving
  dot products.
* `SimpleGraph.RootRepresentation.isoOfRangeEq`: two root representations with the same set of
  vectors represent isomorphic graphs.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §8.2, p. 105.
* P. J. Cameron, J.-M. Goethals, J. J. Seidel and E. E. Shult, *Line graphs, root systems, and
  elliptic geometry*, J. Algebra 43 (1976), 305–327.

The definition of root representations and the proof of the eigenvalue bound are adapted from
`ASGT/LineSystemsAndSwitching/RootSystems.lean` of the project
[lean-ASGT](https://github.com/bjbraams/lean-ASGT).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The Euclidean representation -/

section Euclidean

variable [Fintype V]

/-- All adjacency eigenvalues are at least `-2` exactly when `A + 2I` is positive
semidefinite. -/
theorem forall_neg_two_le_adjEigenvalues_iff_posSemidef :
    (∀ i, -2 ≤ G.adjEigenvalues i) ↔ (G.adjMatrix ℝ + 2).PosSemidef := by
  rw [forall_le_adjEigenvalues_iff_posSemidef, neg_smul, sub_neg_eq_add, two_smul,
    ← one_add_one_eq_two]

/-- **The Euclidean representation.** All adjacency eigenvalues are at least `-2` exactly when
`A + 2I` is positive semidefinite, and exactly when `A + 2I` is the Gram matrix of a family of
vectors in `ℝ^r` for `r` the rank of `A + 2I`. -/
theorem forall_neg_two_le_adjEigenvalues_iff :
    ((∀ i, -2 ≤ adjEigenvalues G i) ↔ (G.adjMatrix ℝ + 2).PosSemidef) ∧
      ((∀ i, -2 ≤ adjEigenvalues G i) ↔
        ∃ f : V → EuclideanSpace ℝ (Fin (G.adjMatrix ℝ + 2).rank),
          ∀ x y, inner ℝ (f x) (f y) = (G.adjMatrix ℝ + 2) x y) := by
  refine ⟨G.forall_neg_two_le_adjEigenvalues_iff_posSemidef, ?_⟩
  rw [G.forall_neg_two_le_adjEigenvalues_iff_posSemidef]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h.exists_eq_conjTranspose_mul_self_of_rank_le
      (m := Fin (G.adjMatrix ℝ + 2).rank) (by simp)
    refine ⟨fun j ↦ WithLp.toLp 2 fun k ↦ B k j, fun x y ↦ ?_⟩
    have hxy := congrFun₂ hB x y
    rw [conjTranspose_mul_self_eq_gram, gram_apply] at hxy
    exact hxy.symm
  · rintro ⟨f, hf⟩
    have : G.adjMatrix ℝ + 2 = gram ℝ f := by
      ext x y
      rw [gram_apply, hf]
    exact this ▸ posSemidef_gram ℝ f

end Euclidean

/-! ### Root representations -/

/-- A **root representation** of `G` in a set `Φ` of coordinate vectors: a vertex map into `Φ`
whose dot products are the entries of `A + 2I`. -/
structure RootRepresentation {N : ℕ} (Φ : Set (Fin N → ℚ)) where
  /-- The vector attached to a vertex. -/
  toFun : V → Fin N → ℚ
  /-- Every vector lies in `Φ`. -/
  mem : ∀ x, toFun x ∈ Φ
  /-- The dot products are `2`, `1`, `0` at equal, adjacent, and distinct nonadjacent pairs. -/
  dotProduct_eq : ∀ x y, toFun x ⬝ᵥ toFun y = if x = y then 2 else if G.Adj x y then 1 else 0

namespace RootRepresentation

variable {G} {N : ℕ} {Φ : Set (Fin N → ℚ)}

instance : FunLike (G.RootRepresentation Φ) V (Fin N → ℚ) where
  coe := toFun
  coe_injective r s h := by
    cases r
    cases s
    congr

/-- The structure field `toFun` is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (r : G.RootRepresentation Φ) : r.toFun = ⇑r := (rfl)

/-- Coercing a root representation constructed from explicit vectors returns those vectors. -/
@[simp]
theorem coe_mk (f : V → Fin N → ℚ) (hmem : ∀ x, f x ∈ Φ)
    (hdot : ∀ x y, f x ⬝ᵥ f y = if x = y then 2 else if G.Adj x y then 1 else 0) :
    ⇑(⟨f, hmem, hdot⟩ : G.RootRepresentation Φ) = f := (rfl)

/-- Two root representations with the same vectors are equal. -/
@[ext]
theorem ext {r s : G.RootRepresentation Φ} (h : ∀ x, r x = s x) : r = s :=
  DFunLike.ext _ _ h

/-- Every vector of a root representation lies in `Φ`. -/
theorem coe_mem (r : G.RootRepresentation Φ) (x : V) : r x ∈ Φ :=
  r.mem x

/-- The dot products of a root representation are `2`, `1`, `0` at equal, adjacent, and distinct
nonadjacent pairs. -/
theorem dotProduct_apply (r : G.RootRepresentation Φ) (x y : V) :
    r x ⬝ᵥ r y = if x = y then 2 else if G.Adj x y then 1 else 0 :=
  r.dotProduct_eq x y

/-- Every vector of a root representation has squared length `2`. -/
@[simp]
theorem dotProduct_self (r : G.RootRepresentation Φ) (x : V) : r x ⬝ᵥ r x = 2 := by
  simp [r.dotProduct_apply]

/-- The vectors of adjacent vertices have dot product `1`. -/
theorem dotProduct_of_adj (r : G.RootRepresentation Φ) {x y : V} (h : G.Adj x y) :
    r x ⬝ᵥ r y = 1 := by
  simp [r.dotProduct_apply, h.ne, h]

/-- The vectors of distinct nonadjacent vertices are orthogonal. -/
theorem dotProduct_of_ne_of_not_adj (r : G.RootRepresentation Φ) {x y : V} (hne : x ≠ y)
    (h : ¬G.Adj x y) : r x ⬝ᵥ r y = 0 := by
  simp [r.dotProduct_apply, hne, h]

/-- A root representation is injective: distinct vertices have dot product `1` or `0`, never the
squared length `2`. -/
theorem injective (r : G.RootRepresentation Φ) : Function.Injective r := by
  intro x y hxy
  by_contra hne
  have h := r.dotProduct_apply x y
  simp only [hxy, dotProduct_self, hne, ↓reduceIte] at h
  split_ifs at h <;> norm_num at h

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The pullback of a root representation along a graph embedding. -/
def comap (r : G.RootRepresentation Φ) (f : H ↪g G) : H.RootRepresentation Φ where
  toFun := r ∘ f
  mem x := r.coe_mem (f x)
  dotProduct_eq x y := by
    simp only [Function.comp_apply, r.dotProduct_apply, f.injective.eq_iff, f.map_adj_iff]

/-- The vectors of the pullback along `f` are those of the images under `f`. -/
@[simp]
theorem coe_comap (r : G.RootRepresentation Φ) (f : H ↪g G) : ⇑(r.comap f) = r ∘ f := (rfl)

/-- The restriction of a root representation to an induced subgraph. -/
abbrev induce (r : G.RootRepresentation Φ) (s : Set V) [DecidableRel (G.induce s).Adj] :
    (G.induce s).RootRepresentation Φ :=
  r.comap (Embedding.induce s)

/-- Root representations transport along graph isomorphisms. -/
def equivOfIso (e : G ≃g H) : G.RootRepresentation Φ ≃ H.RootRepresentation Φ where
  toFun r := r.comap e.symm.toEmbedding
  invFun r := r.comap e.toEmbedding
  left_inv r := by ext x : 1; simp
  right_inv r := by ext x : 1; simp

/-- Transport along an isomorphism pulls the vectors back along its inverse. -/
@[simp]
theorem equivOfIso_apply (e : G ≃g H) (r : G.RootRepresentation Φ) :
    equivOfIso e r = r.comap e.symm.toEmbedding := (rfl)

/-- Inverse transport pulls the vectors back along the original isomorphism. -/
@[simp]
theorem equivOfIso_symm_apply (e : G ≃g H) (r : H.RootRepresentation Φ) :
    (equivOfIso e).symm r = r.comap e.toEmbedding := (rfl)

/-- The vectors of a root representation have nonnegative dot products. -/
theorem dotProduct_nonneg (r : G.RootRepresentation Φ) (x y : V) : 0 ≤ r x ⬝ᵥ r y := by
  rw [r.dotProduct_apply]
  split_ifs <;> norm_num

/-- The image of a root representation in `Φ` under a map that preserves the dot products of the
vectors of `Φ` and sends `Φ` into `Ψ`: a root representation in `Ψ`. -/
def map (r : G.RootRepresentation Φ) {M : ℕ} {Ψ : Set (Fin M → ℚ)} (f : (Fin N → ℚ) → Fin M → ℚ)
    (hf : ∀ v ∈ Φ, ∀ w ∈ Φ, f v ⬝ᵥ f w = v ⬝ᵥ w) (hΨ : ∀ v ∈ Φ, f v ∈ Ψ) :
    G.RootRepresentation Ψ where
  toFun := f ∘ r
  mem x := hΨ _ (r.coe_mem x)
  dotProduct_eq x y := (hf _ (r.coe_mem x) _ (r.coe_mem y)).trans (r.dotProduct_apply x y)

/-- The vectors of the image of `r` under `f` are the images of the vectors of `r`. -/
@[simp]
theorem coe_map (r : G.RootRepresentation Φ) {M : ℕ} {Ψ : Set (Fin M → ℚ)}
    (f : (Fin N → ℚ) → Fin M → ℚ) (hf : ∀ v ∈ Φ, ∀ w ∈ Φ, f v ⬝ᵥ f w = v ⬝ᵥ w)
    (hΨ : ∀ v ∈ Φ, f v ∈ Ψ) : ⇑(r.map f hf hΨ) = f ∘ r := (rfl)

/-- If a vertex map `f` carries the vectors of a root representation `s` of `H` back to those of a
root representation `r` of `G`, then `f` preserves and reflects adjacency. -/
theorem adj_iff_of_apply_eq {Ψ : Set (Fin N → ℚ)} (r : G.RootRepresentation Φ)
    (s : H.RootRepresentation Ψ) {f : V → W} (hf : ∀ x, s (f x) = r x) {x y : V} :
    H.Adj (f x) (f y) ↔ G.Adj x y := by
  have hinj : f x = f y ↔ x = y :=
    ⟨fun h ↦ r.injective (by rw [← hf, ← hf, h]), fun h ↦ h ▸ rfl⟩
  have hdot := s.dotProduct_apply (f x) (f y)
  rw [hf, hf, r.dotProduct_apply] at hdot
  simp only [hinj] at hdot
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte] at hdot
    split_ifs at hdot <;> simp_all

private theorem apply_rangeEquiv {Ψ : Set (Fin N → ℚ)} (r : G.RootRepresentation Φ)
    (s : H.RootRepresentation Ψ) (h : Set.range r = Set.range s) (x : V) :
    s (((Equiv.ofInjective r r.injective).trans
      ((Set.equivOfEq h).trans (Equiv.ofInjective s s.injective).symm)) x) = r x := by
  simp only [Equiv.trans_apply, Equiv.apply_ofInjective_symm, Set.equivOfEq_apply,
    Equiv.ofInjective_apply]

/-- **Root representations with the same vectors.** If a root representation `r` of `G` and a
root representation `s` of `H` have the same set of vectors, then `G ≃g H`: a vertex of `G` goes
to the vertex of `H` with the same vector. -/
noncomputable def isoOfRangeEq {Ψ : Set (Fin N → ℚ)} (r : G.RootRepresentation Φ)
    (s : H.RootRepresentation Ψ) (h : Set.range r = Set.range s) : G ≃g H where
  toEquiv := (Equiv.ofInjective r r.injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective s s.injective).symm)
  map_rel_iff' := adj_iff_of_apply_eq r s (apply_rangeEquiv r s h)

/-- `isoOfRangeEq` sends a vertex of `G` to the vertex of `H` with the same vector. -/
@[simp]
theorem apply_isoOfRangeEq {Ψ : Set (Fin N → ℚ)} (r : G.RootRepresentation Φ)
    (s : H.RootRepresentation Ψ) (h : Set.range r = Set.range s) (x : V) :
    s (r.isoOfRangeEq s h x) = r x :=
  apply_rangeEquiv r s h x

/-- The inverse of `isoOfRangeEq` also preserves the represented vector. -/
@[simp]
theorem apply_isoOfRangeEq_symm {Ψ : Set (Fin N → ℚ)} (r : G.RootRepresentation Φ)
    (s : H.RootRepresentation Ψ) (h : Set.range r = Set.range s) (y : W) :
    r ((r.isoOfRangeEq s h).symm y) = s y := by
  rw [← apply_isoOfRangeEq r s h, RelIso.apply_symm_apply]

/-! ### The eigenvalue bound -/

/-- The real matrix `A + 2I` is the Gram matrix of the vectors of a root representation, viewed
in `EuclideanSpace ℝ (Fin N)`. -/
theorem adjMatrix_add_two_eq_gram (r : G.RootRepresentation Φ) :
    G.adjMatrix ℝ + 2 = gram ℝ fun x ↦ WithLp.toLp 2 fun k ↦ (r x k : ℝ) := by
  ext x y
  rw [gram_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm,
    adjMatrix_add_two_apply]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (r.dotProduct_apply x y)
  split_ifs at h ⊢ <;>
    simpa only [dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      using h.symm

/-- If `G` has a root representation, then `A + 2I` is positive semidefinite. -/
theorem posSemidef_adjMatrix_add_two (r : G.RootRepresentation Φ) :
    (G.adjMatrix ℝ + 2).PosSemidef :=
  r.adjMatrix_add_two_eq_gram ▸ posSemidef_gram ℝ _

/-- **A root representation forces all adjacency eigenvalues to be at least `-2`.** -/
theorem neg_two_le_adjEigenvalues [Fintype V] (r : G.RootRepresentation Φ)
    (i : Fin (Fintype.card V)) :
    -2 ≤ G.adjEigenvalues i :=
  G.forall_neg_two_le_adjEigenvalues_iff_posSemidef.mpr r.posSemidef_adjMatrix_add_two i

end RootRepresentation

end SimpleGraph
