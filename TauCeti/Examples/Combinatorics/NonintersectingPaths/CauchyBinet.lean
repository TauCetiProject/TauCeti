/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Data.Set.PowersetCard

/-!
# The Cauchy–Binet formula from the Lindström–Gessel–Viennot lemma

For `x y : Fin p → ι → R`, the *Cauchy–Binet network* `Vertex ι p` has `p` sources, one middle
vertex for each `k : ι` and `p` sinks. There is exactly one arrow from each source `i` to each
middle vertex `k`, of weight `x i k`, exactly one arrow from each middle vertex `k` to each sink
`j`, of weight `y j k`, and no other arrow.

A path from the source `i` to the sink `j` is determined by the middle vertex it passes through,
so the path matrix is `X * Yᵀ`, where `X = Matrix.of x` and `Y = Matrix.of y`
(`pathMatrix_weight`). A family of paths whose `i`-th path runs from the source `σ i` to the
sink `i` is vertex-disjoint exactly when its middle vertices are distinct, so the vertex-disjoint
families of each type are indexed by the embeddings `Fin p ↪ ι` (`disjointWeight_comp_perm`).
Grouping the embeddings by their image turns the signed sum of the Lindström–Gessel–Viennot
lemma into the sum of the products of the Plücker coordinates of `x` and `y`
(`sum_sign_smul_disjointWeight`). The lemma `TauCeti.Quiver.det_pathMatrix` therefore gives the
Cauchy–Binet formula `det (X * Yᵀ) = ∑ₛ plucker x s * plucker y s`, which is
`TauCeti.det_mul_transpose_eq_sum_plucker_mul`; the example at the end of the file derives it
this way.

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, chapter *Lattice paths and determinants*,
  where the Cauchy–Binet formula is derived from the lemma on this network.
-/

public section

open _root_.Quiver TauCeti.Quiver Equiv Set.powersetCard

namespace TauCeti.Examples.NonintersectingPaths.CauchyBinet

variable {ι : Type*} {p : ℕ}

/-- The vertices of the Cauchy–Binet network: `p` sources, one middle vertex for each `k : ι`, and
`p` sinks. -/
inductive Vertex (ι : Type*) (p : ℕ) where
  /-- The source with index `i`. -/
  | source (i : Fin p)
  /-- The middle vertex with index `k`. -/
  | middle (k : ι)
  /-- The sink with index `j`. -/
  | sink (j : Fin p)

/-- The Cauchy–Binet network has one arrow from each source to each middle vertex, one arrow from
each middle vertex to each sink, and no other arrow. -/
instance : _root_.Quiver (Vertex ι p) where
  Hom u v := match u, v with
    | .source _, .middle _ => PUnit.{1}
    | .middle _, .sink _ => PUnit.{1}
    | _, _ => PEmpty.{1}

namespace Vertex

/-- The arrow from the source `i` to the middle vertex `k`. -/
def inArrow (i : Fin p) (k : ι) : (source i : Vertex ι p) ⟶ middle k := PUnit.unit

/-- The arrow from the middle vertex `k` to the sink `j`. -/
def outArrow (k : ι) (j : Fin p) : (middle k : Vertex ι p) ⟶ sink j := PUnit.unit

/-- The path from the source `i` to the sink `j` through the middle vertex `k`. -/
def via (i : Fin p) (k : ι) (j : Fin p) : Path (source i : Vertex ι p) (sink j) :=
  (inArrow i k).toPath.cons (outArrow k j)

/-- The path `via i k j` visits the source `i`, the middle vertex `k` and the sink `j`. -/
theorem vertices_via (i : Fin p) (k : ι) (j : Fin p) :
    (via i k j).vertices = [source i, middle k, sink j] := by
  simp [via, Path.vertices_cons, Path.vertices_toPath]

/-- Paths from the source `i` to the sink `j` through different middle vertices differ. -/
theorem via_injective (i j : Fin p) : Function.Injective fun k : ι ↦ via i k j := by
  intro k k' h
  have h' := congrArg Path.vertices h
  simp only [vertices_via, List.cons.injEq, middle.injEq, and_true, true_and] at h'
  exact h'

/-- Every path from the source `i` to the sink `j` passes through a middle vertex. -/
theorem exists_eq_via {i j : Fin p} (q : Path (source i : Vertex ι p) (sink j)) :
    ∃ k, q = via i k j := by
  -- The last arrow of `q` must leave a middle vertex `k`, and the arrow before it must leave a
  -- source; no arrow enters a source, so that source is the start of `q`.
  cases q with
  | @cons v _ q e =>
    cases v with
    | source => exact PEmpty.elim e
    | sink => exact PEmpty.elim e
    | middle k =>
      cases q with
      | @cons u _ q e' =>
        cases u with
        | middle => exact PEmpty.elim e'
        | sink => exact PEmpty.elim e'
        | source i' =>
          cases q with
          | nil => exact ⟨k, rfl⟩
          | @cons t _ q e'' => cases t <;> exact PEmpty.elim e''

/-- The paths from the source `i` to the sink `j` correspond to the middle vertices. -/
noncomputable def pathEquiv (i j : Fin p) : ι ≃ Path (source i : Vertex ι p) (sink j) :=
  Equiv.ofBijective (fun k ↦ via i k j)
    ⟨via_injective i j, fun q ↦ (exists_eq_via q).imp fun _ h ↦ h.symm⟩

/-- The path attached to the middle vertex `k` is `via i k j`. -/
@[simp]
theorem pathEquiv_apply (i j : Fin p) (k : ι) : pathEquiv i j k = via i k j :=
  (rfl)

/-- With finitely many middle vertices there are finitely many paths from a source to a sink. -/
instance [Finite ι] (i j : Fin p) : Finite (Path (source i : Vertex ι p) (sink j)) :=
  Finite.of_equiv ι (pathEquiv i j)

end Vertex

open Vertex

section Weight

variable {R : Type*}

/-- The arrow weights of the Cauchy–Binet network: `x i k` on the arrow from the source `i` to the
middle vertex `k`, and `y j k` on the arrow from `k` to the sink `j`. -/
def weight [Zero R] (x y : Fin p → ι → R) {u v : Vertex ι p} (_ : u ⟶ v) : R :=
  match u, v with
    | .source i, .middle k => x i k
    | .middle k, .sink j => y j k
    | _, _ => 0

/-- The arrow from the source `i` to the middle vertex `k` has weight `x i k`. -/
@[simp]
theorem weight_inArrow [Zero R] (x y : Fin p → ι → R) (i : Fin p) (k : ι) :
    weight x y (inArrow i k) = x i k :=
  (rfl)

/-- The arrow from the middle vertex `k` to the sink `j` has weight `y j k`. -/
@[simp]
theorem weight_outArrow [Zero R] (x y : Fin p → ι → R) (k : ι) (j : Fin p) :
    weight x y (outArrow k j) = y j k :=
  (rfl)

/-- The path through the middle vertex `k` has weight `x i k * y j k`. -/
@[simp]
theorem weight_via [Semiring R] (x y : Fin p → ι → R) (i : Fin p) (k : ι) (j : Fin p) :
    (via i k j).weight (weight x y) = x i k * y j k := by
  rw [via, Path.weight_cons, Path.weight_toPath, weight_inArrow, weight_outArrow]

/-- The path matrix of the Cauchy–Binet network is `X * Yᵀ`. -/
theorem pathMatrix_weight [Semiring R] [Fintype ι] (x y : Fin p → ι → R) :
    pathMatrix (weight x y) source sink = Matrix.of x * (Matrix.of y).transpose := by
  ext i j
  rw [pathMatrix_apply, ← finsum_comp_equiv (pathEquiv i j), finsum_eq_sum_of_fintype,
    Matrix.mul_apply]
  simp

/-- A family of paths through the middle vertices `m i` is vertex-disjoint exactly when `m` is
injective. -/
theorem isVertexDisjoint_via_iff (σ : Perm (Fin p)) (m : Fin p → ι) :
    IsVertexDisjoint (a := source ∘ σ) (b := sink) (fun i ↦ via (σ i) (m i) i) ↔
      Function.Injective m := by
  rw [isVertexDisjoint_iff]
  refine ⟨fun h i i' hm ↦ ?_, fun hm i i' hii' ↦ ?_⟩
  · by_contra hii'
    refine h hii' (a := middle (m i)) ?_ ?_ <;> simp [vertices_via, hm]
  · simp [vertices_via, hii'.symm, hm.ne hii'.symm]

/-- The vertex-disjoint families whose `i`-th path runs from the source `σ i` to the sink `i`
have total weight `∑ₘ ∏ᵢ x (σ i) (m i) * y i (m i)`, summed over the embeddings `m : Fin p ↪ ι`
that record their middle vertices. -/
theorem disjointWeight_comp_perm [CommSemiring R] [Fintype ι] (x y : Fin p → ι → R)
    (σ : Perm (Fin p)) :
    disjointWeight (weight x y) (source ∘ σ) sink =
      ∑ m : Fin p ↪ ι, ∏ i, x (σ i) (m i) * y i (m i) := by
  let F (m : Fin p ↪ ι) :
      {P : ∀ i, Path ((source ∘ σ) i : Vertex ι p) (sink i) // IsVertexDisjoint P} :=
    ⟨fun i ↦ via (σ i) (m i) i, (isVertexDisjoint_via_iff σ m).2 m.injective⟩
  have hF : Function.Bijective F := by
    refine ⟨fun m m' h ↦ Function.Embedding.ext fun i ↦ ?_, fun P ↦ ?_⟩
    · exact via_injective (σ i) i (congrFun (congrArg Subtype.val h) i)
    · -- Read off the middle vertex of each path of `P`.
      let m (i : Fin p) : ι := (pathEquiv (σ i) i).symm (P.val i)
      have hm (i : Fin p) : via (σ i) (m i) i = P.val i := by
        rw [← pathEquiv_apply, apply_symm_apply]
      have hmP : (fun i ↦ via (σ i) (m i) i) = P.val := funext hm
      have hinj : Function.Injective m :=
        (isVertexDisjoint_via_iff σ m).1 (hmP ▸ P.property)
      exact ⟨⟨m, hinj⟩, Subtype.ext hmP⟩
  rw [disjointWeight_def, ← finsum_eq_sum_of_fintype]
  exact (finsum_eq_of_bijective F hF fun m ↦ by simp [F]).symm

end Weight

section Plucker

variable [Fintype ι] [LinearOrder ι]

/-- Each embedding `Fin p ↪ ι` is, in exactly one way, a permutation of `Fin p` followed by the
increasing enumeration of a `p`-element subset of `ι`. -/
private theorem sum_embedding_eq_sum_sum_perm {M : Type*} [AddCommMonoid M]
    (f : (Fin p ↪ ι) → M) :
    ∑ m, f m = ∑ s : Set.powersetCard ι p, ∑ τ : Perm (Fin p),
      f (τ.toEmbedding.trans (ofFinEmbEquiv.symm s).toEmbedding) := by
  let g : (Σ _ : Set.powersetCard ι p, Perm (Fin p)) → (Fin p ↪ ι) :=
    fun x ↦ x.2.toEmbedding.trans (ofFinEmbEquiv.symm x.1).toEmbedding
  have himage (x) : ofFinEmb p ι (g x) = x.1 := by
    rw [ofFinEmb_trans_perm, ← ofFinEmbEquiv_apply, apply_symm_apply]
  have hg : Function.Bijective g := by
    refine ⟨fun x x' h ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨s, τ⟩ := x
      obtain ⟨s', τ'⟩ := x'
      obtain rfl : s = s' := (himage _).symm.trans ((congrArg _ h).trans (himage _))
      refine congrArg (Sigma.mk s) (Equiv.ext fun i ↦ ?_)
      exact (ofFinEmbEquiv.symm s).injective (DFunLike.congr_fun h i)
    · set s := ofFinEmb p ι m
      obtain ⟨τ, hτ⟩ := (ofFinEmb_eq_iff_exists_perm m (ofFinEmbEquiv.symm s).toEmbedding).1 <| by
        rw [← ofFinEmbEquiv_apply, apply_symm_apply]
      exact ⟨⟨s, τ⟩, Function.Embedding.ext fun i ↦ (congrFun hτ i).symm⟩
  exact (Fintype.sum_bijective g hg _ _ fun _ ↦ rfl).symm.trans (Fintype.sum_sigma _)

variable {R : Type*} [CommRing R]

/-- The signed sum of the Lindström–Gessel–Viennot lemma for the Cauchy–Binet network is the sum,
over the `p`-element subsets `s` of `ι`, of the products of the Plücker coordinates of `x` and `y`
at `s`. -/
theorem sum_sign_smul_disjointWeight (x y : Fin p → ι → R) :
    ∑ σ : Perm (Fin p), Perm.sign σ • disjointWeight (weight x y) (source ∘ σ) sink =
      ∑ s, plucker x s * plucker y s := by
  simp_rw [disjointWeight_comp_perm, Finset.smul_sum]
  rw [Finset.sum_comm, sum_embedding_eq_sum_sum_perm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- The sum over the types `σ` is the minor of `x` on the columns `ofFinEmbEquiv.symm s ∘ τ`.
  have hx (τ : Perm (Fin p)) :
      ∑ σ : Perm (Fin p), Perm.sign σ • ∏ i, x (σ i) (ofFinEmbEquiv.symm s (τ i)) =
        Perm.sign τ • plucker x s := by
    rw [plucker_apply, Units.smul_def, zsmul_eq_mul, ← Matrix.det_permute', Matrix.det_apply]
    simp
  -- Summing over the orders `τ` of the columns gives the minor of `y` on the columns in `s`.
  have hy : ∑ τ : Perm (Fin p), Perm.sign τ • ∏ i, y i (ofFinEmbEquiv.symm s (τ i)) =
      plucker y s := by
    rw [plucker_apply, ← Matrix.det_transpose, Matrix.det_apply]
    simp
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelEmbedding.coe_toEmbedding,
    Finset.prod_mul_distrib, ← smul_mul_assoc, ← Finset.sum_mul, hx]
  simp only [smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum, hy]

/-- The Lindström–Gessel–Viennot lemma `TauCeti.Quiver.det_pathMatrix` on the Cauchy–Binet network
is the Cauchy–Binet formula `TauCeti.det_mul_transpose_eq_sum_plucker_mul`. -/
example (x y : Fin p → ι → R) :
    (Matrix.of x * (Matrix.of y).transpose).det = ∑ s, plucker x s * plucker y s := by
  rw [← pathMatrix_weight, det_pathMatrix, sum_sign_smul_disjointWeight]

end Plucker

end TauCeti.Examples.NonintersectingPaths.CauchyBinet
