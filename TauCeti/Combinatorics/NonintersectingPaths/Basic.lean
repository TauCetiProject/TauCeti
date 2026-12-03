/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Weighted quiver paths and vertex-disjoint families

Using `Quiver.Path.weight` and `Quiver.Path.vertices`, we define the path matrix `pathMatrix`,
the predicate `IsVertexDisjoint`, and the total family weight `disjointWeight`. Both sums use
`finsum`: each sum is zero if infinitely many summands are nonzero.

The Lindström–Gessel–Viennot lemma relates the determinant of `pathMatrix` to a signed sum of
`disjointWeight` over endpoint permutations. See B. Lindström, *On the vector representations
of induced matroids*, Bull. London Math. Soc. 5 (1973), 85–90; and I. M. Gessel and X. Viennot,
*Binomial determinants, paths, and hook length formulae*, Adv. Math. 58 (1985), 300–321.

For a trivial path at `x`, disjointness from another path is equivalent to that path avoiding
`x` by `Quiver.Path.vertices_nil`, `List.singleton_disjoint`, and `List.disjoint_singleton`.
The family criterion `isVertexDisjoint_iff_of_vertices_eq_singleton` separates this avoidance
condition from disjointness of the remaining paths.
-/

public section

open scoped BigOperators

namespace TauCeti.Quiver

open _root_.Quiver

variable {V R ι κ : Type*} [Quiver V]

/-- Entry `(i, j)` of `pathMatrix` sums the weights of paths from `a i` to `b j`. -/
noncomputable def pathMatrix [AddCommMonoid R] [Monoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a : ι → V) (b : κ → V) : Matrix ι κ R :=
  Matrix.of fun i j ↦ ∑ᶠ p : Path (a i) (b j), p.weight w

/-- Evaluate `pathMatrix` at a source index and a sink index. -/
@[simp] theorem pathMatrix_apply [AddCommMonoid R] [Monoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a : ι → V) (b : κ → V) (i : ι) (j : κ) :
    pathMatrix w a b i j = ∑ᶠ p : Path (a i) (b j), p.weight w := by
  rw [pathMatrix, Matrix.of_apply]

/-- Equal sources in `a` give equal rows of `pathMatrix`. -/
theorem pathMatrix_row_eq_of_source_eq [AddCommMonoid R] [Monoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) {a : ι → V} (b : κ → V) {i j : ι} (h : a i = a j) :
    pathMatrix w a b i = pathMatrix w a b j := by
  funext k
  have hweight := congrArg (fun x : V ↦ ∑ᶠ p : Path x (b k), p.weight w) h
  simpa only [pathMatrix_apply] using hweight

/-- Equal sinks in `b` give equal columns of `pathMatrix`. -/
theorem pathMatrix_col_eq_of_sink_eq [AddCommMonoid R] [Monoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a : ι → V) {b : κ → V} {i j : κ} (h : b i = b j) :
    (fun k ↦ pathMatrix w a b k i) = fun k ↦ pathMatrix w a b k j := by
  funext k
  have hweight := congrArg (fun y : V ↦ ∑ᶠ p : Path (a k) y, p.weight w) h
  simpa only [pathMatrix_apply] using hweight

/-- A family `P` of paths from `a i` to `b i` is vertex-disjoint if different paths in the
family share no vertices, including their endpoints. -/
def IsVertexDisjoint {a b : ι → V} (P : ∀ i, Path (a i) (b i)) : Prop :=
  Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices

/-- Characterize `IsVertexDisjoint` by pairwise disjointness of the vertex lists of `P`.
This is not a simp lemma: keeping `IsVertexDisjoint` folded lets its family-level API match. -/
theorem isVertexDisjoint_iff {a b : ι → V} (P : ∀ i, Path (a i) (b i)) :
    IsVertexDisjoint P ↔ Pairwise (fun i j ↦ (P i).vertices.Disjoint (P j).vertices) := by
  rw [IsVertexDisjoint]

/-- If `P i` visits only its source `a i`, the family is vertex-disjoint exactly when
the other paths avoid `a i` and are vertex-disjoint among themselves. -/
theorem isVertexDisjoint_iff_of_vertices_eq_singleton {a b : ι → V}
    {P : ∀ i, Path (a i) (b i)} {i : ι} (hi : (P i).vertices = [a i]) :
    IsVertexDisjoint P ↔ (∀ j, j ≠ i → a i ∉ (P j).vertices) ∧
      IsVertexDisjoint (fun j : {j // j ≠ i} ↦ P j) := by
  rw [isVertexDisjoint_iff, isVertexDisjoint_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ List.singleton_disjoint.mp (hi ▸ h hj.symm), ?_⟩
    exact fun j k hjk ↦ h (fun heq ↦ hjk (Subtype.ext heq))
  · rintro ⟨havoid, hrest⟩ j k hjk
    by_cases hj : j = i
    · subst j
      rw [hi, List.singleton_disjoint]
      exact havoid k hjk.symm
    by_cases hk : k = i
    · subst k
      rw [hi, List.disjoint_singleton]
      exact havoid j hjk
    exact hrest (i := ⟨j, hj⟩) (j := ⟨k, hk⟩) (fun heq ↦ hjk (congrArg Subtype.val heq))

/-- With at most one index, a path family `P` is vertex-disjoint. -/
theorem IsVertexDisjoint.of_subsingleton [Subsingleton ι] {a b : ι → V}
    (P : ∀ i, Path (a i) (b i)) : IsVertexDisjoint P := by
  refine (isVertexDisjoint_iff P).2 ?_
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- In a vertex-disjoint family, a choice of a vertex from each path is injective. -/
theorem IsVertexDisjoint.injective_of_mem_vertices {a b : ι → V} {P : ∀ i, Path (a i) (b i)}
    (h : IsVertexDisjoint P) {f : ι → V} (hf : ∀ i, f i ∈ (P i).vertices) :
    Function.Injective f := by
  intro i j heq
  by_contra hij
  exact (isVertexDisjoint_iff P).1 h hij (hf i) (heq.symm ▸ hf j)

/-- In a vertex-disjoint family, the source map is injective. -/
theorem IsVertexDisjoint.source_injective {a b : ι → V} {P : ∀ i, Path (a i) (b i)}
    (h : IsVertexDisjoint P) : Function.Injective a :=
  h.injective_of_mem_vertices fun i ↦ (P i).start_mem_vertices

/-- In a vertex-disjoint family, the sink map is injective. -/
theorem IsVertexDisjoint.sink_injective {a b : ι → V} {P : ∀ i, Path (a i) (b i)}
    (h : IsVertexDisjoint P) : Function.Injective b :=
  h.injective_of_mem_vertices fun i ↦ (P i).end_mem_vertices

/-- Sum over vertex-disjoint families of paths from `a i` to `b i`, weighting each family
by the product of the weights of its paths. -/
noncomputable def disjointWeight [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) : R :=
  ∑ᶠ P : {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P}, ∏ i, (P.val i).weight w

/-- Expand `disjointWeight` as a sum of products of path weights over vertex-disjoint families. -/
theorem disjointWeight_def [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) :
    disjointWeight w a b =
      ∑ᶠ P : {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P}, ∏ i, (P.val i).weight w := by
  rw [disjointWeight]

/-- With no indices, only the empty family contributes to `disjointWeight`, with weight one. -/
@[simp] theorem disjointWeight_of_isEmpty [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    [IsEmpty ι] (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) :
    disjointWeight w a b = 1 := by
  let P : ∀ i, Path (a i) (b i) := fun i ↦ isEmptyElim i
  have hP : IsVertexDisjoint P := IsVertexDisjoint.of_subsingleton P
  let P₀ : {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} := ⟨P, hP⟩
  rw [disjointWeight_def, finsum_eq_single _ P₀]
  · simp
  · intro Q hQ
    exact (hQ (Subsingleton.elim Q P₀)).elim

/-- A repeated source in `a` forces `disjointWeight` to vanish. -/
theorem disjointWeight_eq_zero_of_not_injective_source [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) {a : ι → V} (b : ι → V) (h : ¬Function.Injective a) :
    disjointWeight w a b = 0 := by
  have : IsEmpty {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} :=
    ⟨fun P ↦ h P.property.source_injective⟩
  rw [disjointWeight_def, finsum_of_isEmpty]

/-- A repeated sink in `b` forces `disjointWeight` to vanish. -/
theorem disjointWeight_eq_zero_of_not_injective_sink [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a : ι → V) {b : ι → V} (h : ¬Function.Injective b) :
    disjointWeight w a b = 0 := by
  have : IsEmpty {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} :=
    ⟨fun P ↦ h P.property.sink_injective⟩
  rw [disjointWeight_def, finsum_of_isEmpty]

end TauCeti.Quiver
