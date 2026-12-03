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

/-- Characterize `IsVertexDisjoint` by pairwise disjointness of the vertex lists of `P`. -/
@[simp] theorem IsVertexDisjoint_iff {a b : ι → V} (P : ∀ i, Path (a i) (b i)) :
    IsVertexDisjoint P ↔ Pairwise (fun i j ↦ (P i).vertices.Disjoint (P j).vertices) := by
  rw [IsVertexDisjoint]

/-- With at most one index, a path family `P` is vertex-disjoint. -/
theorem IsVertexDisjoint.of_subsingleton [Subsingleton ι] {a b : ι → V}
    (P : ∀ i, Path (a i) (b i)) : IsVertexDisjoint P := by
  refine (IsVertexDisjoint_iff P).2 ?_
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- In a vertex-disjoint family, a choice of a vertex from each path is injective. -/
theorem IsVertexDisjoint.injective_of_mem_vertices {a b : ι → V} {P : ∀ i, Path (a i) (b i)}
    (h : IsVertexDisjoint P) {f : ι → V} (hf : ∀ i, f i ∈ (P i).vertices) :
    Function.Injective f := by
  intro i j heq
  by_contra hij
  exact (IsVertexDisjoint_iff P).1 h hij (hf i) (heq.symm ▸ hf j)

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

/-- With no indices, only the empty family contributes to `disjointWeight`, with weight one. -/
@[simp] theorem disjointWeight_of_isEmpty [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    [IsEmpty ι] (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) :
    disjointWeight w a b = 1 := by
  let P : ∀ i, Path (a i) (b i) := fun i ↦ isEmptyElim i
  have hP : IsVertexDisjoint P := IsVertexDisjoint.of_subsingleton P
  let P₀ : {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} := ⟨P, hP⟩
  rw [disjointWeight, finsum_eq_single _ P₀]
  · simp
  · intro Q hQ
    exact (hQ (Subsingleton.elim Q P₀)).elim

/-- A repeated source in `a` forces `disjointWeight` to vanish. -/
theorem disjointWeight_eq_zero_of_not_injective_source [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) {a : ι → V} (b : ι → V) (h : ¬Function.Injective a) :
    disjointWeight w a b = 0 := by
  have : IsEmpty {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} :=
    ⟨fun P ↦ h P.property.source_injective⟩
  exact finsum_of_isEmpty _

/-- A repeated sink in `b` forces `disjointWeight` to vanish. -/
theorem disjointWeight_eq_zero_of_not_injective_sink [AddCommMonoid R] [CommMonoid R] [Fintype ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a : ι → V) {b : ι → V} (h : ¬Function.Injective b) :
    disjointWeight w a b = 0 := by
  have : IsEmpty {P : ∀ i, Path (a i) (b i) // IsVertexDisjoint P} :=
    ⟨fun P ↦ h P.property.sink_injective⟩
  exact finsum_of_isEmpty _

end TauCeti.Quiver
