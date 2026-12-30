/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.Combinatorics.Quiver.Path.Power
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Why the Lindström–Gessel–Viennot lemma needs finite path sets

Take both vertices of the directed cycle `0 → 1 → 0` as both sources and sinks. The only
vertex-disjoint family consists of the two trivial paths, so the signed sum in
`TauCeti.Quiver.det_pathMatrix` is one. With unit weights every matrix entry is a sum
of infinitely many ones, which `finsum` assigns the value zero.

Even requiring every sum to have finite support fails. Give both arrows weight `t` in
`ℤ[t]/(t³)`. Only paths of length at most two contribute. Each diagonal entry is `1 + t²`
and each off-diagonal entry is `t`, so the determinant is `1 + t²`. The two families with
one trivial path and one trip around the cycle have just one family of the opposite sign
to cancel them, namely the pair of single arrows.

## References

* B. Lindström, *On the vector representations of induced matroids* (1973).
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae* (1985).
-/

namespace TauCeti.Examples.NonintersectingPaths

open _root_.Quiver TauCeti.Quiver Equiv

local instance cycle : _root_.Quiver (Fin 2) := ⟨fun i j ↦ PLift (i ≠ j)⟩

private noncomputable def edge {i j : Fin 2} (h : i ≠ j) : i ⟶ j := ⟨h⟩

private theorem ne_of_edge {i j : Fin 2} (e : i ⟶ j) : i ≠ j := PLift.down e

private theorem infinite_path (i j : Fin 2) : Infinite (Path i j) := by
  obtain ⟨k, hk⟩ := exists_ne i
  have : Infinite (Path i i) :=
    Path.infinite_of_ne_nil (Path.cons_ne_nil (edge hk.symm).toPath (edge hk))
  by_cases h : i = j
  · subst j
    assumption
  exact Infinite.of_injective _ (edge h).toPath.comp_injective_left

-- Each vertex is already the sink of its own path.
private theorem eq_nil (P : ∀ i : Fin 2, Path i i) (hP : IsVertexDisjoint P) (i : Fin 2) :
    P i = .nil := by
  cases hp : P i with
  | nil => rfl
  | @cons j _ p e =>
    have hj : j ∈ (P i).vertices := by
      rw [hp, Path.mem_vertices_cons]
      exact .inl p.end_mem_vertices
    exact ((isVertexDisjoint_iff P).mp hP (ne_of_edge e) (P j).end_mem_vertices hj).elim

private theorem isEmpty_of_ne_one {σ : Perm (Fin 2)} (hσ : σ ≠ 1) :
    IsEmpty {P : ∀ i, Path (σ i) i // IsVertexDisjoint P} := by
  refine ⟨fun P ↦ hσ (Equiv.ext fun i ↦ ?_)⟩
  by_contra h
  exact (isVertexDisjoint_iff P.val).mp P.property h (P.val (σ i)).end_mem_vertices
    (P.val i).start_mem_vertices

local instance uniqueDisjoint : Unique {P : ∀ i : Fin 2, Path i i // IsVertexDisjoint P} where
  default := ⟨fun _ ↦ .nil, by
    rw [isVertexDisjoint_iff]
    exact fun i j hij ↦ by simp [hij.symm]⟩
  uniq P := Subtype.ext (funext (eq_nil P.val P.property))

private theorem sum_sign_disjointWeight {R : Type*} [CommRing R]
    (w : ∀ {i j : Fin 2}, (i ⟶ j) → R) :
    (∑ σ : Perm (Fin 2), Perm.sign σ • disjointWeight w σ id) = 1 := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [map_one, one_smul, Perm.coe_one, disjointWeight_def, id_eq, finsum_unique]
    exact Finset.prod_eq_one fun i _ ↦ by rw [eq_nil _ (Subtype.property default), Path.weight_nil]
  · intro σ _ hσ
    have := isEmpty_of_ne_one hσ
    simp only [disjointWeight_def, id_eq, finsum_of_isEmpty, smul_zero]

/-- With unit weights the path matrix vanishes and the signed sum is one. -/
example :
    pathMatrix (fun _ ↦ (1 : ℤ)) (@id (Fin 2)) id = 0 ∧
      (∑ σ : Perm (Fin 2), Perm.sign σ • disjointWeight (fun _ ↦ (1 : ℤ)) σ id) = 1 := by
  refine ⟨Matrix.ext fun i j ↦ ?_, sum_sign_disjointWeight (fun _ ↦ (1 : ℤ))⟩
  have := infinite_path i j
  rw [pathMatrix_one_apply, id_eq, id_eq, Nat.card_eq_zero_of_infinite, Nat.cast_zero,
    Matrix.zero_apply]

-- A path between distinct vertices with at most two arrows must be the direct edge.
private theorem eq_toPath {i j : Fin 2} (h : i ≠ j) (p : Path i j) (hp : p.length ≤ 2) :
    p = (edge h).toPath := by
  cases p with
  | nil => contradiction
  | @cons k _ p e =>
    have hkj := ne_of_edge e
    have : k = i := by omega
    subst k
    cases p with
    | nil => rfl
    | cons p f =>
      simp only [Path.length_cons] at hp
      exact (ne_of_edge f (p.eq_of_length_zero (by omega)).symm).elim

variable {R : Type*}

-- Nonzero weight forces the path to have at most two arrows.
private theorem length_le_two [MonoidWithZero R] {t : R} (ht : t ^ 3 = 0)
    {i j : Fin 2} (p : Path i j)
    (hp : p.weight (fun _ ↦ t) ≠ 0) : p.length ≤ 2 := by
  rw [Path.weight_const] at hp
  exact Nat.le_of_not_gt fun h ↦ hp (pow_eq_zero_of_le h ht)

variable [Semiring R] {t : R}

private theorem diagonal (ht : t ^ 3 = 0) {i j : Fin 2} (h : i ≠ j) :
    pathMatrix (fun _ ↦ t) id id i i = 1 + t ^ 2 := by
  classical
  let q := (edge h).toPath.cons (edge h.symm)
  have hq : q ≠ .nil := Path.cons_ne_nil _ _
  rw [pathMatrix_apply, id_eq, finsum_eq_sum_of_support_subset _ (s := {q, .nil})]
  · rw [Finset.sum_pair hq, Path.weight_nil, Path.weight_const, add_comm]
    simp [q]
  intro p hp
  have hlen := length_le_two ht p hp
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  cases p with
  | nil => exact .inr rfl
  | @cons k _ p e =>
    have hki := ne_of_edge e
    have : k = j := by omega
    subst k
    rw [eq_toPath h p (by rw [Path.length_cons] at hlen; omega)]
    exact .inl rfl

private theorem off_diagonal (ht : t ^ 3 = 0) {i j : Fin 2} (h : i ≠ j) :
    pathMatrix (fun _ ↦ t) id id i j = t := by
  rw [pathMatrix_apply, id_eq, id_eq, finsum_eq_single _ (edge h).toPath, Path.weight_toPath]
  intro p hp
  by_contra hne
  exact hp (eq_toPath h p (length_le_two ht p hne))

private theorem det_pathMatrix_of_cube_eq_zero {S : Type*} [CommRing S] {t : S} (ht : t ^ 3 = 0) :
    (pathMatrix (fun _ ↦ t) (@id (Fin 2)) id).det = 1 + t ^ 2 := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.det_fin_two, diagonal ht h, diagonal ht h.symm, off_diagonal ht h,
    off_diagonal ht h.symm]
  linear_combination t * ht

open Polynomial

/-- Finite support of every entry's summands and finiteness of the disjoint families of
each type do not suffice for the Lindström–Gessel–Viennot identity. -/
public theorem exists_hasFiniteSupport_and_det_pathMatrix_ne_sum :
    let t := AdjoinRoot.root ((X : ℤ[X]) ^ 3)
    ∃ (_ : _root_.Quiver.{0} (Fin 2)),
      (∀ i j : Fin 2, Function.HasFiniteSupport fun p : Path i j ↦ p.weight (fun _ ↦ t)) ∧
      (∀ σ : Perm (Fin 2), Finite {P : ∀ i, Path (σ i) i // IsVertexDisjoint P}) ∧
      (pathMatrix (fun _ ↦ t) (@id (Fin 2)) id).det ≠
        ∑ σ : Perm (Fin 2), Perm.sign σ • disjointWeight (fun _ ↦ t) σ id := by
  intro t
  have ht : t ^ 3 = 0 := by
    dsimp only [t]
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have ht2 : t ^ 2 ≠ 0 := by
    dsimp only [t]
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 3) (monic_X_pow 2).ne_zero (by simp)
  refine ⟨cycle, ?_, ?_, ?_⟩
  · intro i j
    have (i j : Fin 2) : Finite (i ⟶ j) := by
      simp only [Quiver.Hom]
      infer_instance
    have := finite_boundedPaths 2 i j
    exact (Set.finite_range (fun p : Path.BoundedPaths i j 2 ↦ p.val)).subset
      fun p hp ↦ ⟨⟨p, length_le_two ht p hp⟩, rfl⟩
  · intro σ
    by_cases hσ : σ = 1
    · subst σ
      simp only [Perm.coe_one, id_eq]
      infer_instance
    have := isEmpty_of_ne_one hσ
    infer_instance
  · rw [det_pathMatrix_of_cube_eq_zero ht, sum_sign_disjointWeight]
    simpa using ht2

end TauCeti.Examples.NonintersectingPaths
