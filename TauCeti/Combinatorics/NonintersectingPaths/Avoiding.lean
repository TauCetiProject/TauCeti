/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import TauCeti.Combinatorics.Quiver.Path.Power
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Paths avoiding a finite set of vertices

Let `S` be a finite set of vertices of a quiver and let `s` and `t` be two further vertices. Take
the points of `S` both as sources and as sinks, and add the source `s` and the sink `t`. If only
finitely many paths join each source to each sink, the determinant of the path matrix is the total
weight of the paths from `s` to `t` that pass through no point of `S`
(`TauCeti.Quiver.finsum_weight_avoiding_eq_det`). For unit weights it is the number of these paths
(`TauCeti.Quiver.card_path_avoiding_eq_det`).

The sources and the sinks are indexed by `Option S`, with `none` the index of `s` and of `t`. This
is a case of the Lindström–Gessel–Viennot lemma in which only the identity permutation admits
vertex-disjoint families: a path that leaves `p ∈ S` for the sink of another index meets the path
that ends at `p`. In a vertex-disjoint family of the identity type the path from `p` to `p` is
trivial for every `p ∈ S`, so the family amounts to a path from `s` to `t` that avoids `S`
(`TauCeti.Quiver.disjointWeight_eq_finsum_avoiding`).

Stanley states the count for lattice paths in a rectangle. The argument uses nothing about the
plane, and it is given here for an arbitrary quiver with arrow weights. If `s ∈ S` or `t ∈ S`, both
sides are zero.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  Example 2.7.2.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
-/

public section

namespace TauCeti.Quiver

open _root_.Quiver

variable {V R : Type*} [Quiver V] {s t : V} {S : Finset V}

/-- A family of paths from the sources `s`, `S` to the sinks `t`, `S`, whose paths from `p` to `p`
are trivial for `p ∈ S`, is vertex-disjoint exactly when its path from `s` to `t` avoids `S`. -/
private theorem isVertexDisjoint_iff_avoiding [∀ x : S, Finite (Path (x : V) x)]
    (P : ∀ i : Option S, Path (i.elim s (↑)) (i.elim t (↑))) :
    IsVertexDisjoint P ↔ ∀ z ∈ (P none).vertices, z ∉ S := by
  have hnil (x : S) : (P (some x)).vertices = [↑x] :=
    congrArg Path.vertices (Path.eq_nil_of_finite (a := (x : V)) (P (some x)))
  rw [isVertexDisjoint_iff]
  refine ⟨fun h z hz hzS ↦ ?_, fun h ↦ ?_⟩
  · exact h (Option.some_ne_none ⟨z, hzS⟩).symm hz
      ((P (some ⟨z, hzS⟩)).start_mem_vertices)
  · rintro (_ | x) (_ | y) hxy
    · exact (hxy rfl).elim
    · rw [hnil, List.disjoint_singleton]
      exact fun hy ↦ h _ hy y.property
    · rw [hnil, List.singleton_disjoint]
      exact fun hx ↦ h _ hx x.property
    · rw [hnil, hnil, List.singleton_disjoint, List.mem_singleton]
      exact fun hx ↦ hxy (congrArg some (Subtype.ext hx))

/-- Only the identity permutation admits vertex-disjoint families from the sources `s`, `S` to the
sinks `t`, `S`. -/
private theorem eq_one_of_isVertexDisjoint {σ : Equiv.Perm (Option S)}
    {P : ∀ i : Option S, Path ((σ i).elim s (↑)) (i.elim t (↑) : V)} (hP : IsVertexDisjoint P) :
    σ = 1 := by
  -- The path that starts at `x ∈ S` meets the path that ends at `x`, so they are the same path.
  have hfix (x : S) : σ.symm (some x) = some x := by
    by_contra hne
    have hsource : (σ (σ.symm (some x))).elim s (↑) = (x : V) := by
      rw [Equiv.apply_symm_apply, Option.elim_some]
    refine (isVertexDisjoint_iff P).1 hP hne (P (σ.symm (some x))).start_mem_vertices ?_
    rw [hsource]
    exact (P (some x)).end_mem_vertices
  have hsome (x : S) : σ (some x) = some x := by
    rw [← Equiv.eq_symm_apply, hfix]
  refine Equiv.ext fun i ↦ ?_
  rcases i with _ | x
  · rcases hσ : σ none with _ | y
    · rfl
    · exact (Option.some_ne_none y (σ.injective ((hsome y).trans hσ.symm))).elim
  · exact hsome x

/-- Suppose that there are only finitely many closed paths at each point of the finite set `S`, so
that all of them are trivial. Then the vertex-disjoint families from the sources `s`, `S` to the
sinks `t`, `S` that join `s` to `t` and each point of `S` to itself have the same total weight as
the paths from `s` to `t` through no point of `S`. -/
theorem disjointWeight_eq_finsum_avoiding [AddCommMonoid R] [CommMonoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (s t : V) (S : Finset V)
    [∀ x : S, Finite (Path (x : V) x)] :
    disjointWeight w (fun i : Option S ↦ i.elim s (↑)) (fun i ↦ i.elim t (↑)) =
      ∑ᶠ p : {p : Path s t // ∀ z ∈ p.vertices, z ∉ S}, p.val.weight w := by
  rw [disjointWeight_def]
  refine finsum_eq_of_bijective
    (fun P ↦ ⟨P.val none, (isVertexDisjoint_iff_avoiding P.val).1 P.property⟩)
    ⟨fun P Q h ↦ ?_, ?_⟩ ?_
  · refine Subtype.ext (funext fun i ↦ ?_)
    rcases i with _ | x
    · exact congrArg Subtype.val h
    · exact (Path.eq_nil_of_finite (a := (x : V)) _).trans
        (Path.eq_nil_of_finite (a := (x : V)) _).symm
  · rintro ⟨p, hp⟩
    let P : ∀ i : Option S, Path (i.elim s (↑)) (i.elim t (↑) : V)
      | none => p
      | some x => (Path.nil : Path (x : V) x)
    exact ⟨⟨P, (isVertexDisjoint_iff_avoiding P).2 hp⟩, rfl⟩
  · intro P
    have hnil (x : S) : (P.val (some x)).weight w = 1 :=
      (congrArg (fun p ↦ p.weight w) (Path.eq_nil_of_finite (a := (x : V)) (P.val (some x)))).trans
        (Path.weight_nil w _)
    simp only [Fintype.prod_option, hnil, Finset.prod_const_one, mul_one]
    -- The two sides differ only in the type of the path, `none.elim s _ = s` in its endpoints.
    rfl

section CommRing

variable [CommRing R] [DecidableEq V]

/-- **Paths avoiding a finite set.** Let `S` be a finite set of vertices, and suppose that only
finitely many paths join each of the sources `s`, `S` to each of the sinks `t`, `S`. Then the total
weight of the paths from `s` to `t` through no point of `S` is the determinant of the path matrix
with these sources and sinks. -/
theorem finsum_weight_avoiding_eq_det (w : ∀ {x y : V}, (x ⟶ y) → R) (s t : V) (S : Finset V)
    [∀ i j : Option S, Finite (Path (i.elim s (↑)) (j.elim t (↑) : V))] :
    ∑ᶠ p : {p : Path s t // ∀ z ∈ p.vertices, z ∉ S}, p.val.weight w =
      (pathMatrix w (fun i : Option S ↦ i.elim s (↑)) fun j ↦ j.elim t (↑)).det := by
  have (x : S) : Finite (Path (x : V) x) :=
    inferInstanceAs (Finite (Path ((some x).elim s (↑)) ((some x).elim t (↑) : V)))
  rw [det_pathMatrix_eq_disjointWeight _ _ _ fun σ hσ P hP ↦ hσ (eq_one_of_isVertexDisjoint hP),
    disjointWeight_eq_finsum_avoiding]

/-- **Counting paths that avoid a finite set** (Stanley). Let `S` be a finite set of vertices, and
suppose that only finitely many paths join each of the sources `s`, `S` to each of the sinks `t`,
`S`. Then the number of paths from `s` to `t` through no point of `S` is the determinant of the
matrix of the numbers of paths from these sources to these sinks. -/
theorem card_path_avoiding_eq_det (s t : V) (S : Finset V)
    [∀ i j : Option S, Finite (Path (i.elim s (↑)) (j.elim t (↑) : V))] :
    (Nat.card {p : Path s t // ∀ z ∈ p.vertices, z ∉ S} : R) =
      (Matrix.of fun i j : Option S ↦
        (Nat.card (Path (i.elim s (↑)) (j.elim t (↑) : V)) : R)).det := by
  have h := finsum_weight_avoiding_eq_det (fun _ ↦ (1 : R)) s t S
  simp only [Path.weight_const, one_pow, finsum_const, nsmul_one] at h
  rw [h]
  congr 1
  ext i j
  rw [pathMatrix_one_apply, Matrix.of_apply]

end CommRing

end TauCeti.Quiver
