/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.IsCone
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Cones of simplicial complexes

The cone on a simplicial complex `K` is its join with a single vertex.  Its vertex type is
`α ⊕ PUnit`: the left summand contains the original vertices and `Sum.inr PUnit.unit` is the
apex.  A face is therefore either an original face, tagged into the left summand, or an original
face together with the apex; the apex by itself is also a face.

Cones are elementary infrastructure for combinatorial piecewise-linear topology: coning a
combinatorial sphere gives a combinatorial ball, and suspensions are formed by iterated
coning/gluing.  This file supplies the combinatorial operation and its face API, building entirely
on the join construction already available in Tau Ceti.

The file also records that the construction satisfies the internal cone condition
`PreAbstractSimplicialComplex.IsCone` at its apex (`isCone_cone`), which is what
identifies the two accounts of a cone.

The construction follows Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter
2.  No result from that source is used beyond the standard definition of a cone as a join with a
point.

## Main definitions

* `PreAbstractSimplicialComplex.cone`: the cone on a pre-abstract simplicial complex.
* `AbstractSimplicialComplex.cone`: the cone on an abstract simplicial complex.

## Main results

* `cone_eq_join`: the cone is the join of its base with the full one-point complex.
* `mem_cone_iff`: a face of the cone is nonempty and has either an empty base projection or a
  face of the original complex as its base projection.
* `map_inl_mem_cone`: every original face is a face of the cone.
* `apex_mem_cone`: the apex is a face.
* `disjSum_singleton_mem_cone`: adjoining the apex to an original face gives a face.
* `cone_mono`: coning is monotone.
* `finite_faces_cone`: the cone on a finite complex is finite.
* `isCone_cone`: the cone construction is a cone with apex the adjoined vertex.
-/

public section

open Finset Function Sum

namespace PreAbstractSimplicialComplex

variable {α : Type*}

/-- The cone on a pre-abstract simplicial complex, defined as its join with the full complex on
the one-point type `PUnit`. -/
public def cone (K : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex (α ⊕ PUnit) :=
  join K ⊤

variable {K L : PreAbstractSimplicialComplex α}

/-- A finite set is a face of the cone exactly when it is nonempty and its left projection is
either empty or a face of the base complex.  There is no further condition on the right
projection because the apex type has one element.

This is a low-priority `simp` lemma: it normalizes membership of an arbitrary finite set, while
the specialized characterizations below still fire first on their own shapes. -/
@[simp low]
theorem mem_cone_iff {σ : Finset (α ⊕ PUnit)} :
    σ ∈ cone K ↔ σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) := by
  rw [cone, mem_join_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hσ, hleft⟩
    refine ⟨hσ, hleft, ?_⟩
    by_cases hright : σ.toRight = ∅
    · exact Or.inl hright
    · exact Or.inr (Finset.ne_empty_iff_nonempty.mp hright)

/-- The cone is the join of its base with the full complex on the one-point type. -/
theorem cone_eq_join (K : PreAbstractSimplicialComplex α) : cone K = join K ⊤ := by
  ext σ
  rw [mem_faces, mem_faces, mem_cone_iff, mem_join_iff]
  constructor
  · rintro ⟨hσ, hleft⟩
    refine ⟨hσ, hleft, ?_⟩
    by_cases hright : σ.toRight = ∅
    · exact Or.inl hright
    · exact Or.inr (Finset.ne_empty_iff_nonempty.mp hright)
  · exact fun h => ⟨h.1, h.2.1⟩

/-- A finite set tagged into the left summand is a face of the cone exactly when it is a face of
the base complex. -/
@[simp]
theorem map_inl_mem_cone_iff {s : Finset α} :
    s.map (Embedding.inl : α ↪ α ⊕ PUnit) ∈ cone K ↔ s ∈ K := by
  rw [← disjSum_empty, cone, disjSum_mem_join_iff]
  constructor
  · rintro ⟨_, hs | hs, _⟩
    · simp_all
    · exact hs
  · exact fun hs => ⟨Or.inl (K.isRelLowerSet_faces hs).1, Or.inr hs, Or.inl rfl⟩

/-- Every face of the base complex, tagged into the left summand, is a face of its cone. -/
theorem map_inl_mem_cone {s : Finset α} (hs : s ∈ K) :
    s.map (Embedding.inl : α ↪ α ⊕ PUnit) ∈ cone K :=
  map_inl_mem_cone_iff.mpr hs

/-- The cone apex is a face. -/
theorem apex_mem_cone : ({Sum.inr PUnit.unit} : Finset (α ⊕ PUnit)) ∈ cone K := by
  simpa [cone] using
    (map_inr_mem_join (K := K) (L := (⊤ : PreAbstractSimplicialComplex PUnit))
      (Finset.singleton_nonempty PUnit.unit))

/-- Adjoining the apex gives a face of the cone exactly when the base is empty or a face of the
base complex. -/
@[simp]
theorem disjSum_singleton_mem_cone_iff {s : Finset α} :
    s.disjSum {PUnit.unit} ∈ cone K ↔ s = ∅ ∨ s ∈ K := by
  rw [cone, disjSum_mem_join_iff]
  constructor
  · exact fun h => h.2.1
  · exact fun hs => ⟨Or.inr (Finset.singleton_nonempty PUnit.unit), hs,
      Or.inr (Finset.singleton_nonempty PUnit.unit)⟩

/-- Adjoining the apex to a face of the base produces a face of the cone. -/
theorem disjSum_singleton_mem_cone {s : Finset α} (hs : s ∈ K) :
    s.disjSum {PUnit.unit} ∈ cone K :=
  disjSum_singleton_mem_cone_iff.mpr (Or.inr hs)

/-- Coning is monotone in the base complex. -/
theorem cone_mono (h : K ≤ L) : cone K ≤ cone L :=
  join_mono h le_rfl

/-- The cone on a finite complex is finite: a face of the cone is determined by its two
projections (`Finset.sumEquiv`), the left one is empty or a face of the base, and the apex type
is finite. -/
theorem finite_faces_cone (hfin : K.faces.Finite) : (cone K).faces.Finite := by
  refine Set.Finite.of_finite_image (f := Finset.sumEquiv)
    (Set.Finite.subset ((hfin.insert ∅).prod (Set.finite_univ (α := Finset PUnit))) ?_)
    Finset.sumEquiv.injective.injOn
  rintro _ ⟨σ, hσ, rfl⟩
  exact Set.mem_prod.mpr ⟨Set.mem_insert_iff.mpr (mem_cone_iff.mp hσ).2, Set.mem_univ _⟩

/-- The cone construction produces a cone in the internal sense, with apex the adjoined
vertex.  This is what identifies the two accounts of a cone. -/
theorem isCone_cone [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    IsCone (cone K) (Sum.inr PUnit.unit) where
  apex_mem := apex_mem_cone
  insert_mem σ hσ := by
    rw [mem_cone_iff] at hσ ⊢
    exact ⟨Finset.insert_nonempty _ _, by rw [Finset.toLeft_insert_inr]; exact hσ.2⟩

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {α : Type*}

/-- The cone on an abstract simplicial complex, defined as its join with the full complex on the
one-point type `PUnit`. -/
public def cone (K : AbstractSimplicialComplex α) :
    AbstractSimplicialComplex (α ⊕ PUnit) :=
  join K ⊤

variable {K L : AbstractSimplicialComplex α}

/-- Forgetting the singleton-face witness from an abstract cone recovers the cone of the
underlying pre-abstract simplicial complex. -/
@[simp]
theorem cone_toPreAbstractSimplicialComplex : (cone K).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.cone K.toPreAbstractSimplicialComplex := by
  rw [cone, join_toPreAbstractSimplicialComplex, PreAbstractSimplicialComplex.cone]
  congr 1

/-- The abstract cone satisfies the internal cone condition at its adjoined apex. -/
theorem isCone_cone [inst : DecidableEq (α ⊕ PUnit)] (K : AbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex.IsCone (cone K).toPreAbstractSimplicialComplex
      (Sum.inr PUnit.unit) := by
  classical
  rw [cone_toPreAbstractSimplicialComplex]
  -- The pre-abstract witness uses the sum-derived equality instance; `convert` identifies
  -- it with the caller's instance by subsingleton elimination.
  convert PreAbstractSimplicialComplex.isCone_cone K.toPreAbstractSimplicialComplex using 1

/-- A finite set is a face of the cone exactly when it is nonempty and its left projection is
either empty or a face of the base complex.

This is a low-priority `simp` lemma: it normalizes membership of an arbitrary finite set, while
the specialized characterizations below still fire first on their own shapes. -/
@[simp low]
theorem mem_cone_iff {σ : Finset (α ⊕ PUnit)} :
    σ ∈ cone K ↔ σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) := by
  simp only [← mem_toPreAbstractSimplicialComplex, cone_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.mem_cone_iff

/-- A finite set tagged into the left summand is a face of the cone exactly when it is a face of
the base complex. -/
@[simp]
theorem map_inl_mem_cone_iff {s : Finset α} :
    s.map (Embedding.inl : α ↪ α ⊕ PUnit) ∈ cone K ↔ s ∈ K := by
  simp only [← mem_toPreAbstractSimplicialComplex, cone_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.map_inl_mem_cone_iff

/-- Every face of the base complex, tagged into the left summand, is a face of its cone. -/
theorem map_inl_mem_cone {s : Finset α} (hs : s ∈ K) :
    s.map (Embedding.inl : α ↪ α ⊕ PUnit) ∈ cone K :=
  map_inl_mem_cone_iff.mpr hs

/-- The cone apex is a face. -/
theorem apex_mem_cone : ({Sum.inr PUnit.unit} : Finset (α ⊕ PUnit)) ∈ cone K := by
  exact (cone K).singleton_mem (Sum.inr PUnit.unit)

/-- Adjoining the apex gives a face of the cone exactly when the base is empty or a face of the
base complex. -/
@[simp]
theorem disjSum_singleton_mem_cone_iff {s : Finset α} :
    s.disjSum {PUnit.unit} ∈ cone K ↔ s = ∅ ∨ s ∈ K := by
  simp only [← mem_toPreAbstractSimplicialComplex, cone_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.disjSum_singleton_mem_cone_iff

/-- Adjoining the apex to a face of the base produces a face of the cone. -/
theorem disjSum_singleton_mem_cone {s : Finset α} (hs : s ∈ K) :
    s.disjSum {PUnit.unit} ∈ cone K :=
  disjSum_singleton_mem_cone_iff.mpr (Or.inr hs)

/-- Coning is monotone in the base complex. -/
theorem cone_mono (h : K ≤ L) : cone K ≤ cone L :=
  join_mono h le_rfl

end AbstractSimplicialComplex
