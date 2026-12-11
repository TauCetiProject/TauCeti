/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Iso
public import Mathlib.Data.Set.Card

import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# Degrees of vertices of Serre graphs

The degree of a vertex of a Serre graph is the number of darts issuing from it, as an extended
natural number, so that vertices of infinite degree are allowed. A loop at a vertex contributes
both of its darts and so counts twice, and parallel edges count separately: the rose with petals
indexed by `α` has a vertex of degree `2 * ENat.card α`, while each end of the segment has
degree one.

The degree is characterized by the number of darts issuing from the vertex: it vanishes exactly
when there is none, is one exactly when there is a unique one, and is at least two (or three)
exactly when there are two (or three) distinct ones. In a preconnected graph with at least two
vertices no vertex has degree zero (`SerreGraph.Preconnected.degree_ne_zero`). A morphism
injective on darts does not decrease degrees, and one bijective on darts and injective on vertices
preserves them, as does an isomorphism. In a restriction or a subgraph, the degree counts the
retained darts, and in the Serre graph of a simple graph it is the number of neighbours.

## References

* I. Kapovich and A. Myasnikov, *Stallings foldings and subgroups of free groups*, Section 2,
  Convention 2.2 and the remark after Definition 2.3, where the degree of a vertex counts the
  edges of the doubled graph with that origin.
-/

public section

namespace TauCeti.SerreGraph

variable (Γ : SerreGraph)

/-- The degree of a vertex: the number of darts issuing from it. A loop at the vertex contributes
both of its darts. -/
noncomputable def degree (a : Γ.V) : ℕ∞ :=
  {e | Γ.src e = a}.encard

theorem degree_def (a : Γ.V) : Γ.degree a = {e | Γ.src e = a}.encard := (rfl)

variable {Γ} {a : Γ.V}

/-- A vertex has degree zero exactly when no dart issues from it. -/
theorem degree_eq_zero_iff : Γ.degree a = 0 ↔ ∀ e, Γ.src e ≠ a := by
  simp [degree, Set.eq_empty_iff_forall_notMem]

/-- A vertex has degree one exactly when a unique dart issues from it. -/
theorem degree_eq_one_iff : Γ.degree a = 1 ↔ ∃ e, Γ.src e = a ∧ ∀ f, Γ.src f = a → f = e := by
  simp [degree, Set.encard_eq_one, Set.eq_singleton_iff_unique_mem]

/-- A vertex has degree at most one exactly when at most one dart issues from it. -/
theorem degree_le_one_iff :
    Γ.degree a ≤ 1 ↔ ∀ e f, Γ.src e = a → Γ.src f = a → e = f := by
  simp [degree, Set.encard_le_one_iff]

/-- A vertex has degree at least two exactly when two distinct darts issue from it. -/
theorem two_le_degree_iff :
    2 ≤ Γ.degree a ↔ ∃ e f, Γ.src e = a ∧ Γ.src f = a ∧ e ≠ f := by
  simp [degree, ← one_add_one_eq_two, ENat.add_one_le_iff, Set.one_lt_encard_iff]

/-- A vertex has degree at least three exactly when three distinct darts issue from it. -/
theorem three_le_degree_iff :
    3 ≤ Γ.degree a ↔ ∃ e f g, Γ.src e = a ∧ Γ.src f = a ∧ Γ.src g = a ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g := by
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Set.exists_subset_encard_eq h
    obtain ⟨e, f, g, hef, heg, hfg, rfl⟩ := Set.encard_eq_three.mp h
    exact ⟨e, f, g, ht (by simp), ht (by simp), ht (by simp), hef, heg, hfg⟩
  · rintro ⟨e, f, g, he, hf, hg, hef, heg, hfg⟩
    exact (Set.encard_eq_three.mpr ⟨e, f, g, hef, heg, hfg, rfl⟩).symm.le.trans
      (Set.encard_le_encard (by simp [Set.insert_subset_iff, he, hf, hg]))

/-- In a graph without darts every vertex has degree zero. -/
@[simp] theorem degree_of_isEmpty [IsEmpty Γ.E] (a : Γ.V) : Γ.degree a = 0 :=
  degree_eq_zero_iff.mpr fun e => isEmptyElim e

/-- **No isolated vertices.** In a preconnected graph with a vertex other than `a`, some dart issues
from `a`. -/
theorem Preconnected.degree_ne_zero (h : Γ.Preconnected) {b : Γ.V} (hb : b ≠ a) :
    Γ.degree a ≠ 0 := by
  obtain ⟨p⟩ := (preconnected_iff Γ).1 h b a
  cases p with
  | nil => exact absurd rfl hb
  | cons _ g => exact degree_eq_zero_iff.not.2 fun hg => hg (Γ.rev g.val) (by simp [g.property.2])

/-- A morphism injective on darts does not decrease degrees. -/
theorem Hom.degree_le_degree_mapV {Δ : SerreGraph} (f : Γ.Hom Δ) (hf : Function.Injective f.mapE)
    (a : Γ.V) : Γ.degree a ≤ Δ.degree (f.mapV a) :=
  Set.encard_le_encard_of_injOn (fun e (he : Γ.src e = a) => (f.map_src e).trans (by rw [he]))
    hf.injOn

/-- A morphism bijective on darts and injective on vertices preserves degrees. -/
theorem Hom.degree_mapV {Δ : SerreGraph} (f : Γ.Hom Δ) (hV : Function.Injective f.mapV)
    (hE : Function.Bijective f.mapE) (a : Γ.V) : Δ.degree (f.mapV a) = Γ.degree a := by
  have h : {e | Γ.src e = a} = f.mapE ⁻¹' {e | Δ.src e = f.mapV a} := by
    ext e
    simp [hV.eq_iff]
  rw [degree, degree, h, Set.encard_preimage_of_bijective hE]

/-- An isomorphism preserves degrees. -/
@[simp] theorem Iso.degree_equivV {Δ : SerreGraph} (φ : Γ.Iso Δ) (a : Γ.V) :
    Δ.degree (φ.equivV a) = Γ.degree a :=
  φ.toHom.degree_mapV φ.equivV.injective φ.equivE.bijective a

/-- An isomorphism preserves degrees, read through its inverse. -/
@[simp] theorem Iso.degree_equivV_symm {Δ : SerreGraph} (φ : Γ.Iso Δ) (b : Δ.V) :
    Γ.degree (φ.equivV.symm b) = Δ.degree b := by
  rw [← φ.degree_equivV, Equiv.apply_symm_apply]

/-- The degree of a vertex in the restriction to a reversal-closed set `S` of darts counts the
darts of `S` issuing from it. -/
theorem degree_restrict (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S) (a : Γ.V) :
    (Γ.restrict S hS).degree a = {e ∈ S | Γ.src e = a}.encard := by
  have h : Subtype.val '' {e | (Γ.restrict S hS).src e = a} = {e ∈ S | Γ.src e = a} := by
    ext e
    simp [and_comm]
  rw [degree_def, ← h, Subtype.val_injective.encard_image]

/-- The degree of a vertex in the subgraph on a set `A` of vertices and a reversal-closed set `D`
of darts counts the darts of `D` issuing from it. -/
theorem degree_subgraph (A : Set Γ.V) (D : Set Γ.E) (hsrc : ∀ e ∈ D, Γ.src e ∈ A)
    (hrev : ∀ e ∈ D, Γ.rev e ∈ D) {a : Γ.V} (ha : a ∈ A) :
    (Γ.subgraph A D hsrc hrev).degree ⟨a, ha⟩ = {e ∈ D | Γ.src e = a}.encard := by
  have h : Subtype.val '' {e | (Γ.subgraph A D hsrc hrev).src e = ⟨a, ha⟩} =
      {e ∈ D | Γ.src e = a} := by
    ext e
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.property, (subgraph_src_val Γ A D hsrc hrev e).symm.trans (congrArg Subtype.val he)⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨e, he⟩, Subtype.ext (subgraph_src_val Γ A D hsrc hrev ⟨e, he⟩), rfl⟩
  rw [← h, Subtype.val_injective.encard_image]
  -- The darts of the subgraph are the elements of the subtype `D`.
  exact degree_def _ _

/-- The vertex of the rose has degree twice the number of petals: each petal is a loop. -/
@[simp] theorem degree_rose (α : Type*) (a : (rose α).V) : (rose α).degree a = 2 * ENat.card α := by
  have h : {e | (rose α).src e = a} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [degree, h, Set.encard_univ]
  simp [rose, ENat.card_prod, mul_comm]

/-- Each end of the segment has degree one. -/
@[simp] theorem degree_segment (b : segment.V) : segment.degree b = 1 :=
  degree_eq_one_iff.mpr ⟨b, rfl, fun _ hf => hf⟩

end TauCeti.SerreGraph

namespace SimpleGraph

/-- The degree of a vertex in the Serre graph of a simple graph is the number of its neighbours:
the darts issuing from it are determined by their second vertex. -/
@[simp] theorem degree_toSerreGraph {V : Type*} (G : SimpleGraph V) (v : V) :
    G.toSerreGraph.degree v = (G.neighborSet v).encard :=
  -- The darts of `G.toSerreGraph` are the darts of `G`, issuing from their first vertex.
  Set.encard_congr (s := {d : G.Dart | d.fst = v}) (G.dartFstEquivNeighborSet v)

end SimpleGraph
