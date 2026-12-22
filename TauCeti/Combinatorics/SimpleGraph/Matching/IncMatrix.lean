/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.Order.Ring.Cast
import TauCeti.Combinatorics.SimpleGraph.IncMatrix

/-!
# Matchings and the incidence matrix

Let `G` be a simple graph on a finite vertex type. An edge vector `x : G.edgeSet → R` has, at a
vertex `v`, the sum `∑ e, G.incMatrix R v e * x e` of its values on the edges at `v`. The indicator
vector of a matching has sum `1` at the vertices it covers and `0` elsewhere. Conversely, an
integral nonnegative edge vector with sum at most `1` at every vertex is the indicator vector of a
matching.

## Main results

* `SimpleGraph.Subgraph.IsMatching.sum_incMatrix_mul_indicator`: the sum at a vertex `v` of the
  indicator vector of a matching `M` is `1` when `M` covers `v` and `0` otherwise.
* `SimpleGraph.exists_isMatching_eq_indicator_of_sum_incMatrix_mul_le_one`: an integral
  nonnegative edge vector with sum at most `1` at every vertex is the indicator vector of a
  matching.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The indicator vector of a matching has sum `1` at each vertex the matching covers and sum `0`
at every other vertex. -/
theorem Subgraph.IsMatching.sum_incMatrix_mul_indicator {R : Type*} [NonAssocSemiring R]
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    ∑ e : G.edgeSet, G.incMatrix R v e * {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
      M.verts.indicator 1 v := by
  classical
  have hterm (e : G.edgeSet) : G.incMatrix R v e *
      {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
        if (e : Sym2 V) ∈ M.edgeSet ∧ v ∈ (e : Sym2 V) then 1 else 0 := by
    simp [← unsignedIncMatrix_apply_eq_incMatrix, Set.indicator_apply, ← ite_and]
  simp only [hterm]
  by_cases hv : v ∈ M.verts
  · rw [indicator_of_mem hv, Pi.one_apply]
    obtain ⟨w, hvw, -⟩ := hM hv
    rw [Finset.sum_eq_single ⟨s(v, w), M.adj_sub hvw⟩]
    · simp [hvw]
    · rintro ⟨e, he⟩ - hne
      refine ite_eq_right_iff.2 fun ⟨heM, hve⟩ ↦ absurd ?_ hne
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
      obtain rfl := hM.eq_of_adj_left hvw heM
      rfl
    · simp
  · rw [indicator_of_notMem hv]
    exact Finset.sum_eq_zero fun e _ ↦
      ite_eq_right_iff.2 fun h ↦ absurd (M.mem_verts_of_mem_edge h.1 h.2) hv

section LinearOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonnegative edge vector with sum at most `1` at every vertex is at most `1` on each edge. -/
theorem le_one_of_sum_incMatrix_mul_le_one {x : G.edgeSet → R} (hx₀ : 0 ≤ x)
    (hx : ∀ v, ∑ e : G.edgeSet, G.incMatrix R v e * x e ≤ 1) (e : G.edgeSet) : x e ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  refine le_trans ?_ (hx v)
  calc x e = G.incMatrix R v e * x e := by
        rw [(incMatrix_apply_eq_one_iff G).2 ⟨e.property, hv⟩, one_mul]
    _ ≤ ∑ e : G.edgeSet, G.incMatrix R v e * x e :=
        Finset.single_le_sum (f := fun e : G.edgeSet ↦ G.incMatrix R v e * x e)
          (fun e _ ↦ mul_nonneg (G.incMatrix_apply_nonneg v e) (hx₀ e)) (Finset.mem_univ e)

/-- An integral nonnegative edge vector with sum at most `1` at every vertex is the indicator
vector of a matching. This is a converse of
`SimpleGraph.Subgraph.IsMatching.sum_incMatrix_mul_indicator`. -/
theorem exists_isMatching_eq_indicator_of_sum_incMatrix_mul_le_one {x : G.edgeSet → R}
    (hx₀ : 0 ≤ x) (hx : ∀ v, ∑ e : G.edgeSet, G.incMatrix R v e * x e ≤ 1)
    (hint : ∀ e, ∃ k : ℤ, x e = k) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      x = {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 := by
  -- every coordinate is `0` or `1`
  have h01 (e : G.edgeSet) : x e = 0 ∨ x e = 1 := by
    obtain ⟨k, hk⟩ := hint e
    have h₀ : (0 : R) ≤ x e := hx₀ e
    have h₁ := le_one_of_sum_incMatrix_mul_le_one hx₀ hx e
    rw [hk] at h₀ h₁ ⊢
    have : k = 0 ∨ k = 1 := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast h₀
      have : k ≤ 1 := by exact_mod_cast h₁
      omega
    rcases this with rfl | rfl <;> simp
  let M : G.Subgraph :=
    { verts := {v | ∃ w, ∃ h : G.Adj v w, x ⟨s(v, w), h⟩ = 1}
      Adj v w := ∃ h : G.Adj v w, x ⟨s(v, w), h⟩ = 1
      adj_sub := fun ⟨h, _⟩ ↦ h
      edge_vert := fun ⟨h, hx⟩ ↦ ⟨_, h, hx⟩
      symm := ⟨fun v w ⟨h, hx⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hx⟩⟩ }
  have hM (e : G.edgeSet) : (e : Sym2 V) ∈ M.edgeSet ↔ x e = 1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩
  refine ⟨M, ?_, funext fun e ↦ ?_⟩
  · rintro v ⟨w, hvw, hxw⟩
    refine ⟨w, ⟨hvw, hxw⟩, fun u ⟨hvu, hxu⟩ ↦ by_contra fun hne ↦ ?_⟩
    -- two distinct edges of value `1` at `v` would give sum at least `2` there
    have hne' : (⟨s(v, u), hvu⟩ : G.edgeSet) ≠ ⟨s(v, w), hvw⟩ := fun h ↦
      hne (Sym2.congr_right.1 (congrArg Subtype.val h))
    have hle := Finset.add_le_sum (f := fun e : G.edgeSet ↦ G.incMatrix R v e * x e)
      (fun e _ ↦ mul_nonneg (G.incMatrix_apply_nonneg v e) (hx₀ e)) (Finset.mem_univ ⟨s(v, u), hvu⟩)
      (Finset.mem_univ ⟨s(v, w), hvw⟩) hne'
    have hu : G.incMatrix R v s(v, u) = 1 :=
      incMatrix_of_mem_incidenceSet (G := G) ⟨hvu, Sym2.mem_mk_left _ _⟩
    have hw : G.incMatrix R v s(v, w) = 1 :=
      incMatrix_of_mem_incidenceSet (G := G) ⟨hvw, Sym2.mem_mk_left _ _⟩
    simp only [hu, hw, one_mul, hxu, hxw] at hle
    exact (lt_add_one (1 : R)).not_ge (hle.trans (hx v))
  · rcases h01 e with h | h
    · rw [h, indicator_of_notMem (by simp [hM, h])]
    · rw [h, indicator_of_mem (by simp [hM, h]), Pi.one_apply]

end LinearOrderedRing

end SimpleGraph
