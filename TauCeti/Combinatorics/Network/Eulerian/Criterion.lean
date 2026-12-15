/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Basic
import TauCeti.Combinatorics.Network.Trail
import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Euler's criterion for directed multigraphs

A finite arrow family admits an Eulerian circuit exactly when its degrees balance and all
vertices of positive out-degree are joined by zigzags. Isolated vertices, loops and parallel
arrows are allowed. The vertex type must be nonempty, including for an empty arrow family.

The argument follows the maximal-trail proof of Euler's criterion in R. P. Stanley,
*Topics in Algebraic Combinatorics*, draft of 1 February 2013, Theorem 10.1, pp. 190–191.
The unused-arrow assignment measures the obstruction to a trail closing. Rotating a longest
closed trail shows that it exhausts the outgoing arrows at every visited vertex; degree balance
then exhausts the incoming arrows too, so zigzag connectivity forces it to visit every arrow.
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} {Q : V → V → Type*}
variable [Fintype V] [∀ x y, Fintype (Q x y)]

namespace ArrowWalk

/-- A trail exhausting the outgoing arrows at an endpoint with equal in-degree and out-degree
must return to its starting vertex. -/
theorem eq_endpoints_of_nodup_arrows_of_forall_out_mem
    {s t : V} (p : ArrowWalk Q s t) (hbal : inDegree Q t = outDegree Q t)
    (hp : p.arrows.Nodup) (hout : ∀ x (e : Q t x), (⟨t, x, e⟩ : Σ x y, Q x y) ∈ p.arrows) :
    s = t := by
  classical
  let f : Assignment Q ℤ := (fun _ _ _ ↦ 1) - walkAssignment p 1
  have hf : 0 ≤ f := sub_nonneg.2 fun _ _ e ↦ walkAssignment_le hp (by norm_num) e
  have hfout (x : V) (e : Q t x) : f e = 0 := by
    simp [f, walkAssignment_eq_of_mem hp (1 : ℤ) (hout x e)]
  have he := excessAt_nonneg_of_nonneg_of_forall_out_eq_zero hf hfout
  by_contra hst
  simp [f, excessAt_sub_apply, excessAt_const, hbal, excessAt_walkAssignment, Ne.symm hst] at he

/-- If the degrees balance at a vertex, a closed trail exhausting its outgoing arrows also
exhausts its incoming arrows. -/
theorem mem_arrows_of_forall_out_mem
    {s v : V} (c : ArrowWalk Q s s) (hbal : inDegree Q v = outDegree Q v)
    (hc : c.arrows.Nodup) (hout : ∀ x (e : Q v x), (⟨v, x, e⟩ : Σ x y, Q x y) ∈ c.arrows)
    {x : V} (e : Q x v) : (⟨x, v, e⟩ : Σ x y, Q x y) ∈ c.arrows := by
  classical
  let f : Assignment Q ℤ := (fun _ _ _ ↦ 1) - walkAssignment c 1
  have hf : 0 ≤ f := sub_nonneg.2 fun _ _ a ↦ walkAssignment_le hc (by norm_num) a
  have hfout (x : V) (a : Q v x) : f a = 0 := by
    simp [f, walkAssignment_eq_of_mem hc (1 : ℤ) (hout x a)]
  have hex : excessAt f v = 0 := by
    simp [f, excessAt_sub_apply, excessAt_const, hbal, excessAt_walkAssignment]
  have hsum : ∑ w, ∑ a : Q w v, f a = 0 := by
    simpa only [excessAt_def, hfout, sum_const_zero, sub_zero] using hex
  have hw (w : V) : (∑ a : Q w v, f a) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun w _ ↦ sum_nonneg fun a _ ↦ hf w v a).1 hsum w (mem_univ w)
  have he := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hf x v a).1 (hw x) e (mem_univ e)
  by_contra hnot
  simp [f, walkAssignment_eq_zero_of_notMem c (1 : ℤ) hnot] at he

/-- A longest closed trail visits the source of an arrow exactly when it visits its target,
provided the degrees balance at the target. -/
theorem mem_vertices_iff_of_hom_of_forall_length_le
    {s x y : V} (c : ArrowWalk Q s s) (hbal : inDegree Q y = outDegree Q y)
    (hc : c.arrows.Nodup)
    (hmax : ∀ {u v : V} (p : ArrowWalk Q u v), p.arrows.Nodup → p.length ≤ c.length)
    (e : Q x y) : x ∈ c.vertices ↔ y ∈ c.vertices := by
  constructor
  · intro hx
    have he := c.mem_arrows_of_mem_vertices_of_forall_length_le hc hmax hx e
    rw [vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, he, rfl⟩)
  · intro hy
    exact c.source_mem_vertices_of_mem_arrows (c.mem_arrows_of_forall_out_mem hbal hc
      (fun z a ↦ c.mem_arrows_of_mem_vertices_of_forall_length_le hc hmax hy a) e)

end ArrowWalk

/-- **Euler's criterion for directed multigraphs** (Good). A finite arrow family on a nonempty
vertex type has an Eulerian circuit exactly when its degrees balance and its vertices of
positive out-degree are joined by zigzags. -/
theorem exists_isEulerianCircuit_iff [Nonempty V] :
    (∃ (s : V) (c : ArrowWalk Q s s), c.IsEulerianCircuit) ↔
      (∀ v, inDegree Q v = outDegree Q v) ∧
      ∀ x y, 0 < outDegree Q x → 0 < outDegree Q y →
        Relation.ReflTransGen (fun u v ↦ Nonempty (Q u v) ∨ Nonempty (Q v u)) x y := by
  classical
  constructor
  · rintro ⟨s, c, hc⟩
    refine ⟨hc.inDegree_eq_outDegree, fun x y hx hy ↦ ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ h ↦ Or.inl h) _ _
      (@_root_.Quiver.reachable_iff_reflTransGen V ⟨Q⟩ x y |>.1
        (hc.nonempty_arrowWalk_of_outDegree_pos hx hy))
  · rintro ⟨hbal, hconn⟩
    obtain ⟨s, t, c, hc, hmax⟩ := ArrowWalk.exists_longest_nodup_arrows (Q := Q)
    have hst := c.eq_endpoints_of_nodup_arrows_of_forall_out_mem (hbal t) hc
      (fun _ e ↦ c.mem_arrows_of_forall_length_le hc (fun q hq ↦ hmax q hq) e)
    subst t
    refine ⟨s, c, (ArrowWalk.isEulerianCircuit_def c).2 ⟨hc, ?_⟩⟩
    by_cases hempty : c.arrows = []
    · rintro ⟨x, y, e⟩
      have hle := hmax ((ArrowWalk.nil x).cons e) (by simp)
      have hz := ArrowWalk.arrows_eq_nil_iff.1 hempty
      simp [hz] at hle
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hempty
      intro b
      have hpos (a : Σ x y, Q x y) : 0 < outDegree Q a.1 :=
        (outDegree_pos_iff Q a.1).2 ⟨a.2.1, ⟨a.2.2⟩⟩
      have hreach := hconn a.1 b.1 (hpos a) (hpos b)
      have hb : b.1 ∈ c.vertices := by
        generalize b.1 = z at hreach ⊢
        induction hreach with
        | refl => exact c.source_mem_vertices_of_mem_arrows ha
        | tail _ huv ih =>
          rcases huv with h | h
          · exact h.elim fun e ↦
              (c.mem_vertices_iff_of_hom_of_forall_length_le (hbal _) hc hmax e).1 ih
          · exact h.elim fun e ↦
              (c.mem_vertices_iff_of_hom_of_forall_length_le (hbal _) hc hmax e).2 ih
      exact c.mem_arrows_of_mem_vertices_of_forall_length_le hc hmax hb b.2.2

end TauCeti
