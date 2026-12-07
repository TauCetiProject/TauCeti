/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Eulerian.Basic
public import TauCeti.Combinatorics.Network.OutgoingArrows
public import TauCeti.Combinatorics.Digraph.Arborescence

/-!
# Last exits of directed walks

The last exit from a vertex is the final arrow leaving that vertex along a walk.
Arrow identities are retained, including for parallel arrows. If the walk visits every
vertex other than its endpoint, its last exits from those vertices form a spanning
arborescence converging to the endpoint. In particular, the last exits of an Eulerian
circuit form an arborescence whenever every vertex has positive out-degree.

This is the forward construction in the last-exit bijection used to count Eulerian
circuits in the BEST theorem. The construction does not require that the walk traverse
arrows only once, or even that the vertex or arrow types be finite. The proof uses the
position of the last visit: read backwards, the last visit to the target of a last exit
occurs strictly before the last visit to its source.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  proof of Theorem 10.2, pp. 191–192.
-/

public section

namespace TauCeti.ArrowWalk

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t x y : V}

/-- An arrow is a last exit along a walk if it occurs in the walk and the remaining
walk never departs from its source. A final arrival at that source is allowed. -/
def IsLastExit (c : ArrowWalk Q s t) (e : Q x y) : Prop :=
  ∃ (before : ArrowWalk Q s x) (after : ArrowWalk Q y t),
    c = before.comp (((nil x).cons e).comp after) ∧ x ∉ after.vertices.dropLast

/-- The decomposition characterizing a last exit. -/
theorem isLastExit_iff (c : ArrowWalk Q s t) (e : Q x y) :
    c.IsLastExit e ↔ ∃ (before : ArrowWalk Q s x) (after : ArrowWalk Q y t),
      c = before.comp (((nil x).cons e).comp after) ∧ x ∉ after.vertices.dropLast :=
  Iff.rfl

/-- Every last exit is traversed by the walk. -/
@[simp]
theorem IsLastExit.mem_arrows {c : ArrowWalk Q s t} {e : Q x y} (h : c.IsLastExit e) :
    ⟨x, y, e⟩ ∈ c.arrows := by
  obtain ⟨before, after, rfl, _⟩ := h
  simp

/-- A visited vertex other than the endpoint has a last exit. -/
theorem exists_isLastExit (c : ArrowWalk Q s t) {x : V} (hx : x ∈ c.vertices)
    (hxt : x ≠ t) : ∃ y, ∃ e : Q x y, c.IsLastExit e := by
  let : Quiver V := ⟨Q⟩
  obtain ⟨before, rest, hc, hrest⟩ :=
    @Quiver.Path.exists_eq_comp_and_notMem_tail_of_mem_vertices V ⟨Q⟩ s t c x hx
  have hlen : rest.length ≠ 0 := fun h ↦ hxt (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ _ _ rest h)
  obtain ⟨y, e, after, hr, _⟩ :=
    (@Quiver.Path.length_ne_zero_iff_eq_comp V ⟨Q⟩ x t rest).1 hlen
  have hafter : x ∉ after.vertices := by
    simpa only [hr, Quiver.Hom.toPath, vertices_nil_cons_comp, List.tail_cons] using hrest
  exact ⟨y, e, before, after, hc.trans (congrArg (comp before) hr),
    fun h ↦ hafter (List.mem_of_mem_dropLast h)⟩

/-- An arrow is a last exit exactly when it is the last traversed arrow with its source. -/
theorem isLastExit_iff_getLast?_outgoingArrows [DecidableEq V] (c : ArrowWalk Q s t) (e : Q x y) :
    c.IsLastExit e ↔
      (c.outgoingArrows x).getLast? = some ⟨x, y, e⟩ := by
  rw [outgoingArrows_def]
  constructor
  · rintro ⟨before, after, hc, hafter⟩
    have hfilter : (after.arrows.filter fun a ↦ decide (a.1 = x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      rintro ⟨u, v, a⟩ ha
      simp only [decide_eq_true_eq]
      intro hux
      subst u
      obtain ⟨p, q, hq⟩ := exists_eq_comp_cons_comp_of_mem_arrows ha
      apply hafter
      rw [hq, dropLast_vertices_comp]
      exact List.mem_append_right _ (start_mem_dropLast_vertices (by simp))
    simp [hc, hfilter]
  · intro h
    induction c with
    | nil => simp at h
    | @cons z w p a ih =>
      -- The path recursor exposes the current arrow through its local quiver instance.
      change Q z w at a
      by_cases hzx : z = x
      · subst z
        have hae : (⟨x, w, a⟩ : Σ u v, Q u v) = ⟨x, y, e⟩ := by
          simpa using h
        have hae' := eq_of_heq (Sigma.mk.inj_iff.mp hae).2
        obtain ⟨rfl, hae'⟩ := Sigma.mk.inj_iff.mp hae'
        obtain rfl := eq_of_heq hae'
        exact ⟨p, nil _, by simp, by simp⟩
      · have hp : ((arrows p).filter fun a ↦ decide (a.1 = x)).getLast? = some ⟨x, y, e⟩ := by
          simpa [hzx] using h
        obtain ⟨before, after, hp, ha⟩ := ih hp
        refine ⟨before, after.cons a, ?_, ?_⟩
        · simp only [hp, Quiver.Path.comp_cons]
        · simpa [vertices_cons] using
            (fun hx ↦ ha (mem_dropLast_vertices_of_ne hx (Ne.symm hzx)) : x ∉ after.vertices)

/-- Two last exits from the same vertex have the same target and arrow.
No hypothesis excluding repeated arrows is needed. -/
theorem IsLastExit.eq {c : ArrowWalk Q s t} {z : V} {e : Q x y} {f : Q x z}
    (he : c.IsLastExit e) (hf : c.IsLastExit f) :
    (⟨y, e⟩ : Σ w, Q x w) = ⟨z, f⟩ := by
  classical
  have he' := (isLastExit_iff_getLast?_outgoingArrows c e).mp he
  have hf' := (isLastExit_iff_getLast?_outgoingArrows c f).mp hf
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (he'.symm.trans hf'))).2

/-- Read backwards, the last visit to the target of a last exit precedes the last
visit to its source, provided the source is not the walk's endpoint. -/
private theorem IsLastExit.idxOf_reverse_vertices_lt [DecidableEq V]
    {c : ArrowWalk Q s t} {e : Q x y} (he : c.IsLastExit e) (hxt : x ≠ t) :
    c.vertices.reverse.idxOf y < c.vertices.reverse.idxOf x := by
  obtain ⟨before, after, rfl, ha⟩ := he
  have hx : x ∉ after.vertices.reverse := by
    simpa using (fun hx ↦ ha (mem_dropLast_vertices_of_ne hx hxt) : x ∉ after.vertices)
  have hy : y ∈ after.vertices.reverse := by
    simpa using (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ after)
  rw [vertices_comp, vertices_nil_cons_comp]
  simpa only [List.reverse_append, List.reverse_cons,
    List.append_assoc, List.idxOf_append_of_mem hy, List.idxOf_append_of_notMem hx,
    List.singleton_append, List.idxOf_cons_self, add_zero] using List.idxOf_lt_length_of_mem hy

/-- Fix the endpoint and send every other vertex along its last exit from a walk.
The resulting parent function is an arborescence converging to the endpoint. -/
theorem isArborescence_of_isLastExit (c : ArrowWalk Q s t) {p : V → V} (hp : p t = t)
    (hlast : ∀ x, x ≠ t → ∃ e : Q x (p x), c.IsLastExit e) :
    TauCeti.IsArborescence t p := by
  classical
  apply isArborescence_def.mpr
  refine ⟨hp, fun x ↦ ?_⟩
  induction x using (measure fun v ↦ c.vertices.reverse.idxOf v).wf.induction with
  | h x ih =>
    by_cases hxt : x = t
    · exact ⟨0, hxt⟩
    obtain ⟨e, he⟩ := hlast x hxt
    obtain ⟨n, hn⟩ := ih (p x) (he.idxOf_reverse_vertices_lt hxt)
    exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩

/-- If a walk visits every nonterminal vertex, its last exits determine a unique
parent function forming an arborescence toward its endpoint. -/
theorem existsUnique_isArborescence_and_isLastExit (c : ArrowWalk Q s t)
    (hvisit : ∀ x, x ≠ t → x ∈ c.vertices) :
    ∃! p : V → V, TauCeti.IsArborescence t p ∧
      ∀ x, x ≠ t → ∃ e : Q x (p x), c.IsLastExit e := by
  classical
  have hex (x : {x : V // x ≠ t}) : ∃ y, ∃ e : Q x y, c.IsLastExit e :=
    c.exists_isLastExit (hvisit x x.property) x.property
  choose parent edge hedge using hex
  let p (x : V) := if h : x = t then t else parent ⟨x, h⟩
  have hp : p t = t := by simp [p]
  have hlast (x : V) (hxt : x ≠ t) : ∃ e : Q x (p x), c.IsLastExit e := by
    dsimp only [p]
    rw [dite_eq_right hxt]
    exact ⟨edge ⟨x, hxt⟩, hedge ⟨x, hxt⟩⟩
  refine ⟨p, ⟨c.isArborescence_of_isLastExit hp hlast, hlast⟩, ?_⟩
  intro q hq
  funext x
  by_cases hxt : x = t
  · subst x
    exact hq.1.apply_root.trans hp.symm
  obtain ⟨e, he⟩ := hq.2 x hxt
  obtain ⟨f, hf⟩ := hlast x hxt
  exact congrArg Sigma.fst (he.eq hf)

/-- The last exits of an Eulerian circuit determine a unique arborescence toward
its initial vertex whenever every other vertex has an outgoing arrow. -/
theorem IsEulerianCircuit.existsUnique_isArborescence_and_isLastExit
    {c : ArrowWalk Q s s} (hc : c.IsEulerianCircuit)
    (hout : ∀ x, x ≠ s → ∃ y, Nonempty (Q x y)) :
    ∃! p : V → V, TauCeti.IsArborescence s p ∧
      ∀ x, x ≠ s → ∃ e : Q x (p x), c.IsLastExit e := by
  apply c.existsUnique_isArborescence_and_isLastExit
  intro x hxs
  obtain ⟨y, ⟨e⟩⟩ := hout x hxs
  exact c.source_mem_vertices_of_mem_arrows (hc.mem_arrows ⟨x, y, e⟩)

/-- In a finite arrow family of positive out-degrees, the last exits of any Eulerian
circuit form the unique parent arborescence specified by those exits. -/
theorem IsEulerianCircuit.existsUnique_isArborescence_and_isLastExit_of_outDegree_pos
    [Fintype V] [∀ x y, Fintype (Q x y)] {c : ArrowWalk Q s s}
    (hc : c.IsEulerianCircuit) (hout : ∀ x, 0 < outDegree Q x) :
    ∃! p : V → V, TauCeti.IsArborescence s p ∧
      ∀ x, x ≠ s → ∃ e : Q x (p x), c.IsLastExit e :=
  hc.existsUnique_isArborescence_and_isLastExit fun x _ ↦ (outDegree_pos_iff Q x).1 (hout x)

end TauCeti.ArrowWalk
