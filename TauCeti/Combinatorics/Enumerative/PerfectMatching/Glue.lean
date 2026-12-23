/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Gluing two perfect matchings along a common side

Let `D` be a perfect matching of `α ⊕ β` and `E` a perfect matching of `β ⊕ γ`. Identifying the two
copies of `β` turns the arcs of `D` and the arcs of `E` into the edges of one graph on the points
`α ⊕ β ⊕ γ`, the **glued graph** `TauCeti.PerfectMatching.glueGraph D E`. An *outer* point, one of
`α` or of `γ`, lies on a single arc, and a point of the common side `β` lies on one arc of `D` and
on one arc of `E`. So when there are finitely many points, following the arcs traces out paths,
whose two ends are outer points, and circles, all of whose points lie on the common side. The
components of the second kind are the **closed components**
`TauCeti.PerfectMatching.closedComponents D E`. They are singled out by their points and not as the
cycles of the graph, because a circle through only two points, where an arc of `D` and an arc of `E`
join the same two points, is a single edge of the simple graph.

This is the combinatorics of stacking two diagrams, whose arcs match the points of a bottom row and
a top row: the diagrams are glued along the middle row, the paths are the strands of the composite,
and the closed components are the circles that close up in the middle. The three rows may have
different sizes. For a Brauer diagram `D₁` stacked above a Brauer diagram `D₂` on the same number of
strands, compare `TauCeti.MiddleAdj D₁ D₂`, the graph on the middle row alone, and its loop count
`TauCeti.middleLoopCount D₁ D₂`.

A labelling of the points that is constant along the arcs has one value on each component. Labels at
the outer points, if they agree at any two connected outer points, determine it on every component
that is not closed and leave it free on each closed component. So the closed components are counted
by the extensions of such labels
(`TauCeti.PerfectMatching.natCard_labelling_eq_pow_ncard_closedComponents`).

## Main definitions

* `TauCeti.PerfectMatching.glueGraph D E`: the graph on `α ⊕ β ⊕ γ` formed by the arcs of `D` and
  the arcs of `E`.
* `TauCeti.PerfectMatching.closedComponents D E`: its components contained in the common side `β`.

## Main results

* `TauCeti.PerfectMatching.glueGraph_adj_inl`, `TauCeti.PerfectMatching.glueGraph_adj_inr_inl`,
  `TauCeti.PerfectMatching.glueGraph_adj_inr_inr`: the neighbours of a point of `α`, of `β` and of
  `γ`.
* `TauCeti.PerfectMatching.mem_closedComponents_iff_forall_ne`: the closed components are those
  containing no outer point.
* `TauCeti.PerfectMatching.natCard_labelling_eq_pow_ncard_closedComponents`: when there are finitely
  many closed components, labels at the outer points that agree at connected outer points have
  `Nat.card L ^ c` extensions to a labelling constant along the arcs, where `c` is the number of
  closed components.
-/

public section

namespace TauCeti

namespace PerfectMatching

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- **The graph of two matchings glued along a common side**: the points are those of `α`, of `β`
and of `γ`, and two points are adjacent when an arc of `D`, a perfect matching of `α ⊕ β`, or an arc
of `E`, a perfect matching of `β ⊕ γ`, joins them. -/
def glueGraph (D : PerfectMatching (α ⊕ β)) (E : PerfectMatching (β ⊕ γ)) :
    SimpleGraph (α ⊕ β ⊕ γ) where
  Adj a b := (∃ x, a = x.map id .inl ∧ b = (D.val x).map id .inl) ∨
    ∃ y, a = .inr y ∧ b = .inr (E.val y)
  symm.symm := by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
    · exact .inl ⟨D.val x, rfl, by rw [D.apply_apply]⟩
    · exact .inr ⟨E.val y, rfl, by rw [E.apply_apply]⟩
  loopless.irrefl := by
    rintro _ (⟨x, rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact D.apply_ne x (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩ h).symm
    · exact E.apply_ne y (Sum.inr_injective h).symm

variable (D : PerfectMatching (α ⊕ β)) (E : PerfectMatching (β ⊕ γ))

/-- Two points of the glued graph are adjacent when they are the ends of an arc of `D` or the ends
of an arc of `E`. -/
theorem glueGraph_adj_iff {a b : α ⊕ β ⊕ γ} :
    (D.glueGraph E).Adj a b ↔ (∃ x, a = x.map id .inl ∧ b = (D.val x).map id .inl) ∨
      ∃ y, a = .inr y ∧ b = .inr (E.val y) := (Iff.rfl)

/-- A point of `α` has one neighbour, its partner under `D`. -/
@[simp]
theorem glueGraph_adj_inl {a : α} {b : α ⊕ β ⊕ γ} :
    (D.glueGraph E).Adj (.inl a) b ↔ b = (D.val (.inl a)).map id .inl := by
  simp [glueGraph_adj_iff, Sum.exists]

/-- The neighbours of a point of the common side `β` are its partner under `D` and its partner
under `E`; in particular there are at most two. -/
@[simp]
theorem glueGraph_adj_inr_inl {j : β} {b : α ⊕ β ⊕ γ} :
    (D.glueGraph E).Adj (.inr (.inl j)) b ↔
      b = (D.val (.inr j)).map id .inl ∨ b = .inr (E.val (.inl j)) := by
  simp [glueGraph_adj_iff, Sum.exists]

/-- A point of `γ` has one neighbour, its partner under `E`. -/
@[simp]
theorem glueGraph_adj_inr_inr {c : γ} {b : α ⊕ β ⊕ γ} :
    (D.glueGraph E).Adj (.inr (.inr c)) b ↔ b = .inr (E.val (.inr c)) := by
  simp [glueGraph_adj_iff, Sum.exists]

/-- **The closed components of two glued matchings**: the connected components of the glued graph
all of whose points lie on the common side `β`. When there are finitely many points, these are the
circles that the arcs of `D` and `E` close up. -/
def closedComponents : Set (D.glueGraph E).ConnectedComponent :=
  {C | C.supp ⊆ Set.range fun j => .inr (.inl j)}

variable {D E}

/-- A component is closed when all its points lie on the common side `β`. -/
theorem mem_closedComponents {C : (D.glueGraph E).ConnectedComponent} :
    C ∈ D.closedComponents E ↔ C.supp ⊆ Set.range fun j => .inr (.inl j) := (Iff.rfl)

/-- A component is closed when it is the component of no outer point. -/
theorem mem_closedComponents_iff_forall_ne {C : (D.glueGraph E).ConnectedComponent} :
    C ∈ D.closedComponents E ↔
      ∀ x : α ⊕ γ, (D.glueGraph E).connectedComponentMk (x.map id .inr) ≠ C := by
  simp only [mem_closedComponents, Set.subset_def, Set.mem_range,
    SimpleGraph.ConnectedComponent.mem_supp_iff]
  constructor
  · rintro h x hx
    obtain ⟨j, hj⟩ := h _ hx
    rcases x with a | c <;> simp at hj
  · rintro h (a | j | c) hv
    · exact absurd hv (h (.inl a))
    · exact ⟨j, rfl⟩
    · exact absurd hv (h (.inr c))

/-- **Each closed component carries a free label.** Let `o` label the outer points by a type `L`,
with the same label at any two outer points connected in the glued graph, and suppose that there are
finitely many closed components. The extensions of `o` to a labelling of all points that is constant
along the arcs number `Nat.card L` to the power of the number of closed components: every other
component contains an outer point, which fixes its label. For an infinite `L` both sides are `1`
when there is no closed component and `0`, the value of `Nat.card` on infinite types, when there is
one. -/
theorem natCard_labelling_eq_pow_ncard_closedComponents {L : Type*} [Finite (D.closedComponents E)]
    {o : α ⊕ γ → L}
    (ho : ∀ ⦃x y⦄, (D.glueGraph E).Reachable (x.map id .inr) (y.map id .inr) → o x = o y) :
    Nat.card {f : α ⊕ β ⊕ γ → L // (∀ ⦃a b⦄, (D.glueGraph E).Adj a b → f a = f b) ∧
        ∀ x : α ⊕ γ, f (x.map id .inr) = o x} =
      Nat.card L ^ (D.closedComponents E).ncard := by
  classical
  have hC (C : {C // C ∉ D.closedComponents E}) :
      ∃ x : α ⊕ γ, (D.glueGraph E).connectedComponentMk (x.map id .inr) = C.val :=
    not_forall_not.mp (mt mem_closedComponents_iff_forall_ne.mpr C.property)
  choose x hx using hC
  rw [← Nat.card_coe_set_eq, ← Nat.card_fun]
  -- A labelling constant along the arcs is a function on the components, and the condition at the
  -- outer points prescribes its values off the closed components.
  let e := SimpleGraph.ConnectedComponent.funEquiv (D.glueGraph E) L
  refine Nat.card_congr (((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (e.subtypeEquiv fun g => ?_).symm).trans
    ((Equiv.subtypePreimage (· ∉ D.closedComponents E) (o ∘ x)).trans
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun C => not_not) (.refl L))))
  simp only [e, SimpleGraph.ConnectedComponent.funEquiv_apply_coe]
  refine ⟨fun h y => ?_, fun h => funext fun C => ?_⟩
  · have hy : (D.glueGraph E).connectedComponentMk (y.map id .inr) ∉ D.closedComponents E :=
      fun hy => mem_closedComponents_iff_forall_ne.mp hy y rfl
    exact (congrFun h ⟨_, hy⟩).trans (ho (SimpleGraph.ConnectedComponent.exact (hx ⟨_, hy⟩)))
  · rw [Function.comp_apply, Function.comp_apply, ← hx C, h]

end PerfectMatching

end TauCeti
