/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Union
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# The circle graph of two perfect matchings

Let `D` and `E` be perfect matchings of `α`. Joining every point to its partner in `D` and to its
partner in `E` gives a simple graph on `α`, the **circle graph**
`TauCeti.PerfectMatching.circleGraph D E`. Drawing the arcs of `D` below a line and the arcs of
`E`, reflected, above it, its connected components are the closed circles of the picture. This is
how a pair of crossingless matchings gives a closed diagram, and the number of its circles,
`TauCeti.PerfectMatching.circleCount D E`, governs the multiplication of the diagram algebras
built on matchings, such as Khovanov's arc algebras.

The components are the alternating cycles of `TauCeti.PerfectMatching.unionSetoid D E`
(`TauCeti.PerfectMatching.reachable_circleGraph_iff`), each of which carries exactly two cycles of
the permutation `D * E`, so `2 * circleCount D E = orbitCount (D * E)`. The calculus of the circle
count follows from the theory of orbit counts: on `2 n` points there are at most `n` circles, with
equality exactly for `D = E`, and the triangle inequality of the reflection length gives a triangle
inequality for circle counts. When the three matchings have a common transversal, which for
crossingless matchings is the set of even points, the sign of a permutation gives the parity rule.

If `α` is finite, a component of the circle graph is either a common arc of `D` and `E`, a single
edge, or a cycle through at least four points along which arcs of `D` and of `E` alternate.

## Main definitions

* `TauCeti.PerfectMatching.circleGraph D E`: the simple graph on `α` joining each point to its two
  partners.
* `TauCeti.PerfectMatching.circleCount D E`: the number of its connected components.

## Main results

* `TauCeti.PerfectMatching.reachable_circleGraph_iff`: the components are the alternating cycles.
* `TauCeti.PerfectMatching.two_mul_circleCount`: `2 * circleCount D E = orbitCount (D * E)`.
* `TauCeti.PerfectMatching.two_mul_circleCount_le`,
  `TauCeti.PerfectMatching.two_mul_circleCount_eq_card_iff`: there are at most half as many
  circles as points, with equality exactly when `D = E`.
* `TauCeti.PerfectMatching.two_mul_circleCount_add_two_mul_circleCount_le`: the triangle
  inequality `c(D,E) + c(E,F) ≤ |α| / 2 + c(D,F)`.
* `TauCeti.PerfectMatching.circleCount_add_circleCount_modEq`: the parity rule
  `c(D,E) + c(E,F) ≡ |T| + c(D,F) [MOD 2]` for a common transversal `T`; without one it can fail
  (`TauCeti.PerfectMatching.not_circleCount_add_circleCount_modEq_fin_four`).
* `TauCeti.PerfectMatching.even_ncard_supp_circleGraph`,
  `TauCeti.PerfectMatching.supp_connectedComponentMk_circleGraph_eq_pair_iff`,
  `TauCeti.PerfectMatching.exists_isCycle_of_apply_ne`: every circle passes through an even number
  of points; it is a common arc exactly when it passes through a point whose two partners agree,
  and, if `α` is finite, a cycle covering its points otherwise.

## References

* M. Khovanov, *A functor-valued invariant of tangles*, Algebr. Geom. Topol. 2 (2002), 665–741,
  §2.4.
* M. Khovanov, *Crossingless matchings and the cohomology of (n,n) Springer varieties*, Commun.
  Contemp. Math. 6 (2004), 561–577, §3.
-/

public section

open Equiv Equiv.Perm Finset

namespace TauCeti

variable {α β : Type*}

namespace PerfectMatching

/-! ### The circle graph -/

/-- The **circle graph** of two perfect matchings `D` and `E` of `α`: each point is adjacent to its
partner in `D` and to its partner in `E`. Drawing the arcs of `D` below a line and those of `E`
above it, its connected components are the closed circles of the picture. -/
def circleGraph (D E : PerfectMatching α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y ↦ D.val x = y ∨ E.val x = y

variable {D E F : PerfectMatching α} {x y : α}

/-- Two points are adjacent in the circle graph when one is the partner of the other in `D` or in
`E`. -/
@[simp]
theorem circleGraph_adj : (circleGraph D E).Adj x y ↔ y = D.val x ∨ y = E.val x := by
  rw [circleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact .inl h.symm
    · exact .inr h.symm
    · exact .inl (D.apply_eq_of_apply_eq h).symm
    · exact .inr (E.apply_eq_of_apply_eq h).symm
  · rintro (rfl | rfl)
    · exact ⟨(D.apply_ne x).symm, .inl (.inl rfl)⟩
    · exact ⟨(E.apply_ne x).symm, .inl (.inr rfl)⟩

/-- The neighbours of a point in the circle graph are its partners in `D` and in `E`. -/
@[simp]
theorem neighborSet_circleGraph (D E : PerfectMatching α) (x : α) :
    (circleGraph D E).neighborSet x = {D.val x, E.val x} := by
  ext y
  simp [circleGraph_adj]

/-- A point is adjacent to its partner in `D`. -/
theorem circleGraph_adj_left (D E : PerfectMatching α) (x : α) :
    (circleGraph D E).Adj x (D.val x) :=
  circleGraph_adj.2 (.inl rfl)

/-- A point is adjacent to its partner in `E`. -/
theorem circleGraph_adj_right (D E : PerfectMatching α) (x : α) :
    (circleGraph D E).Adj x (E.val x) :=
  circleGraph_adj.2 (.inr rfl)

/-- The circle graph does not depend on the order of the two matchings. -/
theorem circleGraph_comm (D E : PerfectMatching α) : circleGraph D E = circleGraph E D := by
  ext x y
  simp only [circleGraph_adj, or_comm]

/-- Relabelling the points along `e` relabels the circle graph. Since `circleGraph_adj` is a simp
lemma, `simp` proves this by itself. -/
theorem circleGraph_congr_adj_apply_apply (e : α ≃ β) :
    (circleGraph (congr e D) (congr e E)).Adj (e x) (e y) ↔ (circleGraph D E).Adj x y := by
  simp [circleGraph_adj, e.injective.eq_iff]

/-- **The circles are the alternating cycles.** Two points lie on the same component of the circle
graph exactly when they lie on the same alternating cycle of `D` and `E`. -/
theorem reachable_circleGraph_iff :
    (circleGraph D E).Reachable x y ↔ unionSetoid D E x y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact (unionSetoid D E).refl _
    | tail _ hadj ih =>
      refine (unionSetoid D E).trans ih ?_
      rcases circleGraph_adj.1 hadj with rfl | rfl
      · exact unionSetoid_apply_left D E _
      · exact unionSetoid_apply_right D E _
  · intro h
    refine SimpleGraph.ConnectedComponent.exact (apply_eq_of_unionSetoid
      (m := (circleGraph D E).connectedComponentMk) (fun a ↦ ?_) (fun a ↦ ?_) h)
    · exact SimpleGraph.ConnectedComponent.sound (circleGraph_adj_left D E a).reachable.symm
    · exact SimpleGraph.ConnectedComponent.sound (circleGraph_adj_right D E a).reachable.symm

/-- The circles of `D` and `E`, the components of the circle graph, are the alternating cycles. -/
def circleGraphConnectedComponentEquiv (D E : PerfectMatching α) :
    (circleGraph D E).ConnectedComponent ≃ Quotient (unionSetoid D E) :=
  Quot.congrRight fun _ _ ↦ reachable_circleGraph_iff

/-- The equivalence of the circles with the alternating cycles sends the circle through a point
to the alternating cycle through it. -/
@[simp]
theorem circleGraphConnectedComponentEquiv_mk (D E : PerfectMatching α) (x : α) :
    circleGraphConnectedComponentEquiv D E ((circleGraph D E).connectedComponentMk x) =
      Quotient.mk (unionSetoid D E) x := (rfl)

/-! ### The circle count -/

/-- The **circle count** of two perfect matchings: the number of connected components of their
circle graph, the circles of the closed diagram they form. -/
noncomputable def circleCount (D E : PerfectMatching α) : ℕ :=
  Nat.card (circleGraph D E).ConnectedComponent

/-- The circle count is the number of components of the circle graph. -/
theorem circleCount_def (D E : PerfectMatching α) :
    circleCount D E = Nat.card (circleGraph D E).ConnectedComponent := (rfl)

/-- The circle count is the number of alternating cycles. -/
theorem circleCount_eq_natCard_quotient (D E : PerfectMatching α) :
    circleCount D E = Nat.card (Quotient (unionSetoid D E)) :=
  Nat.card_congr (circleGraphConnectedComponentEquiv D E)

/-- The circle count is the number of parts of the cycle type of the union. -/
theorem circleCount_eq_card_unionCycleType [Finite α] (D E : PerfectMatching α) :
    circleCount D E = Multiset.card (unionCycleType D E) := by
  rw [card_unionCycleType, circleCount_eq_natCard_quotient]

/-- **Each circle carries two cycles of `D * E`**, one for each direction of travel, so the
product `D * E` has twice as many orbits as there are circles. -/
theorem two_mul_circleCount (D E : PerfectMatching α) :
    2 * circleCount D E = orbitCount (D.val * E.val) := by
  rw [circleCount_eq_natCard_quotient, ← D.prop.two_mul_card_quotient_eqvGen E.prop]
  -- `unionSetoid D E` is the equivalence relation generated by the arcs of `D` and of `E`.
  exact congrArg (2 * ·) (Nat.card_congr (Quotient.congrRight fun _ _ ↦
    unionSetoid_iff_sameCycle.trans
      (D.prop.involutive.eqvGen_iff_sameCycle E.prop.involutive).symm))

/-- The circle count does not depend on the order of the two matchings. -/
theorem circleCount_comm (D E : PerfectMatching α) : circleCount D E = circleCount E D := by
  rw [circleCount_def, circleCount_def, circleGraph_comm]

/-- Relabelling the points does not change the circle count. -/
@[simp]
theorem circleCount_congr (e : α ≃ β) (D E : PerfectMatching α) :
    circleCount (congr e D) (congr e E) = circleCount D E := by
  have h := two_mul_circleCount (congr e D) (congr e E)
  rw [congr_val, congr_val, ← permCongr_mul, orbitCount_permCongr, ← two_mul_circleCount] at h
  omega

/-- **A matching closed by itself has one circle for each arc**, so there are half as many circles
as points. -/
theorem two_mul_circleCount_self (D : PerfectMatching α) : 2 * circleCount D D = Nat.card α := by
  rw [two_mul_circleCount, show D.val * D.val = 1 from Equiv.ext D.apply_apply, orbitCount_one]

/-- **Every circle passes through at least two points**, so there are at most half as many circles
as points. -/
theorem two_mul_circleCount_le [Finite α] (D E : PerfectMatching α) :
    2 * circleCount D E ≤ Nat.card α :=
  (two_mul_circleCount D E).trans_le (D.val * E.val).orbitCount_le_card

/-- There are exactly half as many circles as points only when the two matchings agree. -/
theorem two_mul_circleCount_eq_card_iff [Finite α] :
    2 * circleCount D E = Nat.card α ↔ D = E := by
  rw [two_mul_circleCount, orbitCount_eq_card_iff, mul_eq_one_iff_eq_inv]
  refine ⟨fun h ↦ ext fun a ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Perm.inv_def, symm_apply_eq, E.apply_apply]
  · subst h
    exact Equiv.ext fun a ↦ by rw [Perm.inv_def, eq_symm_apply, D.apply_apply]

/-- **The triangle inequality of the circle count**: `c(D,E) + c(E,F) ≤ |α| / 2 + c(D,F)`, stated
without division. -/
theorem two_mul_circleCount_add_two_mul_circleCount_le [Finite α] (D E F : PerfectMatching α) :
    2 * circleCount D E + 2 * circleCount E F ≤ Nat.card α + 2 * circleCount D F := by
  have h := (D.val * F.val).orbitCount_mul_add_orbitCount_le_orbitCount_add_card (F.val * E.val)
  rw [← mul_assoc, mul_assoc D.val, show F.val * F.val = 1 from Equiv.ext F.apply_apply,
    mul_one, ← two_mul_circleCount, ← two_mul_circleCount, ← two_mul_circleCount,
    circleCount_comm F] at h
  omega

/-- Two matchings of `α ⊕ β` given by bijections `e, e' : α ≃ β` have one circle for each orbit
of the permutation `e.symm ∘ e'` of `α`. -/
@[simp]
theorem circleCount_ofEquiv (e e' : α ≃ β) :
    circleCount (ofEquiv e) (ofEquiv e') = orbitCount (e'.trans e.symm) := by
  rw [circleCount_eq_natCard_quotient, orbitCount_def]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun z ↦ Quotient.mk (SameCycle.setoid (e'.trans e.symm)) (Sum.elim id e.symm z))
    fun _ _ h ↦ Quotient.sound (unionSetoid_ofEquiv_iff.1 h)) ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (unionSetoid_ofEquiv_iff.2 (Quotient.exact h))
  · rintro ⟨a⟩
    exact ⟨Quotient.mk _ (.inl a), rfl⟩

/-- **The parity rule of the circle count.** If the perfect matchings `D`, `E` and `F` have a
common transversal `T`, a set of points meeting every arc of each of them exactly once, then
`c(D,E) + c(E,F) ≡ |T| + c(D,F) (mod 2)`. -/
theorem circleCount_add_circleCount_modEq [Fintype α] {T : Finset α}
    (hD : IsInvolutionTransversal D.val univ T) (hE : IsInvolutionTransversal E.val univ T)
    (hF : IsInvolutionTransversal F.val univ T) :
    circleCount D E + circleCount E F ≡ #T + circleCount D F [MOD 2] := by
  classical
  obtain ⟨c, rfl⟩ := hE.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq.1 hD
  obtain ⟨c', rfl⟩ := hE.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq.1 hF
  -- Write `E` in its normal form too; its first occurrence is in `hE`, which must stay unchanged.
  nth_rw 2 3 [← hE.congr_sumEquiv_ofEquiv_refl]
  simp only [circleCount_congr, circleCount_ofEquiv, Equiv.refl_symm, Equiv.trans_refl]
  rw [show (Equiv.refl _).trans c.symm = c⁻¹ by rw [Equiv.refl_trans, Perm.inv_def],
    show c'.trans c.symm = c⁻¹ * c' by rw [Perm.mul_def, Perm.inv_def], orbitCount_inv]
  -- The three circle counts are the orbit counts of `c`, `c'` and `c⁻¹ * c'`.
  simpa [orbitCount_inv, Fintype.card_coe] using c⁻¹.orbitCount_add_orbitCount_modEq c'

/-- Two distinct perfect matchings of four points close up into a single circle. -/
theorem circleCount_eq_one_of_ne_fin_four {D E : PerfectMatching (Fin 4)} (h : D ≠ E) :
    circleCount D E = 1 := by
  have h₂ := two_mul_circleCount D E
  rw [D.prop.orbitCount_mul_fin_four E.prop, ite_eq_right fun h' ↦ absurd (Subtype.ext h') h]
    at h₂
  omega

/-- **The parity rule needs a common transversal.** Any three distinct perfect matchings of four
points, such as the two crossingless matchings and the crossing one, have pairwise circle count
`1`, so `c(D,E) + c(E,F) = 2` while `2 + c(D,F) = 3`. -/
theorem not_circleCount_add_circleCount_modEq_fin_four {D E F : PerfectMatching (Fin 4)}
    (hDE : D ≠ E) (hEF : E ≠ F) (hDF : D ≠ F) :
    ¬ circleCount D E + circleCount E F ≡ 2 + circleCount D F [MOD 2] := by
  rw [circleCount_eq_one_of_ne_fin_four hDE, circleCount_eq_one_of_ne_fin_four hEF,
    circleCount_eq_one_of_ne_fin_four hDF]
  decide

/-! ### The shape of the circles -/

/-- A point lies on the same circle as its partner in `D`. -/
@[simp]
theorem connectedComponentMk_apply_left (D E : PerfectMatching α) (x : α) :
    (circleGraph D E).connectedComponentMk (D.val x) = (circleGraph D E).connectedComponentMk x :=
  (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (circleGraph_adj_left D E x)).symm

/-- A point lies on the same circle as its partner in `E`. -/
@[simp]
theorem connectedComponentMk_apply_right (D E : PerfectMatching α) (x : α) :
    (circleGraph D E).connectedComponentMk (E.val x) = (circleGraph D E).connectedComponentMk x :=
  (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (circleGraph_adj_right D E x)).symm

/-- **Every circle passes through an even number of points**: the matching `D` pairs off its
points. An infinite circle has `Set.ncard` zero. -/
theorem even_ncard_supp_circleGraph (C : (circleGraph D E).ConnectedComponent) :
    Even C.supp.ncard := by
  by_cases hfin : C.supp.Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    refine D.prop.even_card_of_mapsTo fun x hx ↦ ?_
    simp only [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rwa [connectedComponentMk_apply_left]
  · rw [Set.Infinite.ncard hfin]
    exact Even.zero

/-- **The circles through two points are the common arcs.** The circle through `x` consists of
`x` and its partner in `D` alone exactly when `x` has the same partner in `D` and in `E`. -/
theorem supp_connectedComponentMk_circleGraph_eq_pair_iff :
    ((circleGraph D E).connectedComponentMk x).supp = {x, D.val x} ↔ D.val x = E.val x := by
  constructor
  · intro h
    have hE : E.val x ∈ ((circleGraph D E).connectedComponentMk x).supp :=
      connectedComponentMk_apply_right D E x
    rw [h] at hE
    exact (hE.resolve_left (E.apply_ne x)).symm
  · intro h
    ext y
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · -- The pair `{x, D x}` contains the neighbours of each of its points.
      replace hy := SimpleGraph.reachable_iff_reflTransGen _ _ |>.1 hy.symm
      induction hy with
      | refl => exact .inl rfl
      | tail _ hadj ih =>
        rcases ih with rfl | rfl <;> rcases circleGraph_adj.1 hadj with rfl | rfl
        · exact .inr rfl
        · exact .inr h.symm
        · exact .inl (D.apply_apply _)
        · exact .inl (by rw [h, E.apply_apply])
    · rintro (rfl | rfl)
      · rfl
      · exact (circleGraph_adj_left D E x).reachable.symm

/-- If the two partners of `y` differ, then so do the two partners of each neighbour of `y`. -/
private theorem apply_ne_of_circleGraph_adj {z : α} (hne : D.val y ≠ E.val y)
    (h : (circleGraph D E).Adj y z) : D.val z ≠ E.val z := by
  rcases circleGraph_adj.1 h with rfl | rfl <;> intro hz
  · rw [D.apply_apply] at hz
    exact hne (E.apply_eq_of_apply_eq hz.symm).symm
  · rw [E.apply_apply] at hz
    exact hne (D.apply_eq_of_apply_eq hz)

/-- The graph of the arcs of `D`, of which `D` is a perfect matching in Mathlib's sense. -/
private def arcGraph (D : PerfectMatching α) : SimpleGraph α :=
  SimpleGraph.fromRel fun y z ↦ D.val y = z

private theorem arcGraph_adj {z : α} : (arcGraph D).Adj y z ↔ z = D.val y := by
  rw [arcGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.symm
    · exact (D.apply_eq_of_apply_eq h).symm
  · rintro rfl
    exact ⟨(D.apply_ne y).symm, .inl rfl⟩

private theorem isPerfectMatching_arcGraph : (⊤ : (arcGraph D).Subgraph).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun y ↦
    ⟨D.val y, SimpleGraph.Subgraph.top_adj.2 (arcGraph_adj.2 rfl),
      fun _ h ↦ arcGraph_adj.1 (SimpleGraph.Subgraph.top_adj.1 h)⟩

/-- The circle graph with the common arcs of `D` and `E` deleted: the symmetric difference of the
graphs of their arcs. -/
private def noncommonGraph (D E : PerfectMatching α) : SimpleGraph α :=
  symmDiff (arcGraph D) (arcGraph E)

private theorem noncommonGraph_adj {z : α} :
    (noncommonGraph D E).Adj y z ↔ D.val y ≠ E.val y ∧ (circleGraph D E).Adj y z := by
  rw [noncommonGraph, symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
    SimpleGraph.sdiff_adj, arcGraph_adj, arcGraph_adj, circleGraph_adj]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨h, .inl rfl⟩
    · exact ⟨Ne.symm h, .inr rfl⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact .inl ⟨rfl, hne⟩
    · exact .inr ⟨rfl, Ne.symm hne⟩

private theorem noncommonGraph_le : noncommonGraph D E ≤ circleGraph D E :=
  fun _ _ h ↦ (noncommonGraph_adj.1 h).2

/-- Deleting the common arcs leaves a union of disjoint cycles, by Mathlib's theorem on the
symmetric difference of two perfect matchings. -/
private theorem isCycles_noncommonGraph : (noncommonGraph D E).IsCycles :=
  (isPerfectMatching_arcGraph (D := D)).symmDiff_isCycles (isPerfectMatching_arcGraph (D := E))

/-- Starting from a point whose two partners differ, the circle graph and the graph without the
common arcs reach the same points. -/
private theorem reachable_noncommonGraph_of_reachable (hne : D.val x ≠ E.val x)
    (h : (circleGraph D E).Reachable x y) :
    (noncommonGraph D E).Reachable x y ∧ D.val y ≠ E.val y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨.rfl, hne⟩
  | tail _ hadj ih =>
    exact ⟨ih.1.trans (noncommonGraph_adj.2 ⟨ih.2, hadj⟩).reachable,
      apply_ne_of_circleGraph_adj ih.2 hadj⟩

/-- **A circle which is not a common arc is a cycle.** If the two partners of `x` differ, then the
circle through `x` is traced by a cycle of the circle graph based at `x`, visiting each of its
points. Each point of the circle has exactly two neighbours, its partners in `D` and in `E`
(`TauCeti.PerfectMatching.neighborSet_circleGraph`), so the arcs of `D` and of `E` alternate along
the cycle. -/
theorem exists_isCycle_of_apply_ne [Finite α] (hne : D.val x ≠ E.val x) :
    ∃ p : (circleGraph D E).Walk x x, p.IsCycle ∧
      p.toSubgraph.verts = ((circleGraph D E).connectedComponentMk x).supp := by
  obtain ⟨p, hp, hverts⟩ :=
    isCycles_noncommonGraph.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := (noncommonGraph D E).connectedComponentMk x) rfl
      ⟨D.val x, noncommonGraph_adj.2 ⟨hne, circleGraph_adj_left D E x⟩⟩
  refine ⟨p.mapLe noncommonGraph_le, (SimpleGraph.Walk.isCycle_mapLe _).2 hp, ?_⟩
  rw [SimpleGraph.Walk.verts_toSubgraph, SimpleGraph.Walk.support_mapLe_eq_support,
    ← SimpleGraph.Walk.verts_toSubgraph, hverts]
  ext y
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun hy ↦ hy.mono noncommonGraph_le,
    fun hy ↦ (reachable_noncommonGraph_of_reachable hne hy.symm).1.symm⟩

/-- A circle which is not a common arc passes through at least four points. -/
theorem four_le_ncard_supp_of_apply_ne [Finite α] (hne : D.val x ≠ E.val x) :
    4 ≤ ((circleGraph D E).connectedComponentMk x).supp.ncard := by
  have hsub : {x, D.val x, E.val x} ⊆ ((circleGraph D E).connectedComponentMk x).supp := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff, connectedComponentMk_apply_left,
      connectedComponentMk_apply_right, and_self]
  have h3 : ({x, D.val x, E.val x} : Set α).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨x, D.val x, E.val x, (D.apply_ne x).symm, (E.apply_ne x).symm, hne, rfl⟩
  have hle := h3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨k, hk⟩ := even_ncard_supp_circleGraph ((circleGraph D E).connectedComponentMk x)
  omega

end PerfectMatching

end TauCeti
