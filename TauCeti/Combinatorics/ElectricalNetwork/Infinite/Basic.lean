/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
import TauCeti.Data.Sym.Sym2

/-!
# Wired networks and the resistance to infinity

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define the wired network `N.wired S` of a finite set `S`, in which all
vertices outside `S` are merged into one vertex `none`, the wired resistance from `a` to
`none`, and the resistance to infinity `N.resistanceToInfty a`, its supremum over all finite
`S`. On a connected infinite network with finite weights, `R(a ↔ ∞)` is the increasing limit of
the wired resistances along an exhaustion, and the random walk is transient exactly when it is
finite; this file provides the objects for those results, together with `Finset.wiredLiftPair`
for lifting unordered pairs of vertices into `Option S` while preserving conductances of pairs
and finite sets of pairs with endpoints in `S`.

## Main definitions

* `TauCeti.ElectricalNetwork.wired`: the wired network on `Option S`.
* `Finset.wiredLiftPair`: lifts an unordered pair of vertices of `V` to the vertex type
  `Option S` of the wired network on `S`.
* `TauCeti.ElectricalNetwork.wiredResistance`: the effective resistance from `a` to `none`
  in `N.wired S`, and `0` when `a ∉ S`.
* `TauCeti.ElectricalNetwork.resistanceToInfty`: the supremum in `ℝ≥0∞` of the wired resistances
  over all finite sets.

## Main results

* `Finset.preimage_dite_some_none_singleton_none` and
  `Finset.preimage_dite_some_none_singleton_some`: the map that merges the vertices outside `S` into
  `none` takes the value `none` exactly outside `S`, and the value `some x` only at `x ∈ S`.
* `TauCeti.ElectricalNetwork.weight_wired_some`: wiring outside a finite set `S` preserves the
  weight of every vertex `x ∈ S` whose conductances are summable.
* `TauCeti.ElectricalNetwork.hasSum_laplacian_wired_mulVec_some`: for a potential that is constant
  outside `S`, the currents leaving a vertex `x ∈ S` in `N` are summable, and their sum is the
  current leaving `x` in `N.wired S`, provided the conductances at `x` are summable.
* `TauCeti.ElectricalNetwork.ofReal_wired_cond_some_none`: for a summable row,
  the boundary conductance is the extended nonnegative sum of the outside conductances.
* `TauCeti.ElectricalNetwork.wired_cond_some_none_pos_iff`: the edge from `x ∈ S` to the merged
  vertex is present exactly when the conductances at `x` are summable and `x` has a neighbour
  outside `S`.
* `TauCeti.ElectricalNetwork.exists_adj_of_wired_adj`: every edge of the wired network at a vertex
  of `S` comes from an edge of `N`.
* `TauCeti.ElectricalNetwork.graph_wired_adj_some_iff`: if the conductances at `x ∈ S` are summable,
  the edges of the wired network at `x` are exactly those that come from the edges of `N` at `x`.
* `TauCeti.ElectricalNetwork.exists_reachable_wired_of_notMem`: a vertex of `S` that is joined in
  `N` to a vertex outside `S` is joined in the wired network to the merged vertex, or to a vertex of
  a given set `A ⊆ S` outside which the conductances are summable.
* `TauCeti.ElectricalNetwork.reachable_wired_none_iff`: if the vertices of `S` that `x ∈ S` reaches
  in the wired network have summable conductances, `x` is joined there to the merged vertex exactly
  when it is joined in `N` to a vertex outside `S`. One direction,
  `TauCeti.ElectricalNetwork.exists_reachable_of_reachable_wired_none`, needs no summability.
* `TauCeti.ElectricalNetwork.connected_wired_iff`: if every vertex of `S` has summable conductances,
  the wired network of `S` is connected exactly when every vertex of `S` is joined in `N` to a
  vertex outside `S`.
* `TauCeti.ElectricalNetwork.connected_wired`: wiring a proper finite set in a preconnected
  network preserves connectivity when the rows inside the set are summable.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open scoped ENNReal Matrix

namespace Finset

variable {V : Type*}

/-- The map that sends the vertices of `S` to `some` and all others to `none` takes the value `none`
exactly outside `S`. -/
theorem preimage_dite_some_none_singleton_none (S : Finset V) [DecidablePred (· ∈ S)] :
    (fun y => if hy : y ∈ S then some (⟨y, hy⟩ : S) else none) ⁻¹' {none} = (↑S : Set V)ᶜ := by
  ext y
  simp

/-- The map that sends the vertices of `S` to `some` and all others to `none` takes the value
`some x` only at `x`. -/
theorem preimage_dite_some_none_singleton_some (S : Finset V) [DecidablePred (· ∈ S)] (x : S) :
    (fun y => if hy : y ∈ S then some (⟨y, hy⟩ : S) else none) ⁻¹' {some x} = {(x : V)} := by
  ext y
  by_cases hy : y ∈ S
  · simp [hy, Subtype.ext_iff]
  · simpa [hy] using fun h : y = x => hy (h ▸ x.property)

/-- Lift an unordered pair of vertices of `V` to `Option S` (the vertex type of the wired
network on `S`), sending vertices of `S` to `some` and all others to the wired vertex `none`. -/
def wiredLiftPair [DecidableEq V] (S : Finset V) : Sym2 V → Sym2 (Option S) :=
  Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Unfolding lemma for `Finset.wiredLiftPair`. -/
theorem wiredLiftPair_def [DecidableEq V] (S : Finset V) :
    S.wiredLiftPair = Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none :=
  (rfl)

/-- Value of `S.wiredLiftPair` on an unordered pair `s(x, y)`. -/
@[simp]
theorem wiredLiftPair_mk [DecidableEq V] (S : Finset V) (x y : V) :
    S.wiredLiftPair s(x, y) =
      s(if hx : x ∈ S then some ⟨x, hx⟩ else none, if hy : y ∈ S then some ⟨y, hy⟩ else none) := by
  rw [wiredLiftPair_def, Sym2.map_mk]

/-- `some x` belongs to `S.wiredLiftPair e` iff `(x : V) ∈ e`. -/
@[simp]
theorem some_mem_wiredLiftPair [DecidableEq V] (S : Finset V) (x : S) (e : Sym2 V) :
    some x ∈ S.wiredLiftPair e ↔ (x : V) ∈ e := by
  rw [wiredLiftPair_def, Sym2.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    split_ifs at h with hS
    cases h
    exact hy
  · exact fun hx => ⟨x, hx, by simp [x.property]⟩

/-- `none` belongs to `S.wiredLiftPair e` iff `e` has an endpoint outside `S`. -/
@[simp]
theorem none_mem_wiredLiftPair [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    none ∈ S.wiredLiftPair e ↔ ∃ x ∈ e, x ∉ S := by
  rw [wiredLiftPair_def, Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hS
    exact ⟨x, hx, hS⟩
  · exact fun ⟨x, hx, hS⟩ => ⟨x, hx, by simp [hS]⟩

/-- `S.wiredLiftPair` is injective on unordered pairs with both endpoints in `S`. -/
theorem wiredLiftPair_injOn [DecidableEq V] (S : Finset V) :
    Set.InjOn S.wiredLiftPair (S : Set V).sym2 :=
  Set.InjOn.sym2Map fun _ hx _ hy h => by
    simpa [Finset.mem_coe.1 hx, Finset.mem_coe.1 hy] using h

end Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The wired network of a finite set `S`: the vertices of `S` keep their conductances, and all
vertices outside `S` are merged into one vertex `none`, joined to `x ∈ S` with conductance
`∑' y ∉ S, N.cond x y`. This is the intended wiring only when the conductances at every vertex of
`S` are summable, as they are when `N` is locally finite (`IsLocallyFiniteNetwork.summable_cond`):
if the conductances at `x` are not summable, the `tsum` takes its junk value `0`, so the edge from
`x` to `none` is silently dropped. -/
noncomputable def wired (S : Finset V) : ElectricalNetwork (Option S) where
  cond
    | some x, some y => N.cond x y
    | some x, none => ∑' y : ↥((↑S : Set V)ᶜ), N.cond x y
    | none, some y => ∑' x : ↥((↑S : Set V)ᶜ), N.cond y x
    | none, none => 0
  symm := by
    rintro (_ | x) (_ | y)
    · rfl
    · rfl
    · rfl
    · exact N.symm x y
  nonneg := by
    rintro (_ | x) (_ | y)
    · exact le_rfl
    · exact tsum_nonneg fun z => N.nonneg y z
    · exact tsum_nonneg fun z => N.nonneg x z
    · exact N.nonneg x y

/-- Conductance between two vertices of `S` in the wired network. -/
@[simp]
theorem wired_cond_some_some (S : Finset V) (x y : S) :
    (N.wired S).cond (some x) (some y) = N.cond x y := (rfl)

/-- Conductance from a vertex of `S` to the merged vertex `none`. -/
@[simp]
theorem wired_cond_some_none (S : Finset V) (x : S) :
    (N.wired S).cond (some x) none = ∑' y : ↥((↑S : Set V)ᶜ), N.cond x y := (rfl)

section

variable {N} {S : Finset V}

/-- If the conductances at `x ∈ S` are summable, the conductance from `x` to the wired boundary is
the total conductance from `x` to the vertices outside `S`, as a sum in `ℝ≥0∞`. -/
theorem ofReal_wired_cond_some_none (x : S) (hx : Summable (N.cond x)) :
    ENNReal.ofReal ((N.wired S).cond (some x) none) =
      ∑' y : ↥((↑S : Set V)ᶜ), ENNReal.ofReal (N.cond x y) := by
  rw [wired_cond_some_none]
  exact ENNReal.ofReal_tsum_of_nonneg (fun y => N.nonneg x y) (hx.subtype _)

/-- The conductance from `x ∈ S` to the merged vertex is positive exactly when the conductances at
`x` are summable and one of those to the vertices outside `S` is positive. -/
theorem wired_cond_some_none_pos_iff (x : S) :
    0 < (N.wired S).cond (some x) none ↔ Summable (N.cond x) ∧ ∃ y ∉ S, 0 < N.cond x y := by
  rw [wired_cond_some_none]
  refine ⟨fun h => ⟨S.summable_compl_iff.1 (by_contra fun h' =>
    h.ne' (tsum_eq_zero_of_not_summable h')), ?_⟩, fun ⟨hsum, y, hy, hc⟩ =>
    (hsum.subtype _).tsum_pos (fun z => N.nonneg x z) ⟨y, by simpa using hy⟩ hc⟩
  by_contra! h0
  exact h.ne' ((tsum_congr fun y : ↥((↑S : Set V)ᶜ) =>
    (h0 y y.property).antisymm (N.nonneg x y)).trans tsum_zero)

/-- If the conductances at `x ∈ S` are summable, the conductance from `x` to the merged vertex
vanishes exactly when those from `x` to all vertices outside `S` do. -/
theorem wired_cond_some_none_eq_zero_iff (x : S) (hsum : Summable (N.cond x)) :
    (N.wired S).cond (some x) none = 0 ↔ ∀ y ∉ S, N.cond x y = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ((N.wired S).nonneg _ _).lt_iff_ne', wired_cond_some_none_pos_iff]
  simp [hsum, (N.nonneg _ _).lt_iff_ne']

/-- Every edge of `N.wired S` at a vertex `x ∈ S` comes from an edge of `N` from `x` to a vertex
`y`. Its other end is `y` if `y ∈ S`, and the merged vertex otherwise. -/
theorem exists_adj_of_wired_adj [DecidablePred (· ∈ S)] {x : S} {o : Option S}
    (h : (N.wired S).graph.Adj (some x) o) :
    ∃ y, N.graph.Adj x y ∧ (if hy : y ∈ S then some ⟨y, hy⟩ else none) = o := by
  rw [graph_adj] at h
  rcases o with _ | z
  · obtain ⟨-, y, hy, hc⟩ := (wired_cond_some_none_pos_iff x).1 h.2
    exact ⟨y, N.graph_adj.2 ⟨fun hxy => hy (hxy ▸ x.property), hc⟩, dite_eq_right hy⟩
  · rw [wired_cond_some_some] at h
    exact ⟨z, N.graph_adj.2 ⟨fun hxz => h.1 (congrArg some (Subtype.ext hxz)), h.2⟩,
      dite_eq_left z.property⟩

/-- If the conductances at `x ∈ S` are summable, the neighbours of `x` in `N.wired S` are its
neighbours `y` in `N`, each replaced by the merged vertex if `y ∉ S`. -/
theorem graph_wired_adj_some_iff [DecidablePred (· ∈ S)] {x : S}
    (hsum : Summable (N.cond x)) {o : Option S} : (N.wired S).graph.Adj (some x) o ↔
      ∃ y, N.graph.Adj x y ∧ (if hy : y ∈ S then some ⟨y, hy⟩ else none) = o := by
  refine ⟨exists_adj_of_wired_adj, ?_⟩
  rintro ⟨y, hxy, rfl⟩
  have hc := N.cond_pos_of_adj hxy
  rw [graph_adj]
  by_cases hy : y ∈ S
  · rw [dite_eq_left hy]
    exact ⟨fun h => hxy.ne (congrArg Subtype.val (Option.some_injective _ h)), by simpa using hc⟩
  · rw [dite_eq_right hy]
    exact ⟨Option.some_ne_none x, (wired_cond_some_none_pos_iff x).2 ⟨hsum, y, hy, hc⟩⟩

/-- Let `A ⊆ S`, and let every vertex of `S` outside `A` that `x ∈ S` reaches in `N.wired S` have
summable conductances. If `x` is joined in `N` to a vertex outside `S`, then it is joined in
`N.wired S` to `none` or to a vertex of `A`. -/
theorem exists_reachable_wired_of_notMem {A : Set S} {x : S} {z : V}
    (hsum : ∀ y : S, (N.wired S).graph.Reachable (some x) (some y) → y ∉ A → Summable (N.cond y))
    (hxz : N.graph.Reachable x z) (hz : z ∉ S) :
    ∃ b ∈ {none} ∪ some '' A, (N.wired S).graph.Reachable (some x) b := by
  classical
  by_contra! hx
  -- Otherwise every vertex joined to `x` in `N` lies in `S` and is joined to `x` in `N.wired S`.
  suffices h : ∃ hz : z ∈ S, (N.wired S).graph.Reachable (some x) (some ⟨z, hz⟩) from hz h.1
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxz
  clear hz
  induction hxz with
  | refl => exact ⟨x.property, .refl _⟩
  | @tail y z _ hyz ih =>
    obtain ⟨hy, hxy⟩ := ih
    have hyA : (⟨y, hy⟩ : S) ∉ A := fun h => hx _ (.inr ⟨_, h, rfl⟩) hxy
    have hxz := hxy.trans ((graph_wired_adj_some_iff (hsum _ hxy hyA)).2 ⟨z, hyz, rfl⟩).reachable
    by_cases hz : z ∈ S
    · exact ⟨hz, by rwa [dite_eq_left hz] at hxz⟩
    · rw [dite_eq_right hz] at hxz
      exact absurd hxz (hx none (by simp))

/-- If `x ∈ S` is joined in `N.wired S` to the merged vertex, then it is joined in `N` to a vertex
outside `S`. This needs no summability. -/
theorem exists_reachable_of_reachable_wired_none {x : S}
    (h : (N.wired S).graph.Reachable (some x) none) : ∃ y ∉ S, N.graph.Reachable x y := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  generalize ho : some x = o at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl => exact absurd ho (Option.some_ne_none x)
  | head hadj _ ih =>
    subst ho
    -- The first edge of the path comes from an edge of `N`, which leaves `S` or not.
    obtain ⟨y, hxy, rfl⟩ := exists_adj_of_wired_adj hadj
    by_cases hy : y ∈ S
    · obtain ⟨z, hz, hyz⟩ := ih (x := ⟨y, hy⟩) (by simp [hy])
      exact ⟨z, hz, hxy.reachable.trans hyz⟩
    · exact ⟨y, hy, hxy.reachable⟩

/-- Let every vertex of `S` that `x ∈ S` reaches in `N.wired S` have summable conductances. Then `x`
is joined in `N.wired S` to the merged vertex exactly when it is joined in `N` to a vertex outside
`S`. -/
theorem reachable_wired_none_iff {x : S} (hsum : ∀ y : S,
      (N.wired S).graph.Reachable (some x) (some y) → Summable (N.cond y)) :
    (N.wired S).graph.Reachable (some x) none ↔ ∃ y ∉ S, N.graph.Reachable x y := by
  refine ⟨exists_reachable_of_reachable_wired_none, fun ⟨y, hy, hxy⟩ => ?_⟩
  simpa using exists_reachable_wired_of_notMem (A := ∅) (fun z hz _ => hsum z hz) hxy hy

/-- If every vertex of the finite set `S` has summable conductances, then `N.wired S` is connected
exactly when every vertex of `S` is joined in `N` to a vertex outside `S`. The network `N` may have
several components. -/
theorem connected_wired_iff (hsum : ∀ x : S, Summable (N.cond x)) :
    (N.wired S).graph.Connected ↔ ∀ x : S, ∃ y ∉ S, N.graph.Reachable x y := by
  refine ⟨fun h x => exists_reachable_of_reachable_wired_none (h.preconnected _ _), fun h => ?_⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨none, ?_⟩
  rintro (_ | x)
  · exact .rfl
  · exact ((reachable_wired_none_iff fun y _ => hsum y).2 (h x)).symm

/-- Wiring a proper finite subset of a preconnected network gives a connected network
provided the conductances at every vertex of the set are summable. -/
theorem connected_wired (hc : N.graph.Preconnected)
    (hsum : ∀ x : S, Summable (N.cond x)) (hs : ∃ y, y ∉ S) :
    (N.wired S).graph.Connected :=
  (connected_wired_iff hsum).2 fun x => hs.imp fun y hy => ⟨hy, hc x y⟩

end

/-- Conductance from the merged vertex `none` to a vertex of `S`. -/
@[simp]
theorem wired_cond_none_some (S : Finset V) (y : S) :
    (N.wired S).cond none (some y) = ∑' x : ↥((↑S : Set V)ᶜ), N.cond y x := (rfl)

/-- The merged vertex `none` carries no loop. -/
@[simp]
theorem wired_cond_none_none (S : Finset V) : (N.wired S).cond none none = 0 := (rfl)

/-- Lifting an unordered pair with both endpoints in `S` to `N.wired S` preserves its
conductance. -/
@[simp]
theorem wired_edgeCond_wiredLiftPair [DecidableEq V] {S : Finset V} {e : Sym2 V}
    (he : ∀ x ∈ e, x ∈ S) :
    (N.wired S).edgeCond (S.wiredLiftPair e) = N.edgeCond e := by
  induction e with | _ x y =>
  simp [he x (Sym2.mem_mk_left ..), he y (Sym2.mem_mk_right ..)]

/-- The total conductance of `cut.image S.wiredLiftPair` in `N.wired S` equals that of `cut`
in `N` when both endpoints of every pair in `cut` lie in `S`. -/
@[simp]
theorem sum_edgeCond_wiredLiftPair_image [DecidableEq V] {S : Finset V} {cut : Finset (Sym2 V)}
    (hEnd : (cut : Set (Sym2 V)) ⊆ (S : Set V).sym2) :
    ∑ e' ∈ cut.image S.wiredLiftPair, (N.wired S).edgeCond e' = ∑ e ∈ cut, N.edgeCond e := by
  rw [Finset.sum_image (S.wiredLiftPair_injOn.mono hEnd)]
  exact Finset.sum_congr rfl fun e he =>
    N.wired_edgeCond_wiredLiftPair (Set.mem_sym2_iff_subset.1 (hEnd he))

/-- In the wired network `N.wired S`, every vertex `x ∈ S` with summable conductances in `N`
(automatic on a finite vertex type) keeps its weight from `N`. -/
@[simp]
theorem weight_wired_some (S : Finset V) (x : S)
    (hsum : Summable (N.cond x.val) := by exact .of_finite) :
    (N.wired S).weight (some x) = N.weight x.val := by
  rw [weight_eq_sum, Fintype.sum_option, wired_cond_some_none, weight_def,
    ← hsum.sum_add_tsum_compl (s := S), ← Finset.sum_coe_sort S, add_comm]
  simp only [wired_cond_some_some]

/-- Let the potential `f` on the vertices of `N` take the value `g none` at every vertex outside
`S`, and agree with the potential `g` on `S`. Then at a vertex `x ∈ S` whose conductances in `N` are
summable, the currents that `f` drives out of `x` in `N` are summable, and their sum is the value at
`x` of the Laplacian of `N.wired S` applied to `g`. -/
theorem hasSum_laplacian_wired_mulVec_some {S : Finset V} [DecidableEq S] {f : V → ℝ}
    {g : Option S → ℝ} (hg : ∀ y : S, g (some y) = f y) (hf : ∀ y ∉ S, f y = g none) (x : S)
    (hx : Summable (N.cond x)) :
    HasSum (fun y => N.cond x y * (f x - f y)) (((N.wired S).laplacian *ᵥ g) (some x)) := by
  -- The potential `f` has the finitely many values of `g`, so it is bounded.
  have hbound (y : V) : |f y| ≤ ∑ o, |g o| := by
    obtain ⟨o, ho⟩ : ∃ o, g o = f y := by
      by_cases hy : y ∈ S
      · exact ⟨some ⟨y, hy⟩, hg _⟩
      · exact ⟨none, (hf y hy).symm⟩
    rw [← ho]
    exact Finset.single_le_sum (fun o _ => abs_nonneg (g o)) (Finset.mem_univ o)
  have hsum := summable_cond_mul_sub hx hbound (f x)
  rw [hsum.hasSum_iff, laplacian_mulVec_apply, Fintype.sum_option,
    ← hsum.sum_add_tsum_compl (s := S), ← Finset.sum_coe_sort S, add_comm]
  congr 1
  · rw [wired_cond_some_none, hg, ← tsum_mul_right]
    exact tsum_congr fun y => by rw [hf y y.property]
  · simp only [wired_cond_some_some, hg]

/-- The effective resistance from `a ∈ S` to the merged vertex `none` in `N.wired S`. It is `0` if
`a ∉ S`, and also if the graph of `N.wired S` is disconnected, the junk value of
`TauCeti.ElectricalNetwork.effResistance`. -/
noncomputable def wiredResistance (S : Finset V) (a : V) : ℝ := by
  classical
  exact if ha : a ∈ S then (N.wired S).effResistance (some ⟨a, ha⟩) none else 0

/-- The resistance to infinity `R(a ↔ ∞) ∈ [0, ∞]`: the supremum of the wired resistances over
all finite sets of vertices. This is the intended quantity only for a network with finite weights,
such as a locally finite one: otherwise `wired` drops the edge from `x` to `none` when the
conductances at `x` are not summable, since the `tsum` then takes its junk value `0`. On a finite or
disconnected network it is also a junk value. -/
noncomputable def resistanceToInfty (a : V) : ℝ≥0∞ :=
  ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a)

/-- For `a ∈ S`, `wiredResistance` is the effective resistance in `N.wired S`. -/
theorem wiredResistance_of_mem [DecidableEq V] {S : Finset V} {a : V} (ha : a ∈ S) :
    N.wiredResistance S a = (N.wired S).effResistance (some ⟨a, ha⟩) none := by
  simp only [wiredResistance, ha, ↓reduceDIte]
  -- `wiredResistance` uses `Classical.decEq V`; `congr!` matches the caller's instance.
  congr!

/-- `wiredResistance` vanishes when `a ∉ S`. -/
@[simp]
theorem wiredResistance_of_notMem {S : Finset V} {a : V} (ha : a ∉ S) :
    N.wiredResistance S a = 0 := by
  simp [wiredResistance, ha]

/-- Wired resistance is nonnegative. -/
theorem wiredResistance_nonneg (S : Finset V) (a : V) : 0 ≤ N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · exact N.wiredResistance_of_mem ha ▸ (N.wired S).effResistance_nonneg _ _
  · simp [ha]

/-- Unfolding lemma for `resistanceToInfty`. -/
theorem resistanceToInfty_def (a : V) :
    N.resistanceToInfty a = ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a) := (rfl)

/-- Each wired resistance is a lower bound for the resistance to infinity. -/
theorem ofReal_wiredResistance_le_resistanceToInfty (S : Finset V) (a : V) :
    ENNReal.ofReal (N.wiredResistance S a) ≤ N.resistanceToInfty a :=
  le_iSup (fun S : Finset V => ENNReal.ofReal (N.wiredResistance S a)) S

/-- `resistanceToInfty a ≤ r` iff every wired resistance is at most `r`. -/
theorem resistanceToInfty_le_iff {a : V} {r : ℝ≥0∞} :
    N.resistanceToInfty a ≤ r ↔ ∀ S : Finset V, ENNReal.ofReal (N.wiredResistance S a) ≤ r :=
  iSup_le_iff

end TauCeti.ElectricalNetwork
