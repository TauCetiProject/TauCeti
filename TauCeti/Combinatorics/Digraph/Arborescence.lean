/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.Quiver.Reachable
import TauCeti.Dynamics.ForwardOrbit

/-!
# Spanning arborescences and the arborescence sum

A spanning arborescence of a finite vertex type `V` converging to a root `r` is recorded by its
parent function `p : V → V`: the root is fixed, and every vertex reaches the root under
iteration of `p`. Each vertex `v ≠ r` then has exactly one arc `v → p v`, and following these
arcs from any vertex leads to `r`. For a weight function `w : V → V → R` on ordered pairs of
vertices, the weight of an arborescence is the product of the weights `w v (p v)` of its arcs,
and the arborescence sum at `r` is the sum of these weights over all arborescences converging to
`r`. With all weights `1` in `ℕ` it is the number of arborescences converging to `r`; an arc of
weight `0` makes its arborescence contribute nothing. This sum is the right-hand side of the
directed matrix-tree theorem.

## Main definitions

* `TauCeti.IsArborescence r p`: the parent function `p` is a spanning arborescence converging
  to `r`.
* `TauCeti.arborescenceSum w r`: the sum over the arborescences `p` converging to `r` of
  `∏ v ∈ univ.erase r, w v (p v)`.

## Main results

* `TauCeti.IsArborescence.apply_eq_self_iff`: the root is the only fixed point of an
  arborescence, so a loop is never one of its arcs.
* `TauCeti.isArborescence_of_forall_lt`: a parent function fixing the root and strictly
  decreasing a natural-valued height at every other vertex is an arborescence.
* `TauCeti.IsArborescence.update_update`: the root of an arborescence can be moved to any vertex
  `r'`, by letting `r'` be the parent of the old root.
* `TauCeti.isArborescence_update_iff`: redirecting `r` to itself turns `f : V → V` into an
  arborescence converging to `r` exactly when every vertex reaches `r` under iteration of `f`.
* `TauCeti.exists_isArborescence_of_reflTransGen`: if every vertex reaches the root along a
  relation, a parent function can be chosen along that relation to form an arborescence.
* `TauCeti.IsArborescence.reflTransGen`: conversely, if every arc of an arborescence lies in a
  relation, every vertex reaches the root along that relation.
* `TauCeti.arborescenceSum_nonneg`: nonnegative off-diagonal weights have a nonnegative
  arborescence sum.
* `TauCeti.arborescenceSum_pos_of_reflTransGen`: nonnegative off-diagonal weights have a
  positive arborescence sum whenever every vertex reaches the root along positive arcs.
* `TauCeti.arborescenceSum_pos_iff`: for such weights this condition is also necessary.
* `TauCeti.bijOn_bind_isArborescence_none`: parent functions `p : V → Option V`, with `none` as
  the parent of a root, correspond to the arborescences on `Option V` converging to `none`.
* `TauCeti.IsArborescence.iterate_card_sub_one`: `Fintype.card V - 1` iterations of `p` take
  every vertex to the root.
* `TauCeti.isArborescence_iff_iterate_card_sub_one`: the converse, which makes
  `IsArborescence r` decidable.
* `TauCeti.card_sigma_isArborescence`: weighting by arrow multiplicities counts arborescences
  with a choice of one arrow to the parent at each nonroot vertex.
* `TauCeti.map_arborescenceSum`: a ring homomorphism maps the arborescence sum of `w` to the
  arborescence sum of the image weights; `TauCeti.natCast_arborescenceSum` is the case of the cast
  from `ℕ`.
* `TauCeti.arborescenceSum_eq_prod_of_forall_iterate_eq`,
  `TauCeti.arborescenceSum_eq_zero_of_not_forall_iterate_eq`: if every vertex `v` has at most
  one outgoing non-loop arc of nonzero weight, to `f v` (loops never enter an arborescence), the
  arborescence sum at `r` is the weight of the arborescence `update f r r` when every vertex
  reaches `r` under iteration of `f`, and `0` otherwise.
* `TauCeti.arborescenceSum_of_forall_eq_const`: if the star at `r` is the only arborescence
  converging to `r`, the arborescence sum at `r` is `∏ v ∈ univ.erase r, w v r`.
* `TauCeti.arborescenceSum_of_subsingleton`: on one vertex the arborescence sum is `1`.
* `TauCeti.arborescenceSum_of_univ_eq_pair`: on two vertices the arborescence sum at one vertex
  is the weight of the arc from the other vertex to it.
* `TauCeti.arborescenceSum_fin_two_zero`, `TauCeti.arborescenceSum_fin_two_one`: the two-vertex
  case on `Fin 2`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, p. 191 (oriented subtrees with root `r`).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §4.1 (positive rooted tree weights).
-/

public section

open Finset Function

namespace TauCeti

section IsArborescence

variable {V : Type*} {r : V} {p : V → V}

/-- The parent function `p : V → V` is a spanning arborescence converging to the root `r`: the
root is fixed, and every vertex reaches the root under iteration of `p`. -/
def IsArborescence (r : V) (p : V → V) : Prop :=
  p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r

/-- The definition of an arborescence. -/
theorem isArborescence_def :
    IsArborescence r p ↔ p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r :=
  Iff.rfl

/-- An arborescence fixes its root. -/
theorem IsArborescence.apply_root (h : IsArborescence r p) : p r = r :=
  h.1

/-- In an arborescence every vertex reaches the root under iteration of the parent function. -/
theorem IsArborescence.exists_iterate_eq (h : IsArborescence r p) (v : V) :
    ∃ k : ℕ, p^[k] v = r :=
  h.2 v

/-- The constant function with value `r` is an arborescence converging to `r`: the star with
centre `r`. -/
@[simp]
theorem isArborescence_const (r : V) : IsArborescence r fun _ ↦ r :=
  ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩

/-- The root is the only fixed point of an arborescence: `p v ≠ v` for every `v ≠ r`, so a
loop is never an arc of an arborescence. -/
theorem IsArborescence.apply_eq_self_iff (h : IsArborescence r p) {v : V} :
    p v = v ↔ v = r := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h.apply_root⟩
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  rwa [iterate_fixed hv] at hk

/-- Every arc `v → p v` of an arborescence with `v ≠ r` joins two distinct vertices. -/
theorem IsArborescence.ne_apply (h : IsArborescence r p) {v : V} (hv : v ≠ r) : v ≠ p v :=
  fun hvp ↦ hv (h.apply_eq_self_iff.1 hvp.symm)

/-- No nonroot vertex of an arborescence returns to itself after two parent steps. -/
theorem IsArborescence.apply_apply_ne (hp : IsArborescence r p) {v : V} (hv : v ≠ r) :
    p (p v) ≠ v := by
  intro heq
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  have hpr : p v ≠ r := fun h ↦ hv (by rw [← heq, h, hp.apply_root])
  have hlt := hd v hv
  have hlt' := hd (p v) hpr
  rw [heq] at hlt'
  omega

/-- A parent function that fixes `r` and strictly decreases a natural-valued height `d` at every
other vertex is an arborescence converging to `r`: iterating `p` from any vertex reaches `r`. -/
theorem isArborescence_of_forall_lt {d : V → ℕ} (hr : p r = r)
    (hd : ∀ v, v ≠ r → d (p v) < d v) : IsArborescence r p := by
  refine ⟨hr, fun v ↦ ?_⟩
  induction hn : d v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = r
    · exact ⟨0, hv⟩
    · obtain ⟨k, hk⟩ := ih (d (p v)) (hn ▸ hd v hv) (p v) rfl
      exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩

/-- **Moving the root of an arborescence.** From an arborescence converging to `r`, letting `r'` be
the parent of `r` and fixing `r'` gives an arborescence converging to `r'`. Every other vertex keeps
its parent. -/
theorem IsArborescence.update_update [DecidableEq V] (hp : IsArborescence r p) (r' : V) :
    IsArborescence r' (update (update p r r') r' r') := by
  refine ⟨update_self .., fun v ↦ ?_⟩
  obtain ⟨k, hk⟩ := hp.exists_iterate_eq v
  induction k generalizing v with
  | zero =>
    obtain rfl : v = r := hk
    refine ⟨1, ?_⟩
    rcases eq_or_ne v r' with rfl | hv <;> simp [*]
  | succ k ih =>
    rcases eq_or_ne v r' with rfl | hv'
    · exact ⟨0, rfl⟩
    rcases eq_or_ne v r with rfl | hv
    · exact ⟨1, by simp [hv']⟩
    obtain ⟨m, hm⟩ := ih (p v) (by rwa [← iterate_succ_apply])
    exact ⟨m + 1, by simpa [iterate_succ_apply, hv, hv'] using hm⟩

/-- If every arc `v → p v` of an arborescence converging to `r` lies in a relation `s`, then
every vertex reaches `r` along `s`. -/
theorem IsArborescence.reflTransGen {s : V → V → Prop} (h : IsArborescence r p)
    (hs : ∀ v, v ≠ r → s v (p v)) (v : V) : Relation.ReflTransGen s v r := by
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  induction k generalizing v with
  | zero => exact hk ▸ .refl
  | succ k ih =>
    by_cases hv : v = r
    · exact hv ▸ .refl
    · exact .head (hs v hv) (ih (p v) (by rwa [← iterate_succ_apply]))

/-- If every vertex reaches `r` along a relation, one can choose a parent along that relation
at every other vertex so that the resulting parent function is an arborescence. -/
theorem exists_isArborescence_of_reflTransGen {s : V → V → Prop}
    (h : ∀ v, Relation.ReflTransGen s v r) :
    ∃ p, IsArborescence r p ∧ ∀ v, v ≠ r → s v (p v) := by
  classical
  -- Reverse the arrows so that Mathlib's shortest paths start at the root.
  let : _root_.Quiver V := ⟨fun u v ↦ PLift (s v u)⟩
  let : _root_.Quiver.RootedConnected r := ⟨fun v ↦ by
    apply _root_.Quiver.reachable_iff_reflTransGen.2
    exact Relation.ReflTransGen.mono (fun _ _ huv ↦ ⟨⟨huv⟩⟩) _ _
      (Relation.reflTransGen_swap.2 (h v))⟩
  let d (v : V) := (_root_.Quiver.shortestPath r v).length
  have step (v : V) (hv : v ≠ r) : ∃ u, s v u ∧ d u < d v := by
    cases hp : _root_.Quiver.shortestPath r v with
    | nil => exact (hv rfl).elim
    | @cons u v q e =>
      exact ⟨u, e.down, (_root_.Quiver.shortest_path_spec r q).trans_lt (by simp [d, hp])⟩
  let p (v : V) := if hv : v = r then r else (step v hv).choose
  have hp (v : V) (hv : v ≠ r) : s v (p v) ∧ d (p v) < d v := by
    simpa only [p, dite_eq_right hv] using (step v hv).choose_spec
  exact ⟨p, isArborescence_of_forall_lt (by simp [p]) fun v hv ↦ (hp v hv).2,
    fun v hv ↦ (hp v hv).1⟩

/-- Redirecting `r` to itself turns a function `f` into an arborescence converging to `r` exactly
when every vertex reaches `r` under iteration of `f`. The arcs of this arborescence are the arcs
`v → f v` with `v ≠ r`. -/
theorem isArborescence_update_iff [DecidableEq V] {f : V → V} :
    IsArborescence r (update f r r) ↔ ∀ v, ∃ k : ℕ, f^[k] v = r := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hv := h.reflTransGen (s := fun a b ↦ b = f a) (fun u hu ↦ update_of_ne hu ..) v
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rw [iterate_succ_apply, ← hab, hk]⟩
  · obtain ⟨d, hd⟩ := exists_height_of_forall_exists_iterate_eq h
    exact isArborescence_of_forall_lt (update_self ..) fun v hv ↦ by
      simpa only [update_of_ne hv] using hd v hv

/-! ### Parent functions `V → Option V`

A function `p : V → Option V` assigns to each vertex its parent, or `none` to a root. Its extension
`o ↦ o.bind p` to `Option V` fixes `none`, and it is an arborescence converging to `none` exactly
when following parents from any vertex ends at a root: then `p` is a rooted forest on `V`. -/

/-- An arborescence on `Option V` converging to `none` is the extension of its restriction to
`V`. -/
theorem IsArborescence.bind_comp_some {q : Option V → Option V} (hq : IsArborescence none q) :
    (fun o ↦ o.bind (q ∘ some)) = q := by
  funext o
  cases o <;> simp [hq.apply_root]

/-- The parent functions `p : V → Option V` whose extension to `Option V` converges to `none`
correspond to the arborescences on `Option V` converging to `none`. -/
theorem bijOn_bind_isArborescence_none :
    Set.BijOn (fun (p : V → Option V) (o : Option V) ↦ o.bind p)
      {p | IsArborescence none fun o : Option V ↦ o.bind p}
      {q | IsArborescence none q} := by
  refine ⟨fun _ hp ↦ hp, fun p _ q _ h ↦ funext fun v ↦ ?_, fun q hq ↦ ?_⟩
  · simpa only [Option.bind_some] using congrFun h (some v)
  · exact ⟨q ∘ some, by simpa only [Set.mem_ofPred_eq, hq.bind_comp_some] using hq,
      hq.bind_comp_some⟩

variable [Fintype V]

/-- In an arborescence on `n` vertices, `n - 1` iterations of the parent function take every
vertex to the root. -/
theorem IsArborescence.iterate_card_sub_one (h : IsArborescence r p) (v : V) :
    p^[Fintype.card V - 1] v = r := by
  obtain ⟨k, hk, hkr⟩ :=
    mem_forwardOrbit_iff_exists_lt_card.1 (mem_forwardOrbit.2 (h.exists_iterate_eq v))
  rw [Nat.card_eq_fintype_card] at hk
  rw [← Nat.sub_add_cancel (Nat.le_sub_one_of_lt hk), iterate_add_apply, hkr,
    iterate_fixed h.apply_root]

/-- A parent function is an arborescence converging to `r` exactly when it fixes `r` and
`Fintype.card V - 1` of its iterations take every vertex to `r`. -/
theorem isArborescence_iff_iterate_card_sub_one :
    IsArborescence r p ↔ p r = r ∧ ∀ v, p^[Fintype.card V - 1] v = r :=
  ⟨fun h ↦ ⟨h.apply_root, h.iterate_card_sub_one⟩, fun h ↦ ⟨h.1, fun v ↦ ⟨_, h.2 v⟩⟩⟩

/-- Being an arborescence converging to `r` is decidable. -/
instance [DecidableEq V] (r : V) : DecidablePred (IsArborescence r) := fun _ ↦
  decidable_of_iff _ isArborescence_iff_iterate_card_sub_one.symm

end IsArborescence

section arborescenceSum

variable {V : Type*} [Fintype V] [DecidableEq V] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The weighted arborescence sum at the root `r`: the sum, over all spanning arborescences `p`
converging to `r`, of the product of the weights `w v (p v)` of their arcs. -/
def arborescenceSum (w : V → V → R) (r : V) : R :=
  ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v)

/-- The definition of the arborescence sum. -/
theorem arborescenceSum_def (w : V → V → R) (r : V) :
    arborescenceSum w r = ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v) :=
  (rfl)

/-- For a multidigraph, the arborescence sum with weights given by arrow multiplicities
counts spanning arborescences with their actual arrows. Parallel arrows give distinct choices
at each vertex other than the root. -/
theorem card_sigma_isArborescence (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (r : V) :
    Fintype.card (Σ p : {p : V → V // IsArborescence r p}, ∀ x : {x // x ≠ r}, Q x (p.val x)) =
      arborescenceSum (fun u v ↦ Fintype.card (Q u v)) r := by
  simp [arborescenceSum_def, ← sum_subtype_eq_sum_filter,
    prod_subtype (univ.erase r) (p := (· ≠ r)) (by simp)]

/-- A ring homomorphism `f` maps the arborescence sum of `w` at `r` to the arborescence sum of
the weights `f (w u v)` at `r`. -/
theorem map_arborescenceSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (w : V → V → R) (r : V) :
    f (arborescenceSum w r) = arborescenceSum (fun u v ↦ f (w u v)) r := by
  simp [arborescenceSum, map_sum, map_prod]

/-- The arborescence sum of natural-number weights, cast to a commutative semiring, is the
arborescence sum of the cast weights. -/
@[simp, norm_cast]
theorem natCast_arborescenceSum (w : V → V → ℕ) (r : V) :
    ((arborescenceSum w r : ℕ) : R) = arborescenceSum (fun u v ↦ (w u v : R)) r :=
  map_arborescenceSum (Nat.castRingHom R) w r

/-- If the weights vanish on every arc `u → v` between distinct vertices except `u → f u`, every
arborescence other than `update f r r` has weight `0`. -/
private theorem prod_eq_zero_of_ne_update {f : V → V} {w : V → V → R}
    (hw : ∀ u v, u ≠ v → v ≠ f u → w u v = 0) {r : V} {p : V → V} (hp : IsArborescence r p)
    (hne : p ≠ update f r r) : ∏ v ∈ univ.erase r, w v (p v) = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
  have hvr : v ≠ r := by
    rintro rfl
    simp [hp.apply_root] at hv
  rw [update_of_ne hvr] at hv
  exact prod_eq_zero (mem_erase.2 ⟨hvr, mem_univ v⟩) (hw v (p v) (hp.ne_apply hvr) hv)

/-- **Functional digraphs.** Suppose that the weights vanish on every arc `u → v` between distinct
vertices except `u → f u`, so that every vertex has at most one outgoing non-loop arc of nonzero
weight (loops never enter an arborescence). If every vertex reaches `r` under iteration of `f`, the
arborescence sum at `r` is the weight of the single arborescence `update f r r`: the product of the
weights `w v (f v)` over `v ≠ r`. -/
theorem arborescenceSum_eq_prod_of_forall_iterate_eq {f : V → V} {w : V → V → R}
    (hw : ∀ u v, u ≠ v → v ≠ f u → w u v = 0) {r : V} (hf : ∀ v, ∃ k : ℕ, f^[k] v = r) :
    arborescenceSum w r = ∏ v ∈ univ.erase r, w v (f v) := by
  rw [arborescenceSum_def, sum_eq_single_of_mem (update f r r)
    (mem_filter.2 ⟨mem_univ _, isArborescence_update_iff.2 hf⟩)
    fun p hp hne ↦ prod_eq_zero_of_ne_update hw (mem_filter.1 hp).2 hne]
  exact prod_congr rfl fun v hv ↦ by rw [update_of_ne (ne_of_mem_erase hv)]

/-- Suppose that the weights vanish on every arc `u → v` between distinct vertices except
`u → f u`. If some vertex never reaches `r` under iteration of `f`, the arborescence sum at `r`
is `0`. -/
theorem arborescenceSum_eq_zero_of_not_forall_iterate_eq {f : V → V} {w : V → V → R}
    (hw : ∀ u v, u ≠ v → v ≠ f u → w u v = 0) {r : V} (hf : ¬ ∀ v, ∃ k : ℕ, f^[k] v = r) :
    arborescenceSum w r = 0 := by
  refine sum_eq_zero fun p hp ↦ prod_eq_zero_of_ne_update hw (mem_filter.1 hp).2 ?_
  rintro rfl
  exact hf (isArborescence_update_iff.1 (mem_filter.1 hp).2)

/-- If the constant function with value `r` is the only arborescence converging to `r`, then the
arborescence sum at `r` is the product of the weights `w v r` over the vertices `v ≠ r`. -/
theorem arborescenceSum_of_forall_eq_const (w : V → V → R) {r : V}
    (h : ∀ p, IsArborescence r p → p = fun _ ↦ r) :
    arborescenceSum w r = ∏ v ∈ univ.erase r, w v r := by
  have hfilter : univ.filter (IsArborescence r) = {fun _ ↦ r} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h p, fun hp ↦ hp ▸ isArborescence_const r⟩
  simp [arborescenceSum, hfilter]

/-- On a vertex type with at most one vertex, the arborescence sum is `1`. -/
@[simp]
theorem arborescenceSum_of_subsingleton [Subsingleton V] (w : V → V → R) (r : V) :
    arborescenceSum w r = 1 := by
  rw [arborescenceSum_of_forall_eq_const w fun _ _ ↦ Subsingleton.elim _ _]
  have herase : univ.erase r = ∅ := by
    ext v
    simp [Subsingleton.elim v r]
  simp [herase]

/-- On two vertices `r` and `v`, the arborescence sum at `r` is the weight of the arc from `v`
to `r`. -/
theorem arborescenceSum_of_univ_eq_pair (w : V → V → R) {r v : V} (hvr : v ≠ r)
    (huniv : (univ : Finset V) = {r, v}) :
    arborescenceSum w r = w v r := by
  have hmem (u : V) : u = r ∨ u = v := by
    simpa [huniv] using mem_univ u
  rw [arborescenceSum_of_forall_eq_const w fun p hp ↦ funext fun u ↦ ?_]
  · rw [huniv, erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hvr.symm),
      prod_singleton]
  rcases hmem u with rfl | rfl
  · exact hp.apply_root
  · exact (hmem (p u)).resolve_right (hp.ne_apply hvr).symm

/-- On `Fin 2` the arborescence sum at `0` is the weight of the arc from `1` to `0`. -/
theorem arborescenceSum_fin_two_zero (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 0 = w 1 0 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

/-- On `Fin 2` the arborescence sum at `1` is the weight of the arc from `0` to `1`. -/
theorem arborescenceSum_fin_two_one (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 1 = w 0 1 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

section Order

variable [PartialOrder R] {w : V → V → R}

/-- For weights that are nonnegative off the diagonal, the weight of an arborescence is
nonnegative, since none of its arcs is a loop. -/
private theorem prod_nonneg_of_isArborescence [IsOrderedRing R]
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v) {r : V} {p : V → V} (hp : IsArborescence r p) :
    0 ≤ ∏ v ∈ univ.erase r, w v (p v) :=
  prod_nonneg fun v hv ↦ hw v (p v) (hp.ne_apply (ne_of_mem_erase hv))

/-- Nonnegative off-diagonal weights have a nonnegative arborescence sum. Loop weights are
unrestricted, since a loop is never an arc of an arborescence. -/
theorem arborescenceSum_nonneg [IsOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v) (r : V) :
    0 ≤ arborescenceSum w r := by
  rw [arborescenceSum_def]
  exact sum_nonneg fun _ hp ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hp).2

/-- Nonnegative off-diagonal weights have a positive arborescence sum at `r` if every vertex
can reach `r` along arcs of positive weight. Loop weights are unrestricted. -/
theorem arborescenceSum_pos_of_reflTransGen [IsStrictOrderedRing R] {r : V}
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hr : ∀ v, Relation.ReflTransGen (fun u v ↦ 0 < w u v) v r) :
    0 < arborescenceSum w r := by
  obtain ⟨p, hp, hpos⟩ := exists_isArborescence_of_reflTransGen hr
  rw [arborescenceSum_def]
  exact sum_pos' (fun _ hq ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hq).2)
    ⟨p, by simp [hp], prod_pos fun v hv ↦ hpos v (ne_of_mem_erase hv)⟩

/-- For weights that are nonnegative off the diagonal, the arborescence sum at `r` is positive
exactly when every vertex reaches `r` along arcs of positive weight. -/
theorem arborescenceSum_pos_iff [IsStrictOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v)
    {r : V} : 0 < arborescenceSum w r ↔ ∀ v, Relation.ReflTransGen (fun a b ↦ 0 < w a b) v r := by
  refine ⟨fun h ↦ ?_, arborescenceSum_pos_of_reflTransGen hw⟩
  rw [arborescenceSum_def] at h
  -- Some arborescence has nonzero weight, so all its arcs have positive weight.
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have hp := (mem_filter.1 hp).2
  exact hp.reflTransGen fun v hv ↦ (hw v (p v) (hp.ne_apply hv)).lt_of_ne fun h0 ↦
    hne (prod_eq_zero (mem_erase.2 ⟨hv, mem_univ v⟩) h0.symm)

end Order

end arborescenceSum

end TauCeti
