/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Criteria for multiple transitivity

This file collects criteria for an action to be multiply transitive, the elementwise form of
triple transitivity, and consequences of double transitivity for the translates of a set, for the
number of elements of a point stabilizer that carry a point into a set, and for the point
stabilizers of a normal subgroup.

The full permutation group of a type is `n`-pretransitive for every `n`
(`Equiv.Perm.isMultiplyPretransitive`). Hence so is every action whose permutation representation
`MulAction.toPermHom G α : G →* Equiv.Perm α` is surjective, that is, every action inducing all
permutations of `α`. For a Galois group acting on the embeddings of a field, this is the condition
that the Galois group is the full symmetric group on the embeddings.

A transitive action is doubly transitive as soon as the stabilizer of one point is transitive on
the other points. On `p + 1` points, `p` prime, a single element suffices: if it moves a point
that its `p`-th power fixes, then the orbit of that point under its powers has `p` points, which
are all the points but one. The remaining point is fixed, and its stabilizer is transitive on the
other points.

An action is `3`-pretransitive exactly when it carries any three distinct points to any three
distinct points, as Mathlib's `MulAction.is_two_pretransitive_iff` says for two points.

More generally, for `k` at most the number of points, an action is `k`-pretransitive exactly when,
for every `j < k`, the elements fixing `j` given distinct points act transitively on the remaining
points: an element carrying `j` points to `j` points is extended to one more point by an element
fixing the image points. With Mathlib's recognition of the alternating group, an action on a
finite type `α` induces all even permutations of `α` exactly when it is
`(Nat.card α - 2)`-pretransitive.

Let `G` act doubly transitively on `Ω`, let `N` be a normal subgroup of `G` and `a` a point. The
elements of `N` fixing `a` form a normal subgroup of the stabilizer of `a` in `G`, which is
transitive on the points other than `a`. So the orbits of the stabilizer of `a` in `N` on these
points are blocks of a transitive action, and their size divides the number `Nat.card Ω - 1` of
these points. It also divides the order of the stabilizer of `a` in `N`. If these two numbers are
coprime, the orbits are points, and the stabilizer of `a` in `N` fixes every point.

## Main results

* `MulAction.isMultiplyPretransitive_of_surjective_toPermHom`: an action inducing every
  permutation is `n`-pretransitive for every `n`.
* `MulAction.is_three_pretransitive_iff`: an action is `3`-pretransitive if and only if it moves
  any three distinct points to any three distinct points.
* `MulAction.exists_mem_smul_set_and_mem_smul_set`: in a `2`-pretransitive action, any two points
  lie in a common translate of any set with at least two points.
* `MulAction.card_filter_stabilizer_smul_mem_mul_natCard_sub_one`: in a `2`-pretransitive action,
  the elements fixing `a` that carry another point `x` into `t` form the fraction
  `#(t \ {a}) / (Nat.card α - 1)` of the stabilizer of `a`.
* `Subgroup.smul_eq_self_of_normal_of_coprime_natCard_stabilizer`: in a `2`-pretransitive action,
  if the order of the stabilizer of a point `a` in a normal subgroup is coprime to
  `Nat.card Ω - 1`, then an element of that subgroup fixing `a` fixes every point.
* `MulAction.isMultiplyPretransitive_iff_forall_isPretransitive_ofFixingSubgroup`: for `k` at
  most the cardinality of `α`, an action is `k`-pretransitive if and only if, for each `j < k`,
  the fixator of any `j` distinct points is transitive on the remaining points.
* `MulAction.isMultiplyPretransitive_succ_iff_of_stabilizer`: if `G` acts on `α` as the stabilizer
  of a point in a transitive action acts on the other points, then the larger action is
  `(k + 1)`-pretransitive if and only if the action of `G` is `k`-pretransitive.
* `MulAction.alternatingGroup_le_range_toPermHom_iff`: on a finite type `α`, an action induces all
  even permutations if and only if it is `(Nat.card α - 2)`-pretransitive.
* `TauCeti.is_two_pretransitive_of_card_eq_succ_of_smul_ne`: a transitive action on `p + 1`
  points, `p` prime, is doubly transitive if some element `a` moves a point that `a ^ p` fixes.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 9.1, for double
  transitivity through a point stabilizer.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, proof of Theorem 7.2E, for the orbits of the point stabilizers of a normal subgroup.
-/

public section

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

/-- An action inducing every permutation of `α` is `n`-pretransitive for every `n`. -/
theorem isMultiplyPretransitive_of_surjective_toPermHom
    (h : Function.Surjective (toPermHom G α)) (n : ℕ) : IsMultiplyPretransitive G α n := by
  rw [isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
  obtain ⟨g, rfl⟩ := h π
  exact ⟨g, Function.Embedding.ext fun i ↦ by
    simpa [smul_apply] using DFunLike.congr_fun hπ i⟩

/-- An action is `3`-pretransitive if and only if it can move any three distinct elements to any
three distinct elements. -/
@[to_additive /-- An additive action is `3`-pretransitive if and only if it can move any three
distinct elements to any three distinct elements. -/]
theorem is_three_pretransitive_iff :
    IsMultiplyPretransitive G α 3 ↔
      ∀ {a b c a' b' c' : α}, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
        ∃ g : G, g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  refine ⟨fun _ a b c a' b' c' hab hac hbc hab' hac' hbc' ↦ ?_, fun H ↦ ⟨fun x y ↦ ?_⟩⟩
  · -- The two triples as embeddings of `Fin 3`; injectivity is checked index by index.
    let x : Fin 3 ↪ α := ⟨![a, b, c], by
      simp [Function.Injective, Fin.forall_fin_succ, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]⟩
    let y : Fin 3 ↪ α := ⟨![a', b', c'], by
      simp [Function.Injective, Fin.forall_fin_succ, hab', hac', hbc', hab'.symm, hac'.symm,
        hbc'.symm]⟩
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨g, DFunLike.congr_fun hg 0, DFunLike.congr_fun hg 1, DFunLike.congr_fun hg 2⟩
  · obtain ⟨g, h0, h1, h2⟩ := H (x.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (x.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (x.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (y.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (y.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (y.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    refine ⟨g, Function.Embedding.ext fun i ↦ ?_⟩
    fin_cases i
    exacts [h0, h1, h2]

open scoped Pointwise in
/-- In a `2`-pretransitive action, any two points lie in a common translate of any set with at
least two points. -/
@[to_additive /-- In a `2`-pretransitive additive action, any two points lie in a common translate
of any set with at least two points. -/]
theorem exists_mem_smul_set_and_mem_smul_set [IsMultiplyPretransitive G α 2] {s : Set α}
    (hs : s.Nontrivial) (x y : α) : ∃ g : G, x ∈ g • s ∧ y ∈ g • s := by
  obtain ⟨b, hb, c, hc, hbc⟩ := hs
  obtain rfl | hxy := eq_or_ne x y
  · have := isPretransitive_of_is_two_pretransitive (G := G) (α := α)
    obtain ⟨g, rfl⟩ := exists_smul_eq G b x
    exact ⟨g, Set.smul_mem_smul_set hb, Set.smul_mem_smul_set hb⟩
  · obtain ⟨g, rfl, rfl⟩ := is_two_pretransitive_iff.mp ‹_› hbc hxy
    exact ⟨g, Set.smul_mem_smul_set hb, Set.smul_mem_smul_set hc⟩

open Finset in
/-- **Counting lemma for doubly transitive actions.** In a doubly transitive action of `G` on a
finite type `α`, let `x` be a point other than `a`. The elements fixing `a` spread `x` evenly over
the points other than `a`, so for a finite set `t` those carrying `x` into `t` form the fraction
`#(t \ {a}) / (|α| - 1)` of the stabilizer of `a`. -/
theorem card_filter_stabilizer_smul_mem_mul_natCard_sub_one [IsMultiplyPretransitive G α 2]
    [Finite α] [DecidableEq α] {a x : α} [Fintype (stabilizer G a)] (hx : x ≠ a) (t : Finset α) :
    #{g : stabilizer G a | g • x ∈ t} * (Nat.card α - 1) =
      #(t.erase a) * Fintype.card (stabilizer G a) := by
  classical
  have : IsPretransitive G α := isPretransitive_of_is_two_pretransitive
  have : IsPretransitive (stabilizer G a) (SubMulAction.ofStabilizer G a) :=
    is_one_pretransitive_iff.mp (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp ‹_›)
  have hcount := TauCeti.card_filter_smul_mem_mul_natCard (G := stabilizer G a)
    (⟨x, (SubMulAction.mem_ofStabilizer_iff G a).mpr hx⟩ : SubMulAction.ofStabilizer G a)
    (t.subtype (· ∈ SubMulAction.ofStabilizer G a))
  rw [SubMulAction.nat_card_ofStabilizer_eq, card_subtype] at hcount
  simpa [SubMulAction.mem_ofStabilizer_iff, filter_ne'] using hcount

/-- **Multiple transitivity through tuple fixators.** For `k` at most the cardinality of `α`, an
action is `k`-pretransitive exactly when, for every `j < k` and every tuple `x` of `j` distinct
points, the elements fixing the points of `x` act transitively on the remaining points.

For `k` above the cardinality of `α`, every action is `k`-pretransitive, for want of `k` distinct
points, while the right-hand side still asks for transitivity; hence the bound. -/
@[to_additive /-- **Multiple transitivity through tuple fixators.** For `k` at most the
cardinality of `α`, an additive action is `k`-pretransitive exactly when, for every `j < k` and
every tuple `x` of `j` distinct points, the elements fixing the points of `x` act transitively on
the remaining points. -/]
theorem isMultiplyPretransitive_iff_forall_isPretransitive_ofFixingSubgroup {k : ℕ}
    (hk : (k : ℕ∞) ≤ ENat.card α) :
    IsMultiplyPretransitive G α k ↔ ∀ j < k, ∀ x : Fin j ↪ α,
      IsPretransitive (fixingSubgroup G (Set.range x))
        (SubMulAction.ofFixingSubgroup G (Set.range x)) := by
  refine ⟨fun _ j hj x ↦ ?_, fun H ↦ ?_⟩
  · -- The fixator of the `j` points of `x` is `(k - j)`-pretransitive on the other points.
    have hx : (Set.range x).ncard + 1 ≤ k := by
      rw [Set.ncard_range_of_injective x.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hj
    exact is_one_pretransitive_iff.mp
      (SubMulAction.ofFixingSubgroup.isMultiplyPretransitive' (G := G) (Set.range x) hx hk)
  -- Extend a transporting element one point at a time, by an element fixing the points so far.
  suffices ∀ m ≤ k, ∀ y z : Fin m ↪ α, ∃ g : G, g • y = z from
    isMultiplyPretransitive_iff.mpr (this k le_rfl)
  intro m
  induction m with
  | zero => exact fun _ y z ↦ ⟨1, Function.Embedding.ext fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hm y z
    set z' := Fin.castSuccEmb.trans z
    obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hm) (Fin.castSuccEmb.trans y) z'
    have hg' (i : Fin m) : g • y i.castSucc = z i.castSucc := DFunLike.congr_fun hg i
    have ha : g • y (Fin.last m) ∈ SubMulAction.ofFixingSubgroup G (Set.range z') := by
      rintro ⟨i, hi⟩
      rw [Function.Embedding.trans_apply, Fin.coe_castSuccEmb, ← hg', smul_left_cancel_iff] at hi
      exact (Fin.castSucc_lt_last i).ne (y.injective hi)
    have hb : z (Fin.last m) ∈ SubMulAction.ofFixingSubgroup G (Set.range z') := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (z.injective hi)
    obtain ⟨h, hh⟩ := (H m hm z').exists_smul_eq ⟨_, ha⟩ ⟨_, hb⟩
    refine ⟨h * g, Function.Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, mul_smul]
    induction i using Fin.lastCases with
    | last => simpa [Subgroup.smul_def] using congrArg Subtype.val hh
    | cast i =>
      rw [hg']
      exact (mem_fixingSubgroup_iff G).mp h.property _ ⟨i, rfl⟩

/-- **Alternating recognition for an action.** A group acting on a finite type `α` induces at least
the even permutations of `α` exactly when its action is `(Nat.card α - 2)`-pretransitive. -/
theorem alternatingGroup_le_range_toPermHom_iff [Fintype α] [DecidableEq α] :
    alternatingGroup α ≤ (toPermHom G α).range ↔
      IsMultiplyPretransitive G α (Nat.card α - 2) := by
  -- The group and its image in the permutations of `α` have the same orbits on tuples.
  rw [← isMultiplyPretransitive_range_toPermHom_iff]
  refine ⟨fun h ↦ ?_, IsMultiplyPretransitive.alternatingGroup_le α _⟩
  -- A subgroup containing the alternating group inherits its `(Nat.card α - 2)`-transitivity.
  have := alternatingGroup.isMultiplyPretransitive α
  exact IsPretransitive.of_embedding
    (f := (⟨id, fun _ _ ↦ rfl⟩ : α →ₑ[Subgroup.inclusion h] α)) Function.surjective_id

/-- Let `H` act transitively on `β`, and let `f` be an equivariant bijection from an action of `G`
to the action of the stabilizer of a point `x` on the points other than `x`, along a surjection
from `G` to the stabilizer. Then `H` is `(k + 1)`-pretransitive on `β` if and only if `G` is
`k`-pretransitive on `α`. -/
theorem isMultiplyPretransitive_succ_iff_of_stabilizer {H β : Type*} [Group H] [MulAction H β]
    [IsPretransitive H β] {x : β} {σ : G → stabilizer H x}
    {f : α →ₑ[σ] SubMulAction.ofStabilizer H x} (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) {k : ℕ} :
    IsMultiplyPretransitive H β (k + 1) ↔ IsMultiplyPretransitive G α k :=
  SubMulAction.ofStabilizer.isMultiplyPretransitive.trans
    (IsPretransitive.of_embedding_congr hσ hf).symm

end MulAction

namespace Subgroup

open MulAction

/-- Let `G` act doubly transitively on `Ω`, let `N` be a normal subgroup of `G` and `a` a point,
and suppose that the order of the stabilizer of `a` in `N` is coprime to `Nat.card Ω - 1`. Then
an element of `N` fixing `a` fixes every point. Indeed, the orbits of the stabilizer of `a` in `N`
on the other points are permuted transitively by the stabilizer of `a` in `G`, so their common
size divides the number `Nat.card Ω - 1` of these points. -/
theorem smul_eq_self_of_normal_of_coprime_natCard_stabilizer {G Ω : Type*} [Group G]
    [MulAction G Ω] {N : Subgroup G} [N.Normal] [IsMultiplyPretransitive G Ω 2] {a : Ω}
    (h : (Nat.card (stabilizer N a)).Coprime (Nat.card Ω - 1)) {n : N} (hn : n • a = a) (w : Ω) :
    n • w = w := by
  obtain rfl | hw := eq_or_ne w a
  · exact hn
  have hwa : w ∈ SubMulAction.ofStabilizer G a := (SubMulAction.mem_ofStabilizer_iff G a).mpr hw
  -- The stabilizer of `a` in `G` is transitive on the other points, and the elements of `N` in it
  -- form a normal subgroup `K` of it. So the orbit of `w` under `K` is a block, and its size
  -- divides the number of points other than `a`.
  have := isPretransitive_of_is_two_pretransitive (G := G) (α := Ω)
  have : IsPretransitive (stabilizer G a) (SubMulAction.ofStabilizer G a) :=
    is_one_pretransitive_iff.mp (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp ‹_›)
  have hΩ : (orbit (N.subgroupOf (stabilizer G a))
      (⟨w, hwa⟩ : SubMulAction.ofStabilizer G a)).ncard ∣ Nat.card Ω - 1 := by
    rcases finite_or_infinite Ω with _ | _
    · rw [← SubMulAction.nat_card_ofStabilizer_eq G a]
      exact (IsBlock.orbit_of_normal _).ncard_dvd_card (nonempty_orbit _)
    · rw [Nat.card_eq_zero_of_infinite, Nat.zero_sub]
      exact dvd_zero _
  -- It also divides the order of `K`, which is the order of the stabilizer of `a` in `N`.
  have hK : (orbit (N.subgroupOf (stabilizer G a))
      (⟨w, hwa⟩ : SubMulAction.ofStabilizer G a)).ncard ∣ Nat.card (stabilizer N a) := by
    rw [← index_stabilizer, ← stabilizer_subgroupOf N a, card_subgroupOf_comm]
    exact index_dvd_card _
  -- So this orbit is a single point, and `n`, which is in `K`, fixes `w`.
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp ((h.coprime_dvd_left hK).eq_one_of_dvd hΩ)
  have hn' : (n : G) ∈ stabilizer G a := (smul_def n a).symm.trans hn
  have hk : (⟨⟨n, hn'⟩, mem_subgroupOf.mpr n.property⟩ : N.subgroupOf (stabilizer G a)) •
      (⟨w, hwa⟩ : SubMulAction.ofStabilizer G a) = ⟨w, hwa⟩ :=
    (Set.mem_singleton_iff.mp (hz.subset (mem_orbit _ _))).trans
      (Set.mem_singleton_iff.mp (hz.subset (mem_orbit_self _))).symm
  -- Read the equation `hk` in `Ω`: the element of `K` acts as `n` does.
  simpa [Subgroup.smul_def] using congrArg Subtype.val hk

end Subgroup

namespace TauCeti

open _root_.MulAction

/-- **Double transitivity in degree `p + 1`.** Let a group `G` act transitively on `p + 1` points,
`p` prime. If some element `a` of `G` moves a point `y` that `a ^ p` fixes, then the action of `G`
is doubly transitive.

For a group of permutations containing a cycle with a unique fixed point, of any length, see
`TauCeti.is_two_pretransitive_of_isCycle_mem_of_existsUnique_fixedPoint`. The present statement
is about an arbitrary action, which need not be faithful, and asks only for the period of one
moved point. -/
theorem is_two_pretransitive_of_card_eq_succ_of_smul_ne
    {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card X = p + 1)
    {a : G} {y : X} (hy : a ^ p • y = y) (hay : a • y ≠ y) :
    IsMultiplyPretransitive G X 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  -- The orbit of `y` under the powers of `a` has `p` points, so `a` fixes the remaining point `x`.
  set O := orbit (Subgroup.zpowers a) y
  have hO : O.ncard = p := by
    rw [← Nat.card_coe_set_eq, natCard_orbit_zpowers,
      Function.minimalPeriod_eq_prime (isPeriodicPt_smul_iff.mpr hy) hay]
  have hOc := Set.ncard_add_ncard_compl O
  obtain ⟨x, hxO⟩ := Set.nonempty_of_ncard_ne_zero (s := Oᶜ) (by omega)
  have haxO : a • x ∈ Oᶜ := fun h ↦ hxO <| by
    rw [← orbit_eq_iff, ← orbit_smul (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) x]
    exact orbit_eq_iff.mpr h
  have hx : a • x = x := (Set.ncard_le_one_iff).mp (by omega) haxO hxO
  have hax : a ∈ stabilizer G x := mem_stabilizer_iff.mpr hx
  have hyx : y ∈ SubMulAction.ofStabilizer G x :=
    (SubMulAction.mem_ofStabilizer_iff G x).mpr fun h ↦ hay (h ▸ hx)
  -- The element `a` of the stabilizer of `x` moves the point `y` of the complement of `x`, which
  -- has `p` points, and `a ^ p` fixes it: the stabilizer of `x` is transitive on this complement.
  have hY : Nat.card (SubMulAction.ofStabilizer G x) = p := by
    rw [SubMulAction.nat_card_ofStabilizer_eq, hcard, Nat.add_sub_cancel]
  have : IsPretransitive (stabilizer G x) (SubMulAction.ofStabilizer G x) :=
    isPretransitive_of_prime_natCard_of_smul_ne (hY ▸ hp) (g := ⟨a, hax⟩) (x := ⟨y, hyx⟩)
      (Subtype.ext (by
        rw [hY, SubMulAction.val_smul, subgroup_smul_def, Subgroup.coe_pow, hy]))
      fun h ↦ hay (by
        simpa only [SubMulAction.val_smul, subgroup_smul_def] using congrArg Subtype.val h)
  exact SubMulAction.ofStabilizer.isMultiplyPretransitive.mpr (is_one_pretransitive_iff.mpr this)

end TauCeti
