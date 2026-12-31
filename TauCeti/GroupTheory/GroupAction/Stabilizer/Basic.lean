/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Point stabilisers: their cardinality, and when they are normal

A homomorphism of acting groups compatible at a point restricts to a homomorphism of its
stabilizers. This restriction has the original kernel inside the source stabilizer, and is
surjective when the original homomorphism is. A subgroup inclusion restricts to an injective
map on point stabilizers, so the smaller stabilizer order divides the larger one. When a point
has a finite stabilizer, orbit–stabilizer makes the group, and each of its subgroups, finite
exactly when the orbit of that point is finite.

A count defined through a point stabiliser is useful only alongside the rules for moving it.
Three such rules are recorded here, all consequences of Mathlib machinery rather than new
mathematics, and all stated for `Nat.card` because that is the form a numerical invariant of
an orbit is wanted in. The first of them is what lets the count descend to the orbit space, so
that descent is recorded here as well, as the definition `cardStabilizerOnOrbit`.

*Along an orbit* the stabiliser order does not change: related points have conjugate
stabilisers, by `MulAction.stabilizerEquivStabilizerOfOrbitRel`.

*Along an equivariant injection* it does not change either: a map `α → β` carrying the action of
`G` to that of `H` along a group isomorphism `G ≃* H`, and separating the point from its
translates, identifies the stabilisers. So when the map is an equivalence, the equivalence of
orbit spaces it induces, `TauCeti.MulAction.orbitRelQuotientCongr`, preserves
`cardStabilizerOnOrbit`, and so does the splitting `TauCeti.MulAction.orbitRelQuotientSumEquiv` of
the orbit space of an action on a sum `α ⊕ β`. These are what move a weighted count of orbits from
one action to another.

*Along a surjection* it divides: if `f : G →* H` is onto and the two actions agree at the point
in question, then the `G`-order of that point's stabiliser is `Nat.card f.ker` times its
`H`-order. Taking `f` to be a quotient map gives the projective case, where the divisor is the
subgroup quotiented out.

Over a single point the stabiliser also counts the group elements carrying a base point into a
subset of its orbit: each target point is reached by exactly one coset of the stabiliser.

The stabilizer of a point for the action of a subgroup `H` is, inside the ambient group, the
intersection of `H` with the ambient stabilizer (`Subgroup.map_subtype_stabilizer`). For an action
of a subgroup `K` on another space, the stabilizer of a point, viewed in the ambient group, is all
of `K` exactly when `K` fixes the point (`Subgroup.map_subtype_stabilizer_eq_self_iff`).

A set is stabilized by a group element exactly when the element and its inverse both map the set
into itself; this is how stabilizers of sets are compared with monoids of maps preserving a set.

A subgroup `T` normalized by the stabilizer of a point `a` has a well-defined conjugate at each
point of the orbit of `a`: the conjugate `g T g⁻¹` depends only on `g • a`. This is how a family of
subgroups indexed by the points of a transitive action is built from one subgroup.

Finally, a transitive group action fixes no nonempty proper subset, so a group of prime order
acting transitively on a type has trivial setwise stabilisers on all nonempty proper subsets
(and in particular on all nonempty proper finite subsets): a stabiliser is a subgroup, so it is
trivial or everything, and a subset fixed by every element is empty or everything.

For a faithful transitive action, a point stabiliser is normal if and only if the action is free
(`MulAction.normal_stabilizer_iff_isCancelSMul`). More generally, along any group homomorphism
`ρ : G →* H` into an acting group, the pullback `(MulAction.stabilizer H i).comap ρ` equals the
kernel `ρ.ker` exactly when `ρ.range` has trivial stabiliser at `i`, and when `ρ.range` acts
faithfully and transitively, normality of that pullback is equivalent to freeness of `ρ.range`.

## Main results

* `TauCeti.finite_iff_finite_orbit_of_finite_stabilizer` and
  `Subgroup.finite_iff_finite_orbit_of_finite_stabilizer`: when a point has a finite stabilizer,
  the group, or any subgroup of it, is finite exactly when the orbit of that point is finite.
* `MulAction.stabilizerEquivTransporter`: if an element carries `x` to `y`, then the elements that
  do this form a torsor under the stabilizer of `x`.
* `MonoidHom.stabilizerMap`: restriction of a compatible homomorphism to point stabilizers,
  with `MonoidHom.stabilizerMap_injective`, `MonoidHom.stabilizerMap_surjective`, and
  `MonoidHom.ker_stabilizerMap` describing its injectivity, surjectivity, and kernel.
* `Subgroup.eq_top_of_stabilizer_le`: a subgroup that contains the stabilizer of a point and
  moves that point to every point of its orbit is the whole group.
* `MulAction.conj_smul_stabilizer`: pointwise conjugation of `stabilizer G a` by `g` equals
  `stabilizer G (g • a)`, with `MulAction.mem_normalizer_stabilizer_iff` and
  `MulAction.normalizer_stabilizer_eq_self_iff` characterizing the normalizer and self-normalizing
  property of `stabilizer G a` pointwise along the orbit of `a`.
* `MulAction.stabilizer_smul_eq_iff_mem_normalizer`: if the stabilizer of `a` is `K`, the
  stabilizer of `g • a` is `K` exactly when `g` normalizes `K`.
* `MulAction.stabilizer_mul_smul_eq`, `MulAction.stabilizer_inv_smul_eq`: having conjugate
  stabilizers, witnessed by a translate, is transitive and symmetric.
* `MulAction.exists_stabilizer_smul_lt_smul_iff`: whether a translate of `y` has a stabilizer
  strictly contained in that of `x` only depends on the orbit of `x`.
* `Subgroup.map_subtype_stabilizer_eq_self_iff`, `Subgroup.map_subtype_stabilizer_lt_self_iff`:
  for an action of a subgroup `K`, the stabilizer of a point is all of `K` exactly when `K` fixes
  the point, and a proper subgroup of `K` otherwise.
* `TauCeti.conj_smul_eq_conj_smul_of_smul_eq`: if the stabilizer of `a` normalizes `T`, then the
  conjugate `g T g⁻¹` depends only on `g • a`.
* `TauCeti.mem_stabilizer_set_iff_mapsTo`: an element stabilizes a set if and only if it and its
  inverse map the set into itself.
* `TauCeti.mem_stabilizer_set_units_iff`, `TauCeti.mem_iff_zpow_mul_mem`: a unit of a monoid
  stabilizes a set exactly when left multiplication by it preserves membership, and left
  multiplication by any element of a group with zero preserving a set implies the same for every
  integer power of it.
* `TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer`: two group elements carry `x₀` to the same
  point exactly when they differ on the right by an element of the stabilizer of `x₀`.
* `TauCeti.smul_left_inj_of_smul_eq_self_imp`,
  `TauCeti.op_smul_left_inj_of_op_smul_eq_self_imp`: pointwise orbit cancellation from
  trivial stabilizer at a point, for left and right (`Gᵐᵒᵖ`) actions.
* `TauCeti.smul_eq_self_imp_of_smul`,
  `TauCeti.op_smul_eq_self_imp_of_op_smul`: trivial stabilizer is preserved along an orbit, for
  left and right (`Gᵐᵒᵖ`) actions.
* `TauCeti.stabilizer_set_ne_top_of_isPretransitive`,
  `TauCeti.stabilizer_set_eq_bot_of_prime_card_of_isPretransitive`, and
  `TauCeti.stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive`: a transitive group fixes no
  nonempty proper subset, so a transitive group of prime order acts freely on the nonempty proper
  subsets (and finsets).
* `TauCeti.card_stabilizer_of_orbitRel`: the stabiliser order is an invariant of the orbit,
  with `TauCeti.card_stabilizer_smul` the translate-presented corollary.
* `TauCeti.cardStabilizerOnOrbit`: that order as a function on the orbit space, with
  `TauCeti.cardStabilizerOnOrbit_mk` its evaluation lemma, and
  `TauCeti.cardStabilizerOnOrbit_dvd_card`, `TauCeti.cardStabilizerOnOrbit_le_card`: it divides,
  and so for a finite group is at most, the order of the group.
* `TauCeti.nontrivialStabilizerOrders`: the multiset of stabiliser orders `> 1` over the orbits of
  an action, with `TauCeti.mem_nontrivialStabilizerOrders` its membership criterion, and its values
  for a pretransitive action (`TauCeti.nontrivialStabilizerOrders_of_isPretransitive`) and for a
  trivial acting group (`TauCeti.nontrivialStabilizerOrders_of_subsingleton`).
* `TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer`: the elements carrying a base point
  into a subset `S` of its orbit number `|S|` times the order of its stabiliser.
* `TauCeti.card_stabilizer_congr`: the stabiliser order is preserved by a map carrying one action
  to another along a group isomorphism, if it separates the point from its translates.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientCongr`: the orbit-space equivalence
  `TauCeti.MulAction.orbitRelQuotientCongr` induced by an equivariant equivalence preserves the
  stabiliser orders.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSMulEquiv`: so does its instance
  `TauCeti.MulAction.orbitRelQuotientSMulEquiv`, translation between the orbits of conjugate
  subgroups.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm`: the splitting
  `TauCeti.MulAction.orbitRelQuotientSumEquiv` of the orbit space of an action on `α ⊕ β`
  preserves the stabiliser orders.
* `MulAction.smul_eq_self_of_mem_sup_of_le_normalizer`: if `V'` normalizes `I` and `x` is fixed
  by `j⁻¹(I)` and by lifts of every element of `V'`, then `x` is fixed by `j⁻¹(I ⊔ V')`.
* `TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer`: the stabiliser order divides by
  `Nat.card f.ker` along a surjection `f`, with
  `TauCeti.card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` the quotient-map
  corollary and
  `TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map` its relative form, for a
  subgroup mapped into the quotient.
* `TauCeti.card_stabilizer_subgroupOf`: the order of a point stabiliser agrees in `𝒢.subgroupOf ℋ`
  and in `𝒢` when `𝒢 ≤ ℋ`.
* `TauCeti.card_stabilizer_coset_eq_card_stabilizer_inv_smul`: the class of `g` in `G ⧸ H` has,
  inside `stabilizer G p`, a stabiliser of the same order as `g⁻¹ • p` has inside `H` —
  conjugation by `g` is the bijection.
* `MulAction.normal_stabilizer_iff_isCancelSMul`: for a faithful transitive action, a point
  stabiliser is normal if and only if the action is free.
* `MulAction.stabilizer_filter_mem`: a subgroup `H` of a finite group, as a finset, has stabilizer
  `H` under left translation.
* `MulAction.mem_orbit_filter_mem`: in a finite commutative group, a finset of `|H|` elements stable
  under translation by a subgroup `H` is a translate of `H`.
* `MonoidHom.comap_stabilizer_rangeRestrict`, `MonoidHom.comap_stabilizer_eq_ker_iff`, and
  `MonoidHom.normal_comap_stabilizer_iff_isCancelSMul`: the pullback of a point stabiliser along
  `ρ : G →* H` agrees with pulling back the stabiliser in `ρ.range` along `ρ.rangeRestrict`,
  equals `ρ.ker` exactly when `ρ.range` has trivial stabiliser at that point, and when `ρ.range`
  acts faithfully and transitively, normality of the pullback is equivalent to freeness of
  `ρ.range`.
-/

public section

namespace TauCeti

/-- **Orbit–stabilizer for finiteness**: a group acting with a finite point stabilizer is finite
exactly when the orbit of that point is finite. -/
theorem finite_iff_finite_orbit_of_finite_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (x : X) [Finite (MulAction.stabilizer G x)] : Finite G ↔ (MulAction.orbit G x).Finite := by
  refine ⟨fun _ ↦ Finite.finite_mulAction_orbit x, fun h ↦ ?_⟩
  have := h.to_subtype
  exact Finite.of_equiv _ (MulAction.orbitProdStabilizerEquivGroup G x)

end TauCeti

namespace MonoidHom

variable {G H α : Type*} [Group G] [Group H] [MulAction G α] [MulAction H α]

-- Adapted from the shared stabilizer restriction in
-- https://github.com/TauCetiProject/TauCeti/pull/20774/commits/453aea4ba653d79832226b40eacc05787333934e
/-- A homomorphism of acting groups compatible at `a` restricts to its stabilizers. -/
@[to_additive /-- A homomorphism of acting additive groups compatible at `a` restricts to its
stabilizers. -/]
def stabilizerMap (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) :
    MulAction.stabilizer G a →* MulAction.stabilizer H a :=
  (f.comp (MulAction.stabilizer G a).subtype).codRestrict _ fun g ↦ by
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply,
      MulAction.mem_stabilizer_iff, hcompat] using g.property

/-- The restricted homomorphism has the same underlying value as the original map. -/
@[to_additive (attr := simp) /-- The restricted homomorphism has the same underlying value as the
original map. -/]
theorem stabilizerMap_apply (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) (g : MulAction.stabilizer G a) :
    (stabilizerMap f a hcompat g : H) = f g := (rfl)

/-- Injectivity of a compatible group homomorphism descends to point stabilizers. -/
@[to_additive /-- Injectivity of a compatible additive group homomorphism descends to point
stabilizers. -/]
theorem stabilizerMap_injective
    (f : G →* H) (hf : Function.Injective f) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) : Function.Injective (stabilizerMap f a hcompat) :=
  (MonoidHom.injective_codRestrict _ _ _).mpr (hf.comp Subtype.val_injective)

/-- Surjectivity of a compatible group homomorphism descends to point stabilizers. -/
@[to_additive /-- Surjectivity of a compatible additive group homomorphism descends to point
stabilizers. -/]
theorem stabilizerMap_surjective
    (f : G →* H) (hf : Function.Surjective f) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) : Function.Surjective (stabilizerMap f a hcompat) := by
  rintro ⟨q, hq⟩
  obtain ⟨g, rfl⟩ := hf q
  have hg : g ∈ MulAction.stabilizer G a := by
    simpa only [MulAction.mem_stabilizer_iff, hcompat] using hq
  exact ⟨⟨g, hg⟩, Subtype.ext (stabilizerMap_apply f a hcompat ⟨g, hg⟩)⟩

/-- The stabilizer map kills exactly the original kernel elements in the stabilizer. -/
@[to_additive (attr := simp) /-- The stabilizer map kills exactly the original kernel elements in
the stabilizer. -/]
theorem ker_stabilizerMap (f : G →* H) (a : α)
    (hcompat : ∀ g : G, f g • a = g • a) :
    (stabilizerMap f a hcompat).ker = f.ker.subgroupOf (MulAction.stabilizer G a) :=
  MonoidHom.ker_codRestrict _ _ _

end MonoidHom

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- Inclusion of groups restricts to an inclusion of their stabilizers at the same point. -/
@[to_additive /-- Inclusion of additive groups restricts to an inclusion of their stabilizers at
the same point. -/]
def stabilizerInclusion {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X) :
    MulAction.stabilizer Δ x →* MulAction.stabilizer Γ x :=
  (Subgroup.inclusion h).stabilizerMap x fun _ ↦ by simp [Subgroup.smul_def]

/-- The inclusion of point stabilizers acts as `Subgroup.inclusion` on underlying elements. -/
@[to_additive (attr := simp) /-- The inclusion of point stabilizers acts as
`AddSubgroup.inclusion` on underlying elements. -/]
theorem stabilizerInclusion_apply {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X)
    (g : MulAction.stabilizer Δ x) :
    (stabilizerInclusion h x g : Γ) = Subgroup.inclusion h g :=
  (rfl)

/-- The inclusion of point stabilizers is injective. -/
@[to_additive /-- The inclusion of point stabilizers is injective. -/]
theorem stabilizerInclusion_injective {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X) :
    Function.Injective (stabilizerInclusion h x) :=
  (Subgroup.inclusion h).stabilizerMap_injective (Subgroup.inclusion_injective h) x _

/-- The stabilizer order for a subgroup divides that for a larger group. -/
@[to_additive /-- The stabilizer order for an additive subgroup divides that for a larger
additive group. -/]
theorem card_stabilizer_dvd_card_stabilizer {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X) :
    Nat.card (MulAction.stabilizer Δ x) ∣ Nat.card (MulAction.stabilizer Γ x) :=
  card_dvd_of_injective (stabilizerInclusion h x) (stabilizerInclusion_injective h x)

open MulAction

/-- Restricting a group action to a smaller subgroup preserves finiteness of a point
stabilizer. -/
@[to_additive /-- Restricting an additive group action to a smaller additive subgroup preserves
finiteness of a point stabilizer. -/]
theorem finite_stabilizer_of_le {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X)
    [Finite (stabilizer Γ x)] : Finite (stabilizer Δ x) :=
  Finite.of_injective (stabilizerInclusion h x) (stabilizerInclusion_injective h x)

/-- If a point has a finite stabilizer in `G`, then a subgroup of `G` is finite exactly when the
orbit of that point under the subgroup is finite. -/
theorem finite_iff_finite_orbit_of_finite_stabilizer (H : Subgroup G) {x : X}
    [Finite (stabilizer G x)] : Finite H ↔ (orbit H x).Finite := by
  have : Finite (stabilizer H x) :=
    Finite.of_injective _ (H.subtype.stabilizerMap_injective H.subtype_injective x
      fun _ ↦ by simp [Subgroup.smul_def])
  exact TauCeti.finite_iff_finite_orbit_of_finite_stabilizer x

/-- A subgroup that contains the stabilizer of a point and moves that point to every point of its
orbit is the whole group. -/
@[to_additive /-- An additive subgroup that contains the stabilizer of a point and moves that
point to every point of its orbit is the whole group. -/]
theorem eq_top_of_stabilizer_le {H : Subgroup G}
    {x : X} (hH : stabilizer G x ≤ H) (h : ∀ g : G, ∃ k ∈ H, k • x = g • x) : H = ⊤ := by
  refine (eq_top_iff' H).mpr fun g ↦ ?_
  obtain ⟨k, hk, hkg⟩ := h g
  have hfix : k⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, ← hkg, inv_smul_smul]
  simpa using H.mul_mem hk (hH hfix)

/-- The stabilizer of a point for the action of a subgroup `H`, viewed as a subgroup of the
ambient group, is the intersection of `H` with the stabilizer of the point. -/
@[to_additive (attr := simp) /-- The stabilizer of a point for the action of an additive subgroup
`H`, viewed as a subgroup of the ambient group, is the intersection of `H` with the stabilizer of
the point. -/]
theorem map_subtype_stabilizer (H : Subgroup G) (x : X) :
    (stabilizer H x).map H.subtype = H ⊓ stabilizer G x := by
  rw [← stabilizer_subgroupOf, subgroupOf_map_subtype, inf_comm]

/-- For an action of a subgroup `K` on `Z`, the stabilizer of `z`, viewed as a subgroup of the
ambient group, is all of `K` exactly when `K` fixes `z`. -/
theorem map_subtype_stabilizer_eq_self_iff {Z : Type*} {K : Subgroup G} [MulAction K Z] {z : Z} :
    (stabilizer K z).map K.subtype = K ↔ ∀ k : K, k • z = z := by
  refine ⟨fun h k ↦ ?_, fun hz ↦ le_antisymm (map_subtype_le _) fun k hk ↦ ⟨⟨k, hk⟩, hz _, rfl⟩⟩
  obtain ⟨k', hk', hkk'⟩ : (k : G) ∈ (stabilizer K z).map K.subtype := by
    rw [h]
    exact k.property
  exact Subtype.ext hkk' ▸ hk'

/-- For an action of a subgroup `K` on `Z`, the stabilizer of `z`, viewed as a subgroup of the
ambient group, is a proper subgroup of `K` exactly when `K` does not fix `z`. -/
theorem map_subtype_stabilizer_lt_self_iff {Z : Type*} {K : Subgroup G} [MulAction K Z] {z : Z} :
    (stabilizer K z).map K.subtype < K ↔ ∃ k : K, k • z ≠ z := by
  rw [(map_subtype_le _).lt_iff_ne, Ne, map_subtype_stabilizer_eq_self_iff, not_forall]

end Subgroup

namespace TauCeti

open Set in
open scoped Pointwise in
/-- A point in a set disjoint from each of its nontrivial translates has trivial stabilizer.

Injectivity of the orbit projection on the set alone does not imply this: it separates points,
whereas triviality of a stabilizer distinguishes group elements acting at the same point. -/
theorem stabilizer_eq_bot_of_disjoint_smul
    {G X : Type*} [Group G] [MulAction G X] {U : Set X}
    (hU : ∀ g : G, g ≠ 1 → Disjoint (g • U) U) {x : X} (hx : x ∈ U) :
    MulAction.stabilizer G x = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hgx := MulAction.mem_stabilizer_iff.mp hg
  by_contra hne
  exact disjoint_left.mp (hU g hne) (hgx ▸ smul_mem_smul_set hx) hx

variable {G α : Type*} [Group G] [MulAction G α]

open Set in
open scoped Pointwise in
/-- An element stabilizes a set if and only if it and its inverse map the set into itself. -/
theorem mem_stabilizer_set_iff_mapsTo {a : G} {s : Set α} :
    a ∈ MulAction.stabilizer G s ↔ MapsTo (a • ·) s s ∧ MapsTo (a⁻¹ • ·) s s := by
  rw [MulAction.mem_stabilizer_set]
  refine ⟨fun h => ⟨fun x hx => (h x).2 hx, fun x hx => (h _).1 (by simpa using hx)⟩,
    fun h x => ⟨fun hx => by simpa using h.2 hx, fun hx => h.1 hx⟩⟩

open scoped Pointwise in
/-- A unit `u` of a monoid stabilizes a set `s` exactly when left multiplication by `u` preserves
membership in `s`. -/
theorem mem_stabilizer_set_units_iff {M : Type*} [Monoid M] {u : Mˣ} {s : Set M} :
    u ∈ MulAction.stabilizer Mˣ s ↔ ∀ x, x ∈ s ↔ (u : M) * x ∈ s := by
  simp only [MulAction.mem_stabilizer_set, Units.smul_def, smul_eq_mul, iff_comm]

open scoped Pointwise in
/-- If left multiplication by `c` preserves membership in a set `s`, so does left multiplication
by every integer power of `c`. -/
theorem mem_iff_zpow_mul_mem {G₀ : Type*} [GroupWithZero G₀] {s : Set G₀} {c : G₀}
    (h : ∀ x, x ∈ s ↔ c * x ∈ s) (n : ℤ) (x : G₀) : x ∈ s ↔ c ^ n * x ∈ s := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simpa [zero_zpow n hn] using h x
  · have hU : Units.mk0 c hc ∈ MulAction.stabilizer G₀ˣ s := mem_stabilizer_set_units_iff.2 h
    simpa using mem_stabilizer_set_units_iff.1 (zpow_mem hU n) x

/-- Two group elements carrying the same point to `y` differ by an element stabilizing `y`. -/
theorem mul_inv_mem_stabilizer_of_smul_eq (g h : G) {x y : α}
    (hg : g • x = y) (hh : h • x = y) : g * h⁻¹ ∈ MulAction.stabilizer G y := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.mpr hh.symm, hg]

/-- Two group elements carry `x₀` to the same point exactly when they differ on the right by an
element of the stabilizer of `x₀`. -/
@[to_additive /-- Two additive-group elements carry `x₀` to the same point exactly when they differ
by an element of the additive stabilizer of `x₀`. -/]
theorem smul_eq_smul_iff_inv_mul_mem_stabilizer (x₀ : α) (a b : G) :
    a • x₀ = b • x₀ ↔ a⁻¹ * b ∈ MulAction.stabilizer G x₀ := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- Pointwise cancellation: trivial stabilizer at `x` implies `g • x = h • x ↔ g = h`. -/
@[to_additive /-- Pointwise additive cancellation: trivial stabilizer at `x` implies
`g +ᵥ x = h +ᵥ x ↔ g = h`. -/]
theorem smul_left_inj_of_smul_eq_self_imp {x : α}
    (hfree : ∀ g : G, g • x = x → g = 1) {g h : G} : g • x = h • x ↔ g = h :=
  (smul_eq_smul_iff_inv_mul_mem_stabilizer x g h).trans
    ⟨fun hm ↦ inv_mul_eq_one.1 (hfree _ hm), fun e ↦ by simp [e]⟩

/-- Right-action (`MulAction Gᵐᵒᵖ α`) pointwise cancellation: trivial stabilizer at `x` implies
`op g • x = op h • x ↔ g = h`. -/
@[to_additive /-- Right additive-action (`AddAction Gᵃᵒᵖ α`) pointwise cancellation: trivial
stabilizer at `x` implies `op g +ᵥ x = op h +ᵥ x ↔ g = h`. -/]
theorem op_smul_left_inj_of_op_smul_eq_self_imp {G α : Type*} [Group G] [MulAction Gᵐᵒᵖ α]
    {x : α} (hfree : ∀ g : G, MulOpposite.op g • x = x → g = 1) {g h : G} :
    MulOpposite.op g • x = MulOpposite.op h • x ↔ g = h :=
  (smul_left_inj_of_smul_eq_self_imp (G := Gᵐᵒᵖ) fun k hk ↦ MulOpposite.unop_injective
    ((hfree k.unop (k.op_unop.symm ▸ hk)).trans MulOpposite.unop_one.symm)).trans
    MulOpposite.op_injective.eq_iff

/-- Trivial stabilizer is preserved along an orbit: if `x` has trivial stabilizer under `G`,
so does `h • x` for every `h : G`. -/
@[to_additive /-- Trivial stabilizer is preserved along an orbit: if `x` has trivial stabilizer
under `G`, so does `h +ᵥ x` for every `h : G`. -/]
theorem smul_eq_self_imp_of_smul {x : α} (hfree : ∀ g : G, g • x = x → g = 1) (h : G) :
    ∀ g : G, g • (h • x) = h • x → g = 1 :=
  fun g hg ↦ conj_eq_one_iff.1
    (hfree (h⁻¹ * g * (h⁻¹)⁻¹) (by rw [inv_inv, mul_smul, mul_smul, hg, inv_smul_smul]))

/-- Trivial stabilizer is preserved along a right (`MulAction Gᵐᵒᵖ α`) orbit: if `x` has trivial
stabilizer under `Gᵐᵒᵖ`, so does `op h • x` for every `h : G`. -/
@[to_additive /-- Trivial stabilizer is preserved along a right (`AddAction Gᵃᵒᵖ α`) orbit:
if `x` has trivial stabilizer under `Gᵃᵒᵖ`, so does `op h +ᵥ x` for every `h : G`. -/]
theorem op_smul_eq_self_imp_of_op_smul {G α : Type*} [Group G] [MulAction Gᵐᵒᵖ α] {x : α}
    (hfree : ∀ g : G, MulOpposite.op g • x = x → g = 1) (h : G) :
    ∀ g : G, MulOpposite.op g • (MulOpposite.op h • x) = MulOpposite.op h • x → g = 1 :=
  fun g hg ↦ MulOpposite.op_injective (smul_eq_self_imp_of_smul (G := Gᵐᵒᵖ)
    (fun k hk ↦ MulOpposite.unop_injective
      ((hfree k.unop (k.op_unop.symm ▸ hk)).trans MulOpposite.unop_one.symm))
    (MulOpposite.op h) (MulOpposite.op g) hg)

end TauCeti

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

open scoped Pointwise in
/-- Pointwise conjugation of a point stabilizer moves the stabilized point by the conjugating
element. -/
@[simp]
theorem conj_smul_stabilizer (g : G) (a : α) :
    MulAut.conj g • stabilizer G a = stabilizer G (g • a) :=
  (TauCeti.map_conj_eq_conj_smul g _).symm.trans (stabilizer_smul_eq_stabilizer_map_conj g a).symm

/-- An element `g` normalizes the point stabilizer of `a` if and only if `g • a` and `a` have the
same stabilizer. -/
@[to_additive /-- An element `g` normalizes the point stabilizer of `a` if and only if `g +ᵥ a`
and `a` have the same stabilizer. -/]
theorem mem_normalizer_stabilizer_iff (a : α) (g : G) :
    g ∈ Subgroup.normalizer (stabilizer G a : Set G) ↔ stabilizer G (g • a) = stabilizer G a := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe,
    ← stabilizer_smul_eq_stabilizer_map_conj]

/-- **Translates of a point with stabilizer `K`.** If the stabilizer of `a` is `K`, then the
stabilizer of `g • a` is `K` exactly when `g` normalizes `K`. -/
theorem stabilizer_smul_eq_iff_mem_normalizer {K : Subgroup G} {a : α}
    (ha : stabilizer G a = K) {g : G} :
    stabilizer G (g • a) = K ↔ g ∈ Subgroup.normalizer (K : Set G) := by
  subst ha
  exact (mem_normalizer_stabilizer_iff a g).symm

/-- **Conjugacy of stabilizers is transitive.** If `G_(g • y) = G_x` and `G_(h • z) = G_y`, then
`G_((g * h) • z) = G_x`. -/
theorem stabilizer_mul_smul_eq {x y z : α} {g h : G}
    (hg : stabilizer G (g • y) = stabilizer G x) (hh : stabilizer G (h • z) = stabilizer G y) :
    stabilizer G ((g * h) • z) = stabilizer G x := by
  rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj g (h • z), hh,
    ← stabilizer_smul_eq_stabilizer_map_conj, hg]

/-- **Conjugacy of stabilizers is symmetric.** If `G_(g • y) = G_x`, then `G_(g⁻¹ • x) = G_y`. -/
theorem stabilizer_inv_smul_eq {x y : α} {g : G}
    (hg : stabilizer G (g • y) = stabilizer G x) : stabilizer G (g⁻¹ • x) = stabilizer G y := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, ← hg, ← stabilizer_smul_eq_stabilizer_map_conj,
    inv_smul_smul]

/-- **Strict subconjugacy of stabilizers only depends on orbits.** Some translate of `y` has a
stabilizer strictly contained in `G_(g • x)` exactly when some translate of `y` has a stabilizer
strictly contained in `G_x`. -/
theorem exists_stabilizer_smul_lt_smul_iff {x y : α} (g : G) :
    (∃ h : G, stabilizer G (h • y) < stabilizer G (g • x)) ↔
      ∃ h : G, stabilizer G (h • y) < stabilizer G x := by
  have hc (h : G) : stabilizer G ((g * h) • y) < stabilizer G (g • x) ↔
      stabilizer G (h • y) < stabilizer G x := by
    rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj (g := g),
      stabilizer_smul_eq_stabilizer_map_conj (g := g),
      Subgroup.map_lt_map_iff_of_injective (MulAut.conj g).injective]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, (hc _).1 (by rwa [mul_inv_cancel_left])⟩,
    fun ⟨h, hh⟩ ↦ ⟨g * h, (hc h).2 hh⟩⟩

/-- A point stabilizer `stabilizer G a` is self-normalizing if and only if no translate `g • a`
distinct from `a` has the same stabilizer as `a`. -/
theorem normalizer_stabilizer_eq_self_iff (a : α) :
    Subgroup.normalizer (stabilizer G a : Set G) = stabilizer G a ↔
      ∀ g : G, stabilizer G (g • a) = stabilizer G a → g • a = a := by
  rw [le_antisymm_iff, and_iff_left Subgroup.le_normalizer, IsMemLE.le_iff_mem_imp_mem]
  simp only [mem_normalizer_stabilizer_iff, mem_stabilizer_iff]

/-- For a faithful transitive action, a point stabilizer is normal if and only if the action is
free (`IsCancelSMul`). -/
@[to_additive /-- For a faithful transitive additive action, a point stabilizer is normal if and
only if the action is free (`IsCancelVAdd`). -/]
theorem normal_stabilizer_iff_isCancelSMul [FaithfulSMul G α] [IsPretransitive G α] (a : α) :
    (stabilizer G a).Normal ↔ IsCancelSMul G α := by
  refine ⟨fun hN ↦ isCancelSMul_iff_stabilizer_eq_bot.mpr fun b ↦ ?_, fun _ ↦ ?_⟩
  · have hstab (y : α) : stabilizer G y = stabilizer G a := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G a y
      exact (mem_normalizer_stabilizer_iff a g).mp
        (Subgroup.normalizer_eq_top_iff.mpr hN ▸ Subgroup.mem_top g)
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ eq_of_smul_eq_smul (α := α) fun c ↦ ?_
    rw [one_smul, ← mem_stabilizer_iff, hstab c, ← hstab b]
    exact hx
  · rw [IsCancelSMul.stabilizer_eq_bot]
    infer_instance

section Finset

variable [Fintype G] [DecidableEq G]

open scoped Pointwise

/-- A subgroup `H` of a finite group, as a finset, has stabilizer `H` under left translation. This
is `MulAction.stabilizer_subgroup` for finsets. -/
@[to_additive (attr := simp) /-- An additive subgroup `H` of a finite additive group, as a finset,
has stabilizer `H` under left translation. This is `AddAction.stabilizer_addSubgroup` for
finsets. -/]
theorem stabilizer_filter_mem (H : Subgroup G) [DecidablePred (· ∈ H)] :
    stabilizer G (Finset.univ.filter (· ∈ H)) = H := by
  rw [← stabilizer_coe_finset, Finset.coe_filter_univ]
  exact stabilizer_subgroup H

/-- In a finite commutative group, a finset of `|H|` elements stable under translation by a subgroup
`H` is a translate of `H`. -/
@[to_additive /-- In a finite commutative additive group, a finset of `|H|` elements stable under
translation by an additive subgroup `H` is a translate of `H`. -/]
theorem mem_orbit_filter_mem [IsMulCommutative G] {H : Subgroup G} [DecidablePred (· ∈ H)]
    {S : Finset G} (hS : ∀ h ∈ H, h • S = S) (hcard : S.card = Nat.card H) :
    S ∈ orbit G (Finset.univ.filter (· ∈ H)) := by
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (hcard ▸ Nat.card_pos)
  refine ⟨r, Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_⟩
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.1 hc
    rw [← hS h (Finset.mem_filter.1 hh).2, smul_eq_mul, mul_comm' r h]
    exact Finset.smul_mem_smul_finset hr
  · rw [Finset.card_smul_finset, hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Finset

end MulAction

namespace TauCeti

variable {G α : Type*} [Group G] [MulAction G α]

open scoped Pointwise in
/-- If the stabilizer of `a` normalizes a subgroup `T`, then the conjugate `g T g⁻¹` depends only
on the point `g • a`. -/
theorem conj_smul_eq_conj_smul_of_smul_eq {T : Subgroup G} {a : α}
    (hT : MulAction.stabilizer G a ≤ Subgroup.normalizer (T : Set G)) {g h : G}
    (hgh : g • a = h • a) : MulAut.conj g • T = MulAut.conj h • T := by
  have hmem : g⁻¹ * h ∈ Subgroup.normalizer (T : Set G) :=
    hT ((smul_eq_smul_iff_inv_mul_mem_stabilizer a g h).mp hgh)
  have hfix : MulAut.conj (g⁻¹ * h) • T = T := by
    rw [Subgroup.pointwise_smul_def]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.mp hmem
  conv_rhs => rw [← mul_inv_cancel_left g h, map_mul, mul_smul, hfix]

/-- **The order of a stabiliser is constant along an orbit**: points related by the orbit
relation have conjugate stabilisers, hence stabilisers of equal cardinality.

This is what lets a count defined through a point stabiliser — the order `e_P` of an elliptic
point of a Fuchsian group, say — be read as an invariant of the orbit. It holds with no
finiteness hypothesis: for an infinite stabiliser both sides are `0`, by `Nat.card`'s
convention. -/
theorem card_stabilizer_of_orbitRel {a b : α} (h : MulAction.orbitRel G α a b) :
    Nat.card (MulAction.stabilizer G a) = Nat.card (MulAction.stabilizer G b) :=
  Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv

/-- The orbit invariance of `card_stabilizer_of_orbitRel` in the form wanted when the second
point is presented as a translate of the first.

Not `@[simp]`: whether `Nat.card (MulAction.stabilizer G (g • a))` is in normal form depends on
the action, since a `simp` lemma for the particular `•` can rewrite inside it. -/
theorem card_stabilizer_smul (g : G) (a : α) :
    Nat.card (MulAction.stabilizer G (g • a)) = Nat.card (MulAction.stabilizer G a) :=
  card_stabilizer_of_orbitRel (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit a g))

/-- **The stabiliser order as a function on the orbit space.** `card_stabilizer_of_orbitRel`
says the order is constant along an orbit, so it descends to `MulAction.orbitRel.Quotient G α`,
which is the form wanted when the count is summed over orbits rather than over points.

Note this counts the stabiliser in `G` itself. When the action is not faithful the kernel sits
inside every stabiliser and inflates each value by `Nat.card` of it — so for a group acting
through a quotient, this is the order upstairs, not the order of the group that acts
effectively. `card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` is the conversion
between the two. -/
noncomputable def cardStabilizerOnOrbit (q : MulAction.orbitRel.Quotient G α) : ℕ :=
  Quotient.liftOn' q (fun a ↦ Nat.card (MulAction.stabilizer G a))
    fun _ _ h ↦ card_stabilizer_of_orbitRel h

/-- Evaluating `cardStabilizerOnOrbit` on the orbit of `a` recovers the stabiliser order at
`a`. -/
@[simp]
theorem cardStabilizerOnOrbit_mk (a : α) :
    cardStabilizerOnOrbit (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) =
      Nat.card (MulAction.stabilizer G a) :=
  (rfl)

/-- The stabiliser order of an orbit divides the order of the group. -/
theorem cardStabilizerOnOrbit_dvd_card (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit q ∣ Nat.card G := by
  induction q using Quotient.inductionOn with | h a => ?_
  rw [cardStabilizerOnOrbit_mk]
  exact Subgroup.card_subgroup_dvd_card _

/-- For a finite group, the stabiliser order of an orbit is at most the order of the group. -/
theorem cardStabilizerOnOrbit_le_card [Finite G] (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit q ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (cardStabilizerOnOrbit_dvd_card q)

/-- **The multiset of nontrivial stabiliser orders of an action.** For an action of a group `H` on
a type `X` with finitely many orbits, this is the multiset of the orders of the point stabilisers
over the orbits, with the entries equal to `1` discarded.

It is the per-orbit input of the period multiset of a restricted group action: for a subgroup
`K ≤ G` acting on `G ⧸ C`, the order at the orbit of `xC` is `Nat.card (mackeySubgroup x C K)` by
`TauCeti.cardStabilizerOnOrbit_coset`. -/
noncomputable def nontrivialStabilizerOrders (H X : Type*) [Group H] [MulAction H X]
    [Finite (MulAction.orbitRel.Quotient H X)] : Multiset ℕ :=
  ((@Finset.univ (MulAction.orbitRel.Quotient H X) (Fintype.ofFinite _)).val.map
    fun q => cardStabilizerOnOrbit q).filter (· ≠ 1)

/-- The defining formula of `nontrivialStabilizerOrders`. -/
theorem nontrivialStabilizerOrders_def {H X : Type*} [Group H] [MulAction H X]
    [Fintype (MulAction.orbitRel.Quotient H X)] :
    nontrivialStabilizerOrders H X =
      ((Finset.univ : Finset (MulAction.orbitRel.Quotient H X)).val.map
        fun q => cardStabilizerOnOrbit q).filter (· ≠ 1) := by
  unfold nontrivialStabilizerOrders
  have huniv : (@Finset.univ (MulAction.orbitRel.Quotient H X) (Fintype.ofFinite _)) =
      (Finset.univ : Finset (MulAction.orbitRel.Quotient H X)) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [huniv]

/-- Membership in `nontrivialStabilizerOrders`: an entry is a nontrivial stabiliser order of some
orbit. -/
@[simp]
theorem mem_nontrivialStabilizerOrders {H X : Type*} [Group H] [MulAction H X]
    [Finite (MulAction.orbitRel.Quotient H X)] {e : ℕ} :
    e ∈ nontrivialStabilizerOrders H X ↔
      e ≠ 1 ∧ ∃ q : MulAction.orbitRel.Quotient H X, cardStabilizerOnOrbit q = e := by
  unfold nontrivialStabilizerOrders
  rw [Multiset.mem_filter, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hq, hne⟩ => ⟨hne, hq⟩, fun ⟨hne, hq⟩ => ⟨hq, hne⟩⟩

/-- For a pretransitive action, the multiset of nontrivial stabiliser orders is the stabiliser
order at any chosen point, if that order is nontrivial. -/
theorem nontrivialStabilizerOrders_of_isPretransitive {H X : Type*} [Group H] [MulAction H X]
    [Finite (MulAction.orbitRel.Quotient H X)] [MulAction.IsPretransitive H X] (x : X) :
    nontrivialStabilizerOrders H X =
      ({Nat.card (MulAction.stabilizer H x)} : Multiset ℕ).filter (· ≠ 1) := by
  have : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  rw [nontrivialStabilizerOrders_def]
  have huniv : (Finset.univ : Finset (MulAction.orbitRel.Quotient H X)) =
      {Quotient.mk'' x} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  rw [huniv]
  simp only [Finset.singleton_val, Multiset.map_singleton, cardStabilizerOnOrbit_mk]

/-- If the acting group is a subsingleton, every stabiliser is trivial, so there are no
nontrivial stabiliser orders. -/
theorem nontrivialStabilizerOrders_of_subsingleton {H X : Type*} [Group H] [MulAction H X]
    [Finite (MulAction.orbitRel.Quotient H X)] [Subsingleton H] :
    nontrivialStabilizerOrders H X = 0 := by
  have : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  rw [nontrivialStabilizerOrders_def, Multiset.filter_eq_nil]
  intro e he
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at he
  obtain ⟨q, rfl⟩ := he
  have hdvd : cardStabilizerOnOrbit q ∣ Nat.card H := cardStabilizerOnOrbit_dvd_card q
  rw [Nat.card_of_subsingleton (1 : H), Nat.dvd_one] at hdvd
  exact not_not.mpr hdvd

section Congr

variable {H β : Type*} [Group H] [MulAction H β]

/-- **Stabiliser orders are preserved by an equivariant injection**: if `f : α → β` carries the
`G`-action at `a` to the `H`-action along a group isomorphism `φ : G ≃* H`, and separates `a`
from its translates, then `φ` maps the stabiliser of `a` onto that of `f a`, so the two have the
same order.

Both hypotheses are asked for only at `a`, as that is all the count needs: a caller holding an
equivariant injective `f` supplies `fun g ↦ hφ g a` and `fun _ h ↦ hf h`. -/
theorem card_stabilizer_congr (φ : G ≃* H) {f : α → β} (a : α)
    (hφ : ∀ g : G, f (g • a) = φ g • f a) (hf : ∀ g : G, f (g • a) = f a → g • a = a) :
    Nat.card (MulAction.stabilizer H (f a)) = Nat.card (MulAction.stabilizer G a) :=
  Nat.card_congr (φ.toEquiv.subtypeEquiv fun g ↦ by
    simpa [← hφ] using ⟨congrArg f, hf g⟩).symm

/-- `MulAction.orbitRelQuotientCongr` preserves the stabiliser order of an orbit. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientCongr (φ : G ≃* H) (e : α ≃ β)
    (he : ∀ (g : G) (a : α), e (g • a) = φ g • e a) (q : MulAction.orbitRel.Quotient G α) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientCongr φ e he q) = cardStabilizerOnOrbit q :=
  Quotient.inductionOn q fun a ↦ by simpa only [MulAction.orbitRelQuotientCongr_mk,
    cardStabilizerOnOrbit_mk] using card_stabilizer_congr φ a (he · a) fun _ h ↦ e.injective h

end Congr

/-- **Stabiliser orders agree across `subgroupOf`.** For `𝒢 ≤ ℋ`, a point has the same stabiliser
order in `𝒢.subgroupOf ℋ` as in `𝒢` itself.

This is the transport wanted whenever an orbit count produced inside `ℋ` has to be read against
the `𝒢`-orbit it weights, since `cardStabilizerOnOrbit` reads the order in `𝒢`. Mathlib's
`stabilizerEquivStabilizer` transports between two *points* of one group, not between two groups
at one point, so it does not apply here. -/
-- Not `@[simp]`, tested: the same reason as `card_stabilizer_smul` above — the left-hand side is
-- not in simp-normal form, because `MulAction.mem_stabilizer_iff` rewrites the membership
-- condition underneath the `Nat.card`, taking it to `Nat.card { x // x • a = a }`. `simpNF`
-- rejects the attribute.
theorem card_stabilizer_subgroupOf {𝒢 ℋ : Subgroup G} (hle : 𝒢 ≤ ℋ) (a : α) :
    Nat.card (MulAction.stabilizer (↥(𝒢.subgroupOf ℋ)) a) =
      Nat.card (MulAction.stabilizer 𝒢 a) :=
  (card_stabilizer_congr (Subgroup.subgroupOfEquivOfLe hle) (f := id) a
    (fun _ ↦ by simp [Subgroup.smul_def]) fun _ h ↦ h).symm

/-- **Stabilisers are finite in a subgroup of finite index exactly when they are finite in the
larger group.** For `V ≤ U` of finite index, the stabiliser of `x` in `V` is the intersection of
its stabiliser in `U` with `V`, which has finite index in it. Finiteness is stated as
`Nat.card ≠ 0`. -/
theorem natCard_stabilizer_ne_zero_iff_of_le {V U : Subgroup G} (hle : V ≤ U)
    [V.IsFiniteRelIndex U] (x : α) :
    Nat.card (MulAction.stabilizer V x) ≠ 0 ↔ Nat.card (MulAction.stabilizer U x) ≠ 0 := by
  set H : Subgroup U := V.subgroupOf U
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := MulAction.stabilizer U x)
  rw [← Subgroup.relIndex_mul_card (H := H) (K := MulAction.stabilizer U x),
    ← Subgroup.map_subtype_stabilizer, Subgroup.card_subtype, card_stabilizer_subgroupOf hle x]
  exact ⟨mul_ne_zero Subgroup.relIndex_ne_zero, right_ne_zero_of_mul⟩

open scoped Pointwise in
/-- `MulAction.orbitRelQuotientSMulEquiv g hHK` preserves the stabiliser orders of the orbits. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientSMulEquiv (g : G) {H K : Subgroup G}
    (hHK : ConjAct.toConjAct g • H = K) (q : MulAction.orbitRel.Quotient H α) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientSMulEquiv g hHK q) =
      cardStabilizerOnOrbit q := by
  rw [MulAction.orbitRelQuotientSMulEquiv_eq_orbitRelQuotientCongr]
  exact cardStabilizerOnOrbit_orbitRelQuotientCongr _ _ _ q

section Sum

variable {β : Type*} [MulAction G β]

/-- `MulAction.orbitRelQuotientSumEquiv` preserves the stabiliser order of an orbit: the orbit it
sends to `Sum.inl q` or to `Sum.inr q` has the stabiliser order of `q`. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm
    (s : MulAction.orbitRel.Quotient G α ⊕ MulAction.orbitRel.Quotient G β) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientSumEquiv.symm s) =
      s.elim cardStabilizerOnOrbit cardStabilizerOnOrbit := by
  rcases s with (q | q) <;> induction q using Quotient.inductionOn <;>
    simp only [MulAction.orbitRelQuotientSumEquiv_symm_inl_mk,
      MulAction.orbitRelQuotientSumEquiv_symm_inr_mk, cardStabilizerOnOrbit_mk, Sum.elim_inl,
      Sum.elim_inr] <;>
    exact card_stabilizer_congr (.refl G) _ (by simp) (by simp)

end Sum

/-- **A surjection of acting groups divides stabiliser orders by its kernel**: if `f : G →* H`
is surjective and the `H`-action agrees with the `G`-action along `f` *at the point `a`*, then
the stabiliser of `a` in `G` is `Nat.card f.ker` times its stabiliser in `H`.

Compatibility is asked for only at `a`, not globally, since that is all the count needs; a
caller holding the global statement supplies `fun g ↦ h g a`. -/
theorem card_stabilizer_eq_card_ker_mul_card_stabilizer {H : Type*} [Group H] [MulAction H α]
    (f : G →* H) (hf : Function.Surjective f) (a : α) (hcompat : ∀ g : G, f g • a = g • a) :
    Nat.card (MulAction.stabilizer G a) =
      Nat.card f.ker * Nat.card (MulAction.stabilizer H a) := by
  have hle : f.ker ≤ MulAction.stabilizer G a := fun n hn ↦ by
    rw [MulAction.mem_stabilizer_iff, ← hcompat n, MonoidHom.mem_ker.mp hn, one_smul]
  let φ := f.stabilizerMap a hcompat
  have hsurj : Function.Surjective φ := f.stabilizerMap_surjective hf a hcompat
  have hker : φ.ker = f.ker.subgroupOf (MulAction.stabilizer G a) :=
    f.ker_stabilizerMap a hcompat
  rw [← φ.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  simp

/-- **Passing to a quotient group divides stabiliser orders by the subgroup**: the case of
`card_stabilizer_eq_card_ker_mul_card_stabilizer` for the quotient map, whose kernel is `N`.

This is the step from a matrix-group stabiliser order to the projective one. The divisor is
`Nat.card N` in general; for `SL(2, ℤ) ↠ PSL(2, ℤ)` that is the centre `±1`, so there the
elliptic orders `e_P` are the matrix counts halved. For a Fuchsian `Γ` with `-I ∉ Γ` the two
counts coincide. -/
theorem card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient (N : Subgroup G) [N.Normal]
    [MulAction (G ⧸ N) α] (a : α)
    (hcompat : ∀ g : G, (QuotientGroup.mk g : G ⧸ N) • a = g • a) :
    Nat.card (MulAction.stabilizer G a) =
      Nat.card N * Nat.card (MulAction.stabilizer (G ⧸ N) a) := by
  have h := card_stabilizer_eq_card_ker_mul_card_stabilizer (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) a hcompat
  rwa [QuotientGroup.ker_mk'] at h

/-- **The relative form: a subgroup, and its image in the quotient.** For `Γ ≤ G`, the stabiliser
of `a` in `Γ` is `Nat.card (N.subgroupOf Γ)` — the part of `N` that `Γ` actually contains — times
the stabiliser of `a` in the image of `Γ` in `G ⧸ N`.

`card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` is the case `Γ = ⊤`, where the
divisor is all of `N`. The relative statement is what a Fuchsian group needs, where `Γ` is a
subgroup of `SL(2, ℤ)` and `N` the centre: there the divisor measures how much of `±I` lies in
`Γ`, and the projective elliptic order `e_P` is the matrix stabiliser order divided by it.
Evaluating that divisor is a fact about the particular `Γ` and is not proved here. -/
theorem card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map (N : Subgroup G) [N.Normal]
    [MulAction (G ⧸ N) α] (Γ : Subgroup G) (a : α)
    (hcompat : ∀ g : Γ, (QuotientGroup.mk (g : G) : G ⧸ N) • a = (g : G) • a) :
    Nat.card (MulAction.stabilizer Γ a) = Nat.card (N.subgroupOf Γ) *
      Nat.card (MulAction.stabilizer (Γ.map (QuotientGroup.mk' N)) a) := by
  rw [card_stabilizer_eq_card_ker_mul_card_stabilizer ((QuotientGroup.mk' N).subgroupMap Γ)
    (MonoidHom.subgroupMap_surjective _ _) a hcompat, Subgroup.ker_subgroupMap,
    QuotientGroup.ker_mk']

open _root_.MulAction in
open scoped Pointwise in
/-- **The stabiliser of a coset and the stabiliser of the translated point have the same order.**
The class of `g` in `G ⧸ H` is stabilised inside `stabilizer G p` by exactly as many elements as
`g⁻¹ • p` is stabilised by inside `H`.

Stated at the level of a single group acting on `α`; the two-group form used below is the instance
`G := ↥ℋ`, `H := 𝒢.subgroupOf ℋ`, `g := ↑h`. -/
-- Not `@[simp]`, tested: `simpNF` runs over
-- the whole library, so the downstream global `@[simp]`
-- `TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf` rewrites the left-hand side to
-- `Nat.card ((mackeySubgroup g H (stabilizer G p)).subgroupOf (stabilizer G p))` regardless of
-- which module carries the attribute. The obstruction is that lemma, not this one's placement.
theorem card_stabilizer_coset_eq_card_stabilizer_inv_smul (H : Subgroup G) (p : α) (g : G) :
    Nat.card (stabilizer (↥(stabilizer G p)) ((g : G ⧸ H))) =
      Nat.card (stabilizer (↥H) (g⁻¹ • p)) := by
  -- Inside `G`, the left-hand stabilizer is `stabilizer G p ⊓ (MulAut.conj g • H)`.
  have hlhs : Nat.card (stabilizer (↥(stabilizer G p)) ((g : G ⧸ H))) =
      Nat.card ↥(stabilizer G p ⊓ (MulAut.conj g • H)) := by
    rw [← Subgroup.card_subtype, Subgroup.map_subtype_stabilizer, stabilizer_quotientGroup_mk]
  -- Inside `G`, the right-hand stabilizer is `H ⊓ stabilizer G (g⁻¹ • p)`.
  have hrhs : Nat.card (stabilizer (↥H) (g⁻¹ • p)) =
      Nat.card ↥(H ⊓ stabilizer G (g⁻¹ • p)) := by
    rw [← Subgroup.card_subtype, Subgroup.map_subtype_stabilizer]
  -- Conjugation by `g` maps `H ⊓ stabilizer G (g⁻¹ • p)` onto
  -- `stabilizer G p ⊓ (MulAut.conj g • H)`.
  have hconj : MulAut.conj g • (H ⊓ stabilizer G (g⁻¹ • p)) =
      stabilizer G p ⊓ (MulAut.conj g • H) := by
    rw [Subgroup.smul_inf, conj_smul_stabilizer, smul_inv_smul, inf_comm]
  rw [hlhs, hrhs, ← hconj, card_conj_smul_eq]

open _root_.MulAction in
/-- **Counting group elements by where they send a point.** If every point of `S` lies in the
orbit of `b`, then the elements `g` with `g • b ∈ S` number `|S|` times the order of the
stabilizer of `b`: over each point of `S` they form a coset of that stabilizer. -/
theorem natCard_smul_mem_eq_natCard_mul_natCard_stabilizer (b : α) {S : Set α}
    (hS : S ⊆ orbit G b) :
    Nat.card {g : G // g • b ∈ S} = Nat.card S * Nat.card (stabilizer G b) := by
  -- The orbit-stabilizer decomposition `G ≃ orbit G b × stabilizer G b` has orbit component
  -- `g • b`, the coset of `g` read through `orbitEquivQuotientStabilizer`.
  have hfst (g : G) : (((orbitProdStabilizerEquivGroup G b).symm g).1 : α) = g • b :=
    orbitEquivQuotientStabilizer_symm_apply G b g
  calc Nat.card {g : G // g • b ∈ S}
      = Nat.card {p : orbit G b × stabilizer G b // (p.1 : α) ∈ S} :=
        Nat.card_congr ((orbitProdStabilizerEquivGroup G b).symm.subtypeEquiv fun g ↦ by
          rw [hfst])
    _ = Nat.card ({o : orbit G b // (o : α) ∈ S} × stabilizer G b) :=
        Nat.card_congr
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun o : orbit G b ↦ (o : α) ∈ S))
    _ = Nat.card S * Nat.card (stabilizer G b) := by
        rw [Nat.card_prod, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun hx ↦ hS hx)]

section PrimeCard

open scoped Pointwise

/-- A transitive group action does not stabilize any nonempty proper subset. -/
theorem stabilizer_set_ne_top_of_isPretransitive [MulAction.IsPretransitive G α]
    {S : Set α} (hne : S.Nonempty) (hS : S ≠ Set.univ) : MulAction.stabilizer G S ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha⟩ := hne
  refine hS (Set.eq_univ_of_forall fun b ↦ ?_)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
  exact (MulAction.mem_stabilizer_set.mp (htop ▸ Subgroup.mem_top g) a).mpr ha

/-- **A transitive group of prime order acts freely on the nonempty proper subsets.** If `G` has
prime order and acts transitively on `α`, the setwise stabiliser of a nonempty subset `S ≠ univ`
of `α` is trivial. -/
theorem stabilizer_set_eq_bot_of_prime_card_of_isPretransitive [MulAction.IsPretransitive G α]
    (hG : (Nat.card G).Prime) {S : Set α} (hne : S.Nonempty) (hS : S ≠ Set.univ) :
    MulAction.stabilizer G S = ⊥ :=
  have := Fact.mk hG
  (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right
    (stabilizer_set_ne_top_of_isPretransitive hne hS)

/-- **A transitive group of prime order acts freely on the nonempty proper finite subsets.** If
`G` has prime order and acts transitively on a finite type `α`, the setwise stabiliser of a
nonempty finset `S ≠ univ` of `α` is trivial. -/
theorem stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive [MulAction.IsPretransitive G α]
    [Fintype α] [DecidableEq α] (hG : (Nat.card G).Prime) {S : Finset α} (hne : S.Nonempty)
    (hS : S ≠ Finset.univ) : MulAction.stabilizer G S = ⊥ := by
  rw [← MulAction.stabilizer_coe_finset]
  exact stabilizer_set_eq_bot_of_prime_card_of_isPretransitive hG hne
    (by simpa [Finset.coe_eq_univ] using hS)

end PrimeCard

end TauCeti

namespace MonoidHom

variable {G H α : Type*} [Group G] [Group H] [MulAction H α]

/-- Pulling back the point stabiliser in `ρ.range` along `ρ.rangeRestrict` agrees with pulling
back the point stabiliser in `H` along `ρ`. -/
@[to_additive (attr := simp) /-- Pulling back the additive point stabiliser in `ρ.range` along
`ρ.rangeRestrict` agrees with pulling back the additive point stabiliser in `H` along `ρ`. -/]
theorem comap_stabilizer_rangeRestrict (ρ : G →* H) (i : α) :
    (MulAction.stabilizer ρ.range i).comap ρ.rangeRestrict =
      (MulAction.stabilizer H i).comap ρ := by
  ext g
  simp [MulAction.mem_stabilizer_iff, Subgroup.smul_def]

/-- The pullback of a point stabiliser along a group homomorphism equals the kernel if and only
if the image of the homomorphism has trivial stabiliser at that point. -/
@[to_additive /-- The pullback of a point stabiliser along an additive group homomorphism equals
the kernel if and only if the image of the homomorphism has trivial stabiliser at that point. -/]
theorem comap_stabilizer_eq_ker_iff (ρ : G →* H) (i : α) :
    (MulAction.stabilizer H i).comap ρ = ρ.ker ↔ MulAction.stabilizer ρ.range i = ⊥ := by
  rw [← ρ.comap_stabilizer_rangeRestrict i, ← ρ.ker_rangeRestrict, ← MonoidHom.comap_bot,
    (Subgroup.comap_injective ρ.rangeRestrict_surjective).eq_iff]

/-- For a group homomorphism whose image acts faithfully and transitively on `α`, a point
stabiliser pulled back to the source is normal if and only if the image acts freely. -/
theorem normal_comap_stabilizer_iff_isCancelSMul (ρ : G →* H) [FaithfulSMul ρ.range α]
    (hρ : MulAction.IsPretransitive ρ.range α) (i : α) :
    ((MulAction.stabilizer H i).comap ρ).Normal ↔ IsCancelSMul ρ.range α := by
  rw [← ρ.comap_stabilizer_rangeRestrict i,
    Subgroup.normal_comap_iff_of_surjective ρ.rangeRestrict_surjective]
  exact MulAction.normal_stabilizer_iff_isCancelSMul i

end MonoidHom

namespace MulAction

/-- If `V'` normalizes `I`, `x` is fixed by `j⁻¹(I)`, and every element of `V' ≤ G` lifts along
`j` to an element of `Γ` fixing `x`, then `x` is fixed by `j⁻¹(I ⊔ V')`. -/
@[to_additive /-- If `V'` normalizes `I`, `x` is fixed by `j⁻¹(I)`, and every element of `V' ≤ G`
lifts along `j` to an element of `Γ` fixing `x`, then `x` is fixed by `j⁻¹(I ⊔ V')`. -/]
theorem smul_eq_self_of_mem_sup_of_le_normalizer {Γ G X : Type*} [Monoid Γ] [Group G]
    [MulAction Γ X] (j : Γ →* G) {I V' : Subgroup G}
    (hnorm : V' ≤ Subgroup.normalizer (I : Set G)) {x : X}
    (hI : ∀ g : Γ, j g ∈ I → g • x = x)
    (hV : ∀ v ∈ V', ∃ t : Γ, t • x = x ∧ j t = v) {g : Γ} (hg : j g ∈ I ⊔ V') :
    g • x = x := by
  obtain ⟨i, hi, v, hv, h_eq⟩ := (Subgroup.mem_sup_of_right_le_normalizer_left hnorm).mp hg
  obtain ⟨t, ht, hjt⟩ := hV v⁻¹ (V'.inv_mem hv)
  have hgt : j (g * t) ∈ I := by simpa [map_mul, ← h_eq, hjt] using hi
  calc g • x = g • (t • x) := by rw [ht]
    _ = (g * t) • x := (mul_smul g t x).symm
    _ = x := hI _ hgt

/-- **If `y` lies in the orbit of `x`, then the elements that carry `x` to `y` form a torsor under
the stabilizer of `x`.** An element `g₀` with `g₀ • x = y` gives the bijection `u ↦ g₀ * u`. -/
@[to_additive /-- **If `y` lies in the orbit of `x`, then the elements that carry `x` to `y` form a
torsor under the stabilizer of `x`.** An element `g₀` with `g₀ +ᵥ x = y` gives the bijection
`u ↦ g₀ + u`. -/]
def stabilizerEquivTransporter {G X : Type*} [Group G] [MulAction G X] {x y : X} {g₀ : G}
    (h : g₀ • x = y) : stabilizer G x ≃ {g : G // g • x = y} :=
  (Equiv.mulLeft g₀).subtypeEquiv fun u ↦ by simp [mem_stabilizer_iff, mul_smul, ← h]

@[to_additive (attr := simp)]
theorem coe_stabilizerEquivTransporter_apply {G X : Type*} [Group G] [MulAction G X]
    {x y : X} {g₀ : G}
    (h : g₀ • x = y) (u : stabilizer G x) : (stabilizerEquivTransporter h u : G) = g₀ * u :=
  (rfl)

@[to_additive (attr := simp)]
theorem coe_stabilizerEquivTransporter_symm_apply {G X : Type*} [Group G] [MulAction G X] {x y : X}
    {g₀ : G} (h : g₀ • x = y) (g : {g : G // g • x = y}) :
    ((stabilizerEquivTransporter h).symm g : G) = g₀⁻¹ * g :=
  (rfl)

end MulAction

end

open MulAction
open scoped Pointwise

/-- If an element swaps two distinct points, their pointwise stabilizer has index two
in their setwise stabilizer. -/
public theorem Ne.relIndex_fixingSubgroup_pair_stabilizer {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (hxy : x ≠ y) (hswap : ∃ g : G, g • x = y ∧ g • y = x) :
    (fixingSubgroup G {x, y}).relIndex (stabilizer G ({x, y} : Set X)) = 2 := by
  obtain ⟨g, hsx, hsy⟩ := hswap
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨g, ?_, ?_, ?_⟩
  · rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, hsx, hsy, Set.pair_comm]
  · intro h
    exact hxy ((mem_fixingSubgroup_iff _).mp h x (by simp) |>.symm.trans hsx)
  · intro b hb
    rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_eq_pair_iff] at hb
    simp only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
      mul_smul, hsx, hsy]
    exact hb.elim Or.inr fun h ↦ Or.inl h.symm
