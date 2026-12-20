/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Transitive actions

Mathlib's `MulAction.ofQuotientStabilizer` sends the coset of `g` in `G ⧸ stabilizer G b` to
`g • b`; it is injective by `MulAction.injective_ofQuotientStabilizer`, and its image is the orbit
of `b`, which is the orbit-stabiliser theorem. When the action is transitive that orbit is all of
`X`, so the map is a bijection. This file records that specialisation, together with the
equivariance -- Mathlib's `MulAction.ofQuotientStabilizer_smul` -- that makes it an isomorphism of
`G`-sets rather than a bare bijection.

It also records closure properties of pretransitivity that need no action laws and so come
first, before any of the above structure is assumed: `TauCeti.isPretransitive_prod_left`, and the
passage from a subobject of the acting type to a larger one (`MulAction.IsPretransitive.of_le`)
and to the copy `V.subgroupOf U` of a subgroup `V ≤ U` (`Subgroup.isPretransitive_subgroupOf`).

## Main definitions

* `TauCeti.quotientStabilizerEquiv`: for a transitive action of `G` on `X` and a point `b : X`,
  the equivalence `G ⧸ stabilizer G b ≃ X` sending the coset of `g` to `g • b`.
* `MonoidHom.quotientComapStabilizerEquiv`: the same for a transitive permutation representation
  `ρ : G →* Equiv.Perm X`, whose point stabiliser is the preimage under `ρ` of a stabiliser in
  `Equiv.Perm X`.

## Main results

* `TauCeti.quotientStabilizerEquiv_mk`: its value on a coset, and
  `TauCeti.quotientStabilizerEquiv_smul`: its equivariance; likewise
  `MonoidHom.quotientComapStabilizerEquiv_mk` and `MonoidHom.quotientComapStabilizerEquiv_smul`.
* `TauCeti.natCard_fixedBy_quotient_stabilizer`: the number of cosets of a point stabiliser fixed
  by `g` is the number of points fixed by `g`.
* `TauCeti.natCard_dvd_natCard_of_isPretransitive`: the number of points of a nonempty set acted
  on transitively divides the order of the group.
* `TauCeti.card_filter_smul_eq_mul_natCard`, `TauCeti.card_filter_smul_mem_mul_natCard` and
  `TauCeti.sum_card_filter_smul_mem_mul_natCard`: the counting lemma. In a transitive action of a
  finite group on `n` points, `|G| / n` elements carry a point `x` to a given point, `#t |G| / n`
  carry it into a finite set `t`, and so a family indexed by `s` meets `t` in `#s #t / n` members
  on average over the group.
* `Finset.card_mul_card_filter_smul_mem`: for a transitive action of a finite group,
  `|X| · #{g | g • x ∈ t} = |G| · |t|`.
* `Finset.mul_card_le_card_mul_card_of_forall_le_card_inter`: if every translate `g • C` meets
  `B` in at least `k` points, then `k · |X| ≤ |B| · |C|`.
* `TauCeti.stabilizer_eq_bot_of_natCard_eq`, `TauCeti.eq_one_of_natCard_eq_of_smul_eq_self`: a
  transitive action of a group with as many elements as the finite set acted on is regular, so
  only the identity fixes a point.
* `TauCeti.eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul`: a transitive subgroup of
  a subgroup acting freely and faithfully is that whole subgroup.
* `TauCeti.isCancelSMul_of_smulCommClass_of_isPretransitive`: of two commuting actions, one
  transitive and the other faithful, the faithful one is free.
* `TauCeti.isPretransitive_prod_left`: a product with a subsingleton stays pretransitive.
* `MulAction.IsPretransitive.of_le`, `Subgroup.isPretransitive_subgroupOf`: a subobject containing
  a transitive subobject is transitive, and a transitive subgroup `V ≤ U` is transitive as the
  subgroup `V.subgroupOf U` of `U`.
* `TauCeti.isPretransitive_of_prime_natCard_of_smul_ne`: an action on a set with a prime number
  `p` of points is transitive as soon as some element `g` moves a point fixed by `g ^ p`.
* `MonoidHom.isPretransitive_range_iff`: the image of a permutation representation is
  transitive exactly when every point is reached from a fixed base point.
* `MonoidHom.isCycleOn_apply_of_zpowers_eq_top`: the image of a generator under a transitive
  permutation representation of a cyclic group is one cycle on the whole set.

## Implementation notes

The equivalence is unbundled -- an `Equiv` of types together with a separate equivariance lemma --
because that is the shape the constructions consuming it take their argument in, for instance
`TauCeti.ofMulActionEquivCongr`, which builds the induced equivalence of permutation
representations.

## References

* L. Babai, *Long cycles in vertex-transitive graphs*, J. Graph Theory 3 (1979), 301–304.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Lemma 3.6.2.
-/

public section

open MulAction

namespace TauCeti

section SMul

variable {G : Type*} (X Y : Type*) [SMul G X] [SMul G Y]

/-- **Pairing a pretransitive action with a subsingleton leaves it pretransitive.** A scalar
carrying `p.1` to `q.1` carries `p` to `q` outright, the second coordinates being equal for want of
anywhere else to be, so neither a monoid nor any action law enters.

`Y` is allowed to be empty, in which case `X × Y` is empty and the statement is vacuous. Counting
the orbits of such a product -- via `TauCeti.MulAction.card_orbitRelQuotient_eq_one`, which is the
value Burnside's lemma takes on it -- needs more than this: a genuine `MulAction` of a group, and
`Nonempty` to rule the empty case back out. -/
theorem isPretransitive_prod_left [IsPretransitive G X] [Subsingleton Y] :
    IsPretransitive G (X × Y) :=
  ⟨fun p q => (exists_smul_eq G p.1 q.1).imp fun _ hg => Prod.fst_injective hg⟩

end SMul

/-- Transitivity ascends to larger subobjects: if `H ≤ K` are subobjects of `G` (submonoids or
subgroups, for instance) and `H` acts transitively, then so does `K`. Freeness descends instead,
by `IsCancelSMul.of_le`. -/
theorem _root_.MulAction.IsPretransitive.of_le {G X S : Type*} [SMul G X] [SetLike S G] [LE S]
    [IsMemLE S G] {H K : S} (h : H ≤ K) [IsPretransitive H X] : IsPretransitive K X :=
  -- Both subobjects act through the action of `G` on the underlying element.
  .of_smul_eq (M := H) (fun g ↦ ⟨g, IsMemLE.le_iff_mem_imp_mem.mp h g.property⟩) (rfl)

/-- If a subgroup `V` of `G` acts transitively on `X` through a scalar action of `G` and `V` is
contained in a subgroup `U`, then `V.subgroupOf U`, the copy of `V` in `U`, acts transitively. -/
theorem _root_.Subgroup.isPretransitive_subgroupOf {G X : Type*} [Group G] [SMul G X]
    {U V : Subgroup G} (h : V ≤ U) [IsPretransitive V X] : IsPretransitive (V.subgroupOf U) X :=
  -- Both subgroups act through the action of `G` on the underlying element.
  .of_smul_eq (M := V) (Subgroup.subgroupOfEquivOfLe h).symm (rfl)

/-- Of two commuting actions on `α`, one transitive and the other faithful, the faithful one is
free: two scalars agreeing at one point agree at each of its translates by the transitive action,
which are all the points. For a group action the hypothesis `IsLeftCancelSMul N α` holds
automatically. -/
theorem isCancelSMul_of_smulCommClass_of_isPretransitive (M : Type*) {N α : Type*} [SMul M α]
    [SMul N α] [SMulCommClass M N α] [IsPretransitive M α] [FaithfulSMul N α]
    [IsLeftCancelSMul N α] : IsCancelSMul N α where
  right_cancel' n₁ n₂ a h := eq_of_smul_eq_smul fun b ↦ by
    obtain ⟨m, rfl⟩ := exists_smul_eq M a b
    rw [← smul_comm m, h, smul_comm m]

/-- **An element moving a point of prime period acts transitively in prime degree.** If a group
acts on a set with a prime number `p` of points, and some element `g` moves a point `x` that
`g ^ p` fixes, then the action is transitive. -/
theorem isPretransitive_of_prime_natCard_of_smul_ne {G X : Type*} [Group G] [MulAction G X]
    (hp : (Nat.card X).Prime) {g : G} {x : X} (hg : g ^ Nat.card X • x = x) (hx : g • x ≠ x) :
    IsPretransitive G X := by
  have : Finite X := Nat.finite_of_card_ne_zero hp.ne_zero
  -- The period of `x` under `g` divides the prime `p` and is not `1`, so the orbit of `x` under
  -- the powers of `g` has `p` points: it is the whole set.
  have hper : Function.minimalPeriod (g • ·) x = Nat.card X :=
    ((Nat.dvd_prime hp).mp (pow_smul_eq_iff_minimalPeriod_dvd.mp hg)).resolve_left fun h ↦
      hx (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h).eq
  have huniv : orbit (Subgroup.zpowers g) x = Set.univ := by
    rw [Set.eq_univ_iff_ncard, ← Nat.card_coe_set_eq, natCard_orbit_zpowers, hper]
  rw [isPretransitive_iff_orbit_eq_univ x]
  exact Set.eq_univ_of_univ_subset (huniv ▸ orbit_subgroup_subset (Subgroup.zpowers g) x)

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]

/-- **Orbit-stabiliser for a transitive action**: the coset space of the stabiliser of a point is
the set acted on, the coset of `g` corresponding to `g • b`.  This is
`MulAction.ofQuotientStabilizer`, which transitivity makes surjective. -/
noncomputable def quotientStabilizerEquiv (b : X) : G ⧸ stabilizer G b ≃ X :=
  Equiv.ofBijective (ofQuotientStabilizer G b)
    ⟨injective_ofQuotientStabilizer G b, fun x => (exists_smul_eq G b x).imp' QuotientGroup.mk
      fun g hg => (ofQuotientStabilizer_mk G b g).trans hg⟩

/-- The computation rule for `TauCeti.quotientStabilizerEquiv`: on the coset represented by `g` it
takes the value `g • b`. -/
@[simp]
theorem quotientStabilizerEquiv_mk (b : X) (g : G) :
    quotientStabilizerEquiv G b (QuotientGroup.mk g) = g • b :=
  ofQuotientStabilizer_mk G b g

/-- The identification of the coset space with the set acted on is equivariant. -/
@[simp]
theorem quotientStabilizerEquiv_smul (b : X) (g : G) (q : G ⧸ stabilizer G b) :
    quotientStabilizerEquiv G b (g • q) = g • quotientStabilizerEquiv G b q :=
  ofQuotientStabilizer_smul G b g q

/-- **The coset permutation character of a point stabiliser is the permutation character.** For a
transitive action, `g` fixes as many cosets of the stabiliser of a point as points of `X`. -/
theorem natCard_fixedBy_quotient_stabilizer (b : X) (g : G) :
    Nat.card (fixedBy (G ⧸ stabilizer G b) g) = Nat.card (fixedBy X g) :=
  Nat.card_congr <| (quotientStabilizerEquiv G b).subtypeEquiv fun q ↦ by
    rw [mem_fixedBy, mem_fixedBy, ← quotientStabilizerEquiv_smul,
      (quotientStabilizerEquiv G b).apply_eq_iff_eq]

/-- If `G` acts transitively on a nonempty set `X`, then the number of points of `X` divides the
order of `G`: it is the index of a point stabiliser, by `MulAction.index_stabilizer_of_transitive`.
Both cardinalities are `Nat.card`, so the statement also holds, trivially, for infinite `G`. -/
theorem natCard_dvd_natCard_of_isPretransitive [Nonempty X] : Nat.card X ∣ Nat.card G := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [index_stabilizer_of_transitive G x] using (stabilizer G x).index_dvd_card

section Count

open Finset

variable {G} [Fintype G] [DecidableEq X]

/-- In a transitive action of a finite group `G` on `X`, the elements carrying a point `x` to a
point `y` form a left coset of the stabiliser of `x`, so they number `|G| / |X|`. -/
theorem card_filter_smul_eq_mul_natCard (x y : X) :
    #{g : G | g • x = y} * Nat.card X = Fintype.card G := by
  obtain ⟨h, rfl⟩ := exists_smul_eq G x y
  -- Left multiplication by `h⁻¹` carries the elements sending `x` to `h • x` onto the stabiliser.
  have hcard : #{g : G | g • x = h • x} = Nat.card (stabilizer G x) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun g := ⟨h⁻¹ * g, by simp [mem_stabilizer_iff, mul_smul, g.property]⟩
        invFun k := ⟨h * k, by simp [mul_smul, mem_stabilizer_iff.mp k.property]⟩
        left_inv g := by simp
        right_inv k := by simp }
  rw [hcard, ← index_stabilizer_of_transitive G x, Subgroup.card_mul_index,
    Nat.card_eq_fintype_card]

/-- **Counting lemma for transitive actions.** In a transitive action of a finite group `G` on
`X`, the elements carrying a point `x` into a finite set `t` number `#t * |G| / |X|`. -/
theorem card_filter_smul_mem_mul_natCard (x : X) (t : Finset X) :
    #{g : G | g • x ∈ t} * Nat.card X = #t * Fintype.card G := by
  rw [card_eq_sum_card_fiberwise (s := {g : G | g • x ∈ t}) (f := (· • x)) (t := t)
      fun g hg => (mem_filter.1 hg).2,
    sum_mul]
  refine sum_const_nat fun y hy => ?_
  rw [filter_filter, ← card_filter_smul_eq_mul_natCard x y]
  congr 2
  exact filter_congr fun g _ => ⟨And.right, fun hg => ⟨hg ▸ hy, hg⟩⟩

/-- **Averaging over a transitive action.** In a transitive action of a finite group `G` on `X`,
for a family `f` of points indexed by a finite set `s` and a finite set `t` of points, the number
of indices `i ∈ s` with `g • f i ∈ t`, summed over `g : G`, is `#s * #t * |G| / |X|`. -/
theorem sum_card_filter_smul_mem_mul_natCard {ι : Type*} (f : ι → X) (s : Finset ι)
    (t : Finset X) :
    (∑ g : G, #{i ∈ s | g • f i ∈ t}) * Nat.card X = #s * #t * Fintype.card G := by
  -- Count the pairs `(g, i)` with `g • f i ∈ t` by `i` first.
  have hswap : ∑ g : G, #{i ∈ s | g • f i ∈ t} = ∑ i ∈ s, #{g : G | g • f i ∈ t} := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap, sum_mul, sum_const_nat fun i _ => card_filter_smul_mem_mul_natCard (f i) t,
    mul_assoc]

end Count

variable {G} in
/-- **A transitive action of a group with as many elements as the finite set acted on is
regular**: every point stabiliser is trivial. The index of a point stabiliser is the number of
points, by `MulAction.index_stabilizer_of_transitive`, so the stabiliser has one element. -/
theorem stabilizer_eq_bot_of_natCard_eq [Finite X] (h : Nat.card G = Nat.card X) (x : X) :
    stabilizer G x = ⊥ := by
  have : Nonempty X := ⟨x⟩
  have hmul := (stabilizer G x).card_mul_index
  rw [index_stabilizer_of_transitive G x, h] at hmul
  exact Subgroup.eq_bot_of_card_eq _ ((mul_eq_right₀ Nat.card_pos.ne').mp hmul)

variable {G} in
/-- In a transitive action of a group with as many elements as the finite set acted on, an
element fixing a point is the identity. -/
theorem eq_one_of_natCard_eq_of_smul_eq_self [Finite X] (h : Nat.card G = Nat.card X) {g : G}
    {x : X} (hgx : g • x = x) : g = 1 :=
  Subgroup.mem_bot.mp (stabilizer_eq_bot_of_natCard_eq h x ▸ mem_stabilizer_iff.mpr hgx)

/-- A transitive subgroup of a subgroup acting freely and faithfully is that whole subgroup. On the
empty type every subgroup is transitive and free, and only the trivial subgroup is faithful. -/
theorem eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul
    {G X : Type*} [Group G] [MulAction G X] {K L : Subgroup G} (hKL : K ≤ L)
    [IsPretransitive K X] [IsCancelSMul L X] [FaithfulSMul L X] : K = L := by
  refine le_antisymm hKL fun g hg ↦ ?_
  obtain hX | ⟨⟨a⟩⟩ := isEmpty_or_nonempty X
  · obtain rfl : g = 1 :=
      Subtype.mk_eq_mk.mp (eq_of_smul_eq_smul (m₁ := (⟨g, hg⟩ : L)) (m₂ := 1) hX.elim)
    exact K.one_mem
  · obtain ⟨k, hk⟩ := exists_smul_eq K a (g • a)
    obtain rfl : (k : G) = g :=
      Subtype.mk_eq_mk.mp (IsCancelSMul.right_cancel (⟨k, hKL k.property⟩ : L) ⟨g, hg⟩ a hk)
    exact k.property

end TauCeti

namespace Finset

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] [Fintype G] [Fintype X]
  [DecidableEq X]

/-- **Double counting for a transitive action.** For a transitive action of a finite group `G` on
a finite type `X`, a finite set `t ⊆ X` and a point `x`, `|X| · #{g | g • x ∈ t} = |G| · |t|`.
The number of group elements sending `x` into `t` is independent of `x`. Equivalently, the
group-indexed inverse translates `g⁻¹ • t` cover every point equally often, counting repeated
translates with multiplicity.

Generalizes B. Braams's `card_filter_iso_apply_mem` and `exists_card_filter_iso_apply_eq` in
lean-ASGT, <https://github.com/bjbraams/lean-ASGT>, file
`ASGT/CocliquesColouringsAndTheta/Colouring.lean`. -/
theorem card_mul_card_filter_smul_mem (t : Finset X) (x : X) :
    Fintype.card X * #{g : G | g • x ∈ t} = Fintype.card G * #t := by
  have hcount := TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer
    (G := G) x (S := (t : Set X)) (by simp [orbit_eq_univ])
  have hc : #{g : G | g • x ∈ t} = #t * Nat.card (stabilizer G x) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcount
  have hstab := (stabilizer G x).index_mul_card
  rw [index_stabilizer_of_transitive G x, Nat.card_eq_fintype_card (α := X),
    Nat.card_eq_fintype_card (α := G)] at hstab
  calc
    Fintype.card X * #{g : G | g • x ∈ t} =
        Fintype.card X * (#t * Nat.card (stabilizer G x)) := by rw [hc]
    _ = (Fintype.card X * Nat.card (stabilizer G x)) * #t := by ac_rfl
    _ = Fintype.card G * #t := by rw [hstab]

omit [Fintype G] in
/-- **Double counting for a transitive action on two finite sets** (Godsil–Royle, *Algebraic
Graph Theory*, Lemma 3.6.2, after Babai 1979). If every translate `g • C` meets `B` in at least
`k` points, then `k * |X| ≤ |B| * |C|`. -/
theorem mul_card_le_card_mul_card_of_forall_le_card_inter {k : ℕ} (B C : Finset X)
    (h : ∀ g : G, k ≤ #(B ∩ g • C)) :
    k * Fintype.card X ≤ #B * #C := by
  classical
  let H : Subgroup (Equiv.Perm X) := (MulAction.toPermHom G X).range
  have : Fintype H := Fintype.ofFinite H
  have : IsPretransitive H X := ⟨fun x y ↦ by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨⟨MulAction.toPermHom G X g, g, rfl⟩, by
      simp only [Subgroup.smul_def, Equiv.Perm.smul_def, MulAction.toPermHom_apply,
        MulAction.toPerm_apply]⟩⟩
  have hH : ∀ σ : H, k ≤ #(B ∩ σ • C) := by
    rintro ⟨_, g, rfl⟩
    have hsmul : (⟨MulAction.toPermHom G X g, g, rfl⟩ : H) • C = g • C := by
      ext x
      simp only [mem_smul_finset, Subgroup.smul_def, Equiv.Perm.smul_def,
        MulAction.toPermHom_apply, MulAction.toPerm_apply]
    rw [hsmul]
    exact h g
  -- Count triples `(σ, x, y)` with `x ∈ B`, `y ∈ C`, and `σ • y = x`.
  let T : Finset (H × X × X) := {t | t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.1 • t.2.2 = t.2.1}
  have h1 : k * Fintype.card H ≤ #T := by
    rw [card_eq_sum_card_fiberwise (f := fun t : H × X × X ↦ t.1) (t := univ)
      fun _ _ ↦ mem_univ _]
    have hfib : ∀ σ ∈ (univ : Finset H), k ≤ #{t ∈ T | t.1 = σ} := by
      intro σ _
      refine (hH σ).trans (card_le_card_of_injOn (fun x ↦ (σ, x, σ⁻¹ • x)) ?_ ?_)
      · intro x hx
        rw [mem_coe, mem_inter] at hx
        obtain ⟨hxB, hxC⟩ := hx
        obtain ⟨y, hy, hyx⟩ := mem_smul_finset.1 hxC
        simp only [mem_coe, mem_filter, T, mem_univ, true_and]
        have hyx' : σ⁻¹ • x = y := by rw [← hyx, inv_smul_smul]
        exact ⟨⟨hxB, hyx' ▸ hy, smul_inv_smul σ x⟩, trivial⟩
      · intro x _ y _ hxy
        exact congrArg (fun t : H × X × X ↦ t.2.1) hxy
    calc k * Fintype.card H = ∑ _σ ∈ (univ : Finset H), k := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hfib
  have h2 : #T * Fintype.card X ≤ #B * #C * Fintype.card H := by
    have hT : #T = ∑ y ∈ C, #{σ : H | σ • y ∈ B} := by
      rw [card_eq_sum_card_fiberwise (f := fun t : H × X × X ↦ t.2.2) (t := C) ?_]
      · refine sum_congr rfl fun y hy ↦ ?_
        refine card_nbij' (fun t ↦ t.1) (fun σ ↦ (σ, σ • y, y)) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_filter, T, mem_univ, true_and] at ht ⊢
          rw [← ht.2, ht.1.2.2]
          exact ht.1.1
        · intro σ hσ
          simp only [mem_coe, mem_filter, T, mem_univ, true_and] at hσ ⊢
          exact ⟨⟨hσ, hy, trivial⟩, trivial⟩
        · intro t ht
          simp only [mem_coe, mem_filter, T, mem_univ, true_and] at ht
          exact Prod.ext rfl (Prod.ext (ht.2 ▸ ht.1.2.2) ht.2.symm)
        · intro σ _
          rfl
      · intro t ht
        simp only [mem_coe, T, mem_filter, mem_univ, true_and] at ht
        exact mem_coe.2 ht.2.1
    rw [hT, sum_mul]
    have hfib' (y : X) : #{σ : H | σ • y ∈ B} * Fintype.card X = Fintype.card H * #B := by
      rw [mul_comm]
      exact card_mul_card_filter_smul_mem (G := H) B y
    rw [sum_congr rfl (fun y _ ↦ hfib' y), sum_const, smul_eq_mul]
    exact le_of_eq (by ac_rfl)
  have hHpos : 0 < Fintype.card H := Fintype.card_pos_iff.2 ⟨1⟩
  have := Nat.mul_le_mul_right (Fintype.card X) h1
  rw [mul_assoc] at this
  have h3 := this.trans h2
  have h4 : Fintype.card H * (k * Fintype.card X) ≤ Fintype.card H * (#B * #C) := by
    calc Fintype.card H * (k * Fintype.card X) = k * (Fintype.card H * Fintype.card X) :=
          mul_left_comm _ _ _
      _ ≤ #B * #C * Fintype.card H := h3
      _ = Fintype.card H * (#B * #C) := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h4 hHpos

end Finset

namespace MonoidHom

open Equiv

variable {G X : Type*} [Group G]

/-- The image of a permutation representation is transitive exactly when every point is
reached from a fixed base point. -/
theorem isPretransitive_range_iff (ρ : G →* Perm X) (a : X) :
    IsPretransitive ρ.range X ↔ ∀ x, ∃ g, ρ g a = x := by
  rw [isPretransitive_iff_base a]
  refine forall_congr' fun x => ⟨?_, ?_⟩
  · rintro ⟨⟨_, g, rfl⟩, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨ρ g, g, rfl⟩, hg⟩

/-- **A generator of a cyclic group acts as one cycle in every transitive permutation
representation.** If `g` generates `G` and the image of `ρ : G →* Perm X` acts transitively,
then `ρ g` is a cycle on all of `X`. Stating this with `Equiv.Perm.IsCycleOn` rather than
`Equiv.Perm.IsCycle` keeps it true when `X` has at most one point, where `ρ g` is the identity. -/
theorem isCycleOn_apply_of_zpowers_eq_top (ρ : G →* Perm X)
    (hρ : IsPretransitive ρ.range X) {g : G} (hg : Subgroup.zpowers g = ⊤) :
    (ρ g).IsCycleOn Set.univ := by
  refine ⟨(ρ g).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := hρ.exists_smul_eq x y
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ((Subgroup.eq_top_iff' _).mp hg a)
  exact ⟨k, by simpa [Subgroup.smul_def] using ha⟩

/-- **Orbit-stabiliser for a transitive permutation representation** `ρ : G →* Perm X`: the coset
space of the point stabiliser `ρ⁻¹ (stabilizer x)` is `X`, the coset of `g` corresponding to
`ρ g x`. This is `TauCeti.quotientStabilizerEquiv` for the action of `G` on `X` through `ρ`. -/
noncomputable def quotientComapStabilizerEquiv (ρ : G →* Perm X) (hρ : IsPretransitive ρ.range X)
    (x : X) : G ⧸ (stabilizer (Perm X) x).comap ρ ≃ X :=
  letI := MulAction.compHom X ρ
  haveI : IsPretransitive G X := ⟨fun y z => by
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := hρ.exists_smul_eq y z
    exact ⟨g, hg⟩⟩
  -- Under `MulAction.compHom`, `g • x` is `ρ g • x` by definition, so the two stabilisers agree
  -- elementwise by `rfl`.
  (Subgroup.quotientEquivOfEq (by ext; rfl)).trans (TauCeti.quotientStabilizerEquiv G x)

/-- The computation rule for `MonoidHom.quotientComapStabilizerEquiv`: the coset of `g` goes to
`ρ g x`. -/
@[simp]
theorem quotientComapStabilizerEquiv_mk (ρ : G →* Perm X) (hρ : IsPretransitive ρ.range X)
    (x : X) (g : G) : quotientComapStabilizerEquiv ρ hρ x (QuotientGroup.mk g) = ρ g x := by
  rw [quotientComapStabilizerEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    TauCeti.quotientStabilizerEquiv_mk]
  rfl

/-- The identification of the coset space with `X` carries left multiplication by `g` to `ρ g`. -/
@[simp]
theorem quotientComapStabilizerEquiv_smul (ρ : G →* Perm X) (hρ : IsPretransitive ρ.range X)
    (x : X) (g : G) (q : G ⧸ (stabilizer (Perm X) x).comap ρ) :
    quotientComapStabilizerEquiv ρ hρ x (g • q) = ρ g (quotientComapStabilizerEquiv ρ hρ x q) := by
  induction q using QuotientGroup.induction_on with
  | H g' => simp [Perm.mul_apply]

end MonoidHom
