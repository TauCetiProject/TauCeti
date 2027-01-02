/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.GroupAction.ConjAct.Conjugators
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Conjugacy-class operations, class sizes and centralizer orders

Inversion of a group is compatible with conjugacy: `x` and `y` are conjugate exactly when `x⁻¹` and
`y⁻¹` are (`TauCeti.isConj_inv_iff`). So inversion descends to the conjugacy classes, where it is an
involution, recorded here as an `InvolutiveInv (ConjClasses G)` instance; `C⁻¹` is the class of the
inverses of the members of `C`, and it has the same size as `C`. A class fixed by this involution is
a **real** class (`TauCeti.IsRealClass`).

Powering likewise commutes with conjugation, so for a **monoid** `M` it too descends to the
conjugacy classes: `ConjClasses.pow C j`, written `C ^ j`, is the class of the `j`-th powers of
the members of `C`.

The size of a conjugacy class is the index of the centralizer
of any of its members, and so divides the order of the group: the orbit-stabilizer theorem for the
conjugation action. Centralizer orders are preserved by multiplicative equivalences and by
conjugacy, with no finiteness assumption.

## Main statements

* `TauCeti.isConj_inv_iff`: conjugacy is inherited by inverses in both directions.
* `IsConj.zpow`: conjugacy is preserved by integer powers in a group.
* `MulEquiv.natCard_centralizer_apply`: multiplicative equivalences preserve centralizer orders.
* `IsConj.natCard_centralizer_eq`: conjugate elements have the same centralizer order.
* `ConjClasses.natCard_centralizer_out`: a class representative has the original centralizer order.
* `ConjClasses.inv_mk`: the inverse of the class of `g` is the class of `g⁻¹`.
* `ConjClasses.conj_mem_carrier` and `ConjClasses.conj_inv_mem_carrier`: a conjugacy class is
  closed under conjugation.
* `TauCeti.IsRealClass`: a class containing an element conjugate to its own inverse, with
  `TauCeti.isRealClass_iff_inv_eq` identifying it with being fixed by inversion.
* `ConjClasses.ncard_carrier_inv` and `ConjClasses.card_carrier_inv`: a conjugacy
  class and its inverse have the same size, in `Set.ncard` and in `Nat.card` form.
* `ConjClasses.bijOn_out_conj`: conjugating by coset representatives of the centralizer runs once
  through a conjugacy class.
* `ConjClasses.ncard_carrier_mk` and `ConjClasses.card_carrier_mk`: the size of a
  conjugacy class is the index of the centralizer of any of its members, in `Set.ncard` and in
  `Nat.card` form.
* `IsConj.natCard_conj_mul_natCard_carrier`: the number of elements conjugating `g` to a given
  conjugate, times the size of the class of `g`, is the order of the group.
* `ConjClasses.ncard_carrier_mk_prod` and `ConjClasses.card_carrier_mk_prod`: the class of
  `(g, h)` in a product of groups has the product of the sizes of the classes of `g` and `h`, in
  `Set.ncard` and in `Nat.card` form.
* `ConjClasses.card_carrier_mk_pow`: a power coprime to the order of an element preserves the
  size of its conjugacy class.
* `ConjClasses.ncard_carrier_mk_of_mem_center`: the class of a central element is a single
  point.
* `ConjClasses.card_carrier_mul_orderOf_dvd`: the class size times the order of a member
  divides the order of the group, so the quotient below is an exact ratio.
* `ConjClasses.card_div_card_carrier_mul_orderOf_pos`: for a finite group that ratio is positive.
* `ConjClasses.card_div_card_carrier_mul_orderOf_eq_card_centralizer_div_orderOf`: that
  quotient equals the order of the centralizer divided by the order of the member.
* `ConjClasses.one_div_orderOf_div_card_div_card_carrier_mul_orderOf`: dividing `1 / orderOf σ`
  by that quotient, in a division semiring of characteristic zero, leaves `#C / #G`.
* `ConjClasses.ncard_carrier_mk_eq_card_filter` and
  `ConjClasses.card_carrier_mk_eq_card_filter`: the size of a conjugacy class as the
  cardinality of a `Finset`, which makes it computable.
* `ConjClasses.card_carrier_dvd_card`: the size of a conjugacy class divides the order of
  the group, with `ConjClasses.card_carrier_cast_ne_zero` the consequence that the size of
  a class is nonzero in any semiring where the group order is, and
  `ConjClasses.card_carrier_div_card_ne_zero` the nonvanishing of `#C / #G` for a finite group.
* `ConjClasses.mem_carrier_iff_of_isConj`: conjugate elements lie in the same conjugacy classes.
* `ConjClasses.mk_out`: the class of the chosen representative of a class is that class.
* `ConjClasses.mk_one_eq_mk_iff`: the class of `1` contains only `1`.
* `ConjClasses.pow`: the power operation itself, with `C ^ j` its notation.
* `ConjClasses.mem_pow_iff`: an element lies in `C ^ j` exactly when it is a
  `j`-th power of a member of `C`, with `ConjClasses.mk_pow` the computation rule.
* `ConjClasses.pow_zero`, `ConjClasses.pow_one` and
  `ConjClasses.pow_mul`: the identity and composition laws for that power.
* `ConjClasses.map_mk`: the computation rule for `ConjClasses.map` on representatives,
  with `ConjClasses.map_pow` the consequence that the power is natural in the monoid, and
  `ConjClasses.carrier_map_of_surjective` the carrier of the image under a surjective
  homomorphism of groups.
* `ConjClasses.map_injective_iff`: `ConjClasses.map f` is injective exactly when `f` reflects
  conjugacy.
* `ConjClasses.map_coeHom_injective`: the conjugacy classes of units inject into the conjugacy
  classes of the monoid.
* `MulEquiv.conjClassesEquiv`: a multiplicative equivalence induces an equivalence of
  conjugacy classes, compatible with representatives, powers, inversion, composition, and
  multiplicative automorphisms acting on conjugacy classes.
* `MulEquiv.ncard_carrier_conjClassesEquiv` and `MulEquiv.card_carrier_conjClassesEquiv`: that
  equivalence preserves the size of a class, in `Set.ncard` and in `Nat.card` form.
* `MulEquiv.ncard_carrier_mk_apply` and `MulEquiv.card_carrier_mk_apply`: a multiplicative
  equivalence preserves the size of the conjugacy class of an element.
* `MulEquiv.isConj_apply_iff`: a multiplicative equivalence preserves and reflects conjugacy.
* `MulAut.smul_conjClasses_mk`: an automorphism acts on a conjugacy class by
  mapping its representative; inner automorphisms fix every class.
* `ConjClasses.mk_ne_mk_of_orderOf_ne`: elements of different orders lie in different conjugacy
  classes.
* `List.pairwise_not_isConj_of_nodup_map`: a list on which a class invariant takes pairwise
  distinct values is pairwise nonconjugate.
* `Subgroup.eq_centralizer_of_card_le_card_mul_ncard`,
  `Subgroup.index_centralizer_eq_ncard_of_card_le_card_mul_ncard` and
  `ConjClasses.carrier_mk_eq_of_card_le_card_mul_ncard`: a subgroup `H` of the centralizer of `x`
  and a set `s` of conjugates of `x` with `|G| ≤ |H| · |s|` are the centralizer and the class
  of `x`.

The automorphism action lemmas are in the `MulAut` namespace, so dot notation applies:
`φ.smul_conjClasses_mk x` computes on a representative,
`φ.smul_conjClasses_pow C n` handles powers, and
`φ.smul_conjClasses_inv C` handles inversion.
The representative and power formulas apply to monoids; the inversion formula and
triviality of the inner action require a group.

## Implementation notes

The inversion is an instance rather than a plain function so that the notation `C⁻¹`, the
involutivity lemma `inv_inv` and the reindexing equivalence `Equiv.inv` are all available for
conjugacy classes. Powering is instead a named definition `ConjClasses.pow` with a `Pow` instance
delegating to it, so that `C.pow j` and the notation `C ^ j` are the same function;
the lemmas below are all stated in the `^` form. There is still no
multiplication on `ConjClasses M` — `Pow (ConjClasses M) ℕ` is a bare power operation, not the
`npow` field of a monoid structure, and none of the lemmas here presuppose one.

The classes `C ^ j` are what the von Mangoldt sums of the Chebotarev density theorem range over.
A `private` regression `pow_two_cyclicFour` checks the power operation in the cyclic group of
order four: a group of exponent two has no proper nonidentity square, so it cannot separate a
correct power operation from one that collapses to the identity. This operation is *not* adapted
from the Birkbeck–Brasca `chebotarev-density` development, which works with `ConjClasses.mk` and
`Subgroup.zpowers` directly and never forms `C ^ j`.

The two arithmetic statements concern the quotient `#G / (#C * orderOf σ)`. The first says the
division is exact — `#C` is the index of the centralizer of `σ`, and `orderOf σ` divides that
centralizer's order, so their product divides `#G` — and the second evaluates the quotient as the
centralizer's order over `orderOf σ`. Neither asserts that either side counts anything; a caller
wanting a cardinality interpretation must supply it.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- Conjugacy is inherited by inverses in both directions.

Not `@[simp]`: Mathlib's `isConj_iff` is itself `simp`, so the left-hand side simplifies to
`∃ c, c * x⁻¹ * c⁻¹ = y⁻¹` and the simp normal form linter rejects the pair. -/
theorem isConj_inv_iff {x y : G} : IsConj x⁻¹ y⁻¹ ↔ IsConj x y := by
  simp only [IsConj, SemiconjBy.inv_right_iff]

/-- **Inversion of conjugacy classes.** Inversion of the group respects conjugacy, so it descends
to the conjugacy classes; there it is an involution, because it is one on the group. -/
instance instInvolutiveInvConjClasses : InvolutiveInv (ConjClasses G) where
  inv := Quotient.lift (fun g => ConjClasses.mk g⁻¹) fun _ _ h =>
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_inv_iff.mpr h)
  inv_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    exact congrArg ConjClasses.mk (inv_inv g)

end TauCeti

namespace IsConj

/-- Units are conjugate in the group of units exactly when they are conjugate in the
underlying monoid. -/
@[simp]
theorem units_val_iff {M : Type*} [Monoid M] {a b : Mˣ} : IsConj (a : M) (b : M) ↔ IsConj a b :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨toUnits c, SemiconjBy.units_val_iff.mp hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.val, SemiconjBy.units_val_iff.mpr hc⟩⟩

/-- Conjugacy is preserved by integer powers in a group. -/
theorem zpow {G : Type*} [Group G] {a b : G} (z : ℤ) : IsConj a b → IsConj (a ^ z) (b ^ z)
  | ⟨c, hc⟩ => ⟨c, hc.zpow_right z⟩

end IsConj

/-- A homomorphism is nontrivial on every element of a conjugacy class exactly when it is
nontrivial on a representative. -/
theorem MonoidHom.forall_mem_conjClasses_mk_map_ne_one_iff {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (x : M) : (∀ y ∈ (ConjClasses.mk x).carrier, f y ≠ 1) ↔ f x ≠ 1 := by
  refine ⟨fun h ↦ h _ ConjClasses.mem_carrier_mk, ?_⟩
  intro h y hy he
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy
  have hc := f.map_isConj hy
  rw [he, isConj_one_right] at hc
  exact h hc

namespace ConjClasses

variable {G : Type*} [Group G]

/-- The inverse of the conjugacy class of `g` is the conjugacy class of `g⁻¹`. -/
@[simp]
theorem inv_mk (g : G) : (ConjClasses.mk g)⁻¹ = ConjClasses.mk g⁻¹ :=
  (rfl)

/-- The class of the identity is its own inverse. -/
@[simp]
theorem inv_one : (1 : ConjClasses G)⁻¹ = 1 := by
  rw [one_eq_mk_one, inv_mk, _root_.inv_one]

/-- An element lies in the inverse of a conjugacy class exactly when its inverse lies in the
class. -/
@[simp]
theorem mem_carrier_inv_iff {C : ConjClasses G} {x : G} :
    x ∈ (C⁻¹).carrier ↔ x⁻¹ ∈ C.carrier := by
  rw [mem_carrier_iff_mk_eq, mem_carrier_iff_mk_eq, ← inv_mk, inv_eq_iff_eq_inv]

/-- A conjugacy class is closed under conjugation. -/
theorem conj_mem_carrier {C : ConjClasses G} {x : G} (hx : x ∈ C.carrier) (h : G) :
    h * x * h⁻¹ ∈ C.carrier := by
  rw [mem_carrier_iff_mk_eq] at hx ⊢
  exact (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h, rfl⟩)).symm.trans hx

/-- A conjugacy class is closed under conjugation by an inverse. -/
theorem conj_inv_mem_carrier {C : ConjClasses G} {x : G} (hx : x ∈ C.carrier) (h : G) :
    h⁻¹ * x * h ∈ C.carrier := by
  simpa using conj_mem_carrier hx h⁻¹

/-- **A conjugacy class and its inverse have the same size**, inversion of the group restricting to
a bijection between them.

This is the `Set.ncard` form, which is the simp normal form: Mathlib's `Nat.card_coe_set_eq` is
itself `simp`. See `ConjClasses.card_carrier_inv` for the `Nat.card` form. -/
@[simp]
theorem ncard_carrier_inv (C : ConjClasses G) :
    Set.ncard (C⁻¹).carrier = Set.ncard C.carrier :=
  Nat.card_congr ((Equiv.inv G).subtypeEquiv fun _ => mem_carrier_inv_iff)

/-- **A conjugacy class and its inverse have the same size**, in `Nat.card` form.

Not `@[simp]`: Mathlib's `Nat.card_coe_set_eq` is itself `simp`, so the left-hand side simplifies
to `(C⁻¹).carrier.ncard` and the simp normal form linter rejects the pair; that normalized form is
`ConjClasses.ncard_carrier_inv`. -/
theorem card_carrier_inv (C : ConjClasses G) : Nat.card (C⁻¹).carrier = Nat.card C.carrier :=
  ncard_carrier_inv C

/-- Conjugating `g` by representatives of the left cosets of its centralizer runs once through the
conjugacy class of `g`. The centralizer is given as a subgroup `H` with a proof that it is the
centralizer, so that the lemma applies to other descriptions of it. -/
theorem bijOn_out_conj {g : G} {H : Subgroup G} (hH : H = Subgroup.centralizer {g}) :
    Set.BijOn (fun q : G ⧸ H ↦ q.out * g * q.out⁻¹) Set.univ (ConjClasses.mk g).carrier := by
  subst hH
  have hconj (x y : G) : x * g * x⁻¹ = y * g * y⁻¹ ↔
      (x : G ⧸ Subgroup.centralizer {g}) = y := by
    rw [QuotientGroup.eq, Subgroup.mul_mem_centralizer_singleton_iff, inv_inv]
  refine ⟨fun q _ ↦ ?_, fun q _ q' _ h ↦ ?_, fun x hx ↦ ?_⟩
  · exact mem_carrier_iff_mk_eq.2 (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨q.out, rfl⟩).symm)
  · simpa using (hconj _ _).1 h
  · obtain ⟨y, rfl⟩ := isConj_iff.1 (mk_eq_mk_iff_isConj.1 (mem_carrier_iff_mk_eq.1 hx)).symm
    exact ⟨y, Set.mem_univ _, (hconj _ _).2 (QuotientGroup.out_eq' _)⟩

/-- **The size of a conjugacy class is the index of the centralizer of any of its members.** The
class is the orbit of `g` under the conjugation action and the centralizer is the stabilizer, so
this is the orbit-stabilizer theorem. -/
theorem ncard_carrier_mk (g : G) :
    (ConjClasses.mk g).carrier.ncard = (Subgroup.centralizer {g}).index := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, ← MulAction.index_stabilizer,
    Subgroup.centralizer_eq_comap_stabilizer]
  exact ((MulAction.stabilizer (ConjAct G) g).index_comap_of_surjective
    (f := ConjAct.toConjAct.toMonoidHom) ConjAct.toConjAct.surjective).symm

/-- **The conjugacy class of a central element is a single point**: nothing moves it. -/
@[simp]
theorem ncard_carrier_mk_of_mem_center {M : Type*} [Monoid M] {g : M}
    (hg : g ∈ Submonoid.center M) : (ConjClasses.mk g).carrier.ncard = 1 := by
  refine Set.ncard_eq_one.mpr ⟨g, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_carrier_mk, ?_⟩⟩
  intro x hx
  exact (mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp hx)).eq_of_right_mem_center hg

/-- **The size of a conjugacy class is the index of the centralizer of any of its members**, in
`Nat.card` form.

Not `@[simp]`: Mathlib's `Nat.card_coe_set_eq` is itself `simp`, so the left-hand side simplifies
to `(ConjClasses.mk g).carrier.ncard` and the simp normal form linter rejects the pair; that
normalized form is `ConjClasses.ncard_carrier_mk`. -/
theorem card_carrier_mk (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index := by
  rw [Nat.card_coe_set_eq, ncard_carrier_mk]

/-- **Counting conjugators**: if `g` and `h` are conjugate, the elements `x` with `x * g * x⁻¹ = h`
form a coset of the centralizer of `g`, so their number times the size of the conjugacy class of `g`
is the order of the group. -/
theorem _root_.IsConj.natCard_conj_mul_natCard_carrier {g h : G} (hgh : IsConj g h) :
    Nat.card {x : G // x * g * x⁻¹ = h} * Nat.card (ConjClasses.mk g).carrier = Nat.card G := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hgh
  rw [← Nat.card_congr (TauCeti.centralizerEquivConjugators hc), card_carrier_mk,
    Subgroup.card_mul_index]

/-- **The size of a conjugacy class in a product is the product of the sizes.** The centralizer of
`(g, h)` in `G × H` is the product of the centralizers of `g` and `h`. See
`ConjClasses.card_carrier_mk_prod` for the `Nat.card` form. -/
theorem ncard_carrier_mk_prod {H : Type*} [Group H] (g : G) (h : H) :
    (ConjClasses.mk (g, h)).carrier.ncard =
      (ConjClasses.mk g).carrier.ncard * (ConjClasses.mk h).carrier.ncard := by
  have hcent : Subgroup.centralizer {(g, h)} =
      (Subgroup.centralizer {g}).prod (Subgroup.centralizer {h}) := by
    ext ⟨x, y⟩
    simp [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_prod, Prod.commute_iff]
  rw [ncard_carrier_mk, ncard_carrier_mk, ncard_carrier_mk, hcent, Subgroup.index_prod]

/-- **The size of a conjugacy class in a product is the product of the sizes**, in `Nat.card`
form; the `Set.ncard` form is `ConjClasses.ncard_carrier_mk_prod`. -/
theorem card_carrier_mk_prod {H : Type*} [Group H] (g : G) (h : H) :
    Nat.card (ConjClasses.mk (g, h)).carrier =
      Nat.card (ConjClasses.mk g).carrier * Nat.card (ConjClasses.mk h).carrier := by
  simpa only [Nat.card_coe_set_eq] using ncard_carrier_mk_prod g h

/-- Raising an element to a power coprime to its order preserves the size of its conjugacy class.
The statement also covers infinite groups, using `Nat.card`. -/
theorem card_carrier_mk_pow (g : G) {n : ℕ}
    (hn : (orderOf g).Coprime n) :
    Nat.card (ConjClasses.mk (g ^ n)).carrier = Nat.card (ConjClasses.mk g).carrier := by
  -- `g` and `g ^ n` generate the same cyclic subgroup, so they have the same centralizer.
  have hzpowers : Subgroup.zpowers (g ^ n) = Subgroup.zpowers g :=
    le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) n))
      (Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hn.symm))
  rw [card_carrier_mk, card_carrier_mk, ← Subgroup.centralizer_closure,
    ← Subgroup.zpowers_eq_closure, hzpowers, Subgroup.zpowers_eq_closure,
    Subgroup.centralizer_closure]

/-- **The size of a conjugacy class as a `Finset` cardinality**: the members of the class of `g`
are the elements of the monoid whose class is that of `g`, so in a finite monoid with decidable
equality the class size is a count that can be evaluated. -/
@[simp]
theorem ncard_carrier_mk_eq_card_filter {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (g : M) :
    (ConjClasses.mk g).carrier.ncard =
      {x ∈ (Finset.univ : Finset M) | ConjClasses.mk x = ConjClasses.mk g}.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_carrier_iff_mk_eq]

/-- The size of a conjugacy class as a computable `Finset` cardinality, in `Nat.card` form.
See `ncard_carrier_mk_eq_card_filter` for the `simp` normal form. -/
theorem card_carrier_mk_eq_card_filter {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (g : M) :
    Nat.card (ConjClasses.mk g).carrier =
      {x ∈ (Finset.univ : Finset M) | ConjClasses.mk x = ConjClasses.mk g}.card := by
  rw [Nat.card_coe_set_eq, ncard_carrier_mk_eq_card_filter]

/-- **The size of a conjugacy class divides the order of the group**, being the index of a
centralizer. -/
theorem card_carrier_dvd_card (C : ConjClasses G) : Nat.card C.carrier ∣ Nat.card G := by
  obtain ⟨x, rfl⟩ := exists_rep C
  exact card_carrier_mk x ▸ Subgroup.index_dvd_card _

/-- The size of a conjugacy class is nonzero in any semiring in which the order of the group is
nonzero: it divides that order. -/
theorem card_carrier_cast_ne_zero {R : Type*} [Semiring R] (C : ConjClasses G)
    (h : (Nat.card G : R) ≠ 0) : (Nat.card C.carrier : R) ≠ 0 :=
  ne_zero_of_dvd_ne_zero h (Nat.cast_dvd_cast (card_carrier_dvd_card C))

/-- The proportion `#C / #G` of a conjugacy class is nonzero in a division semiring whenever
the order of the group is nonzero there. -/
theorem card_carrier_div_card_ne_zero {R : Type*} [DivisionSemiring R]
    (C : ConjClasses G) (hG : (Nat.card G : R) ≠ 0) :
    (Nat.card C.carrier : R) / Nat.card G ≠ 0 :=
  div_ne_zero (C.card_carrier_cast_ne_zero hG) hG

end ConjClasses

/-! ### Certifying a single centralizer and its class

A subgroup `H` of the centralizer of `x` bounds the class of `x` above by `|G| / |H|`, and a set
`s` of conjugates of `x` bounds it below by `|s|`. If `|G| ≤ |H| · |s|` the bounds meet. -/

namespace Subgroup

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} {x : G} {s : Set G}

/-- **The size of a class from a subgroup of the centralizer and a set of conjugates.** If `H`
centralizes `x`, every element of `s` is conjugate to `x`, and `|G| ≤ |H| · |s|`, then the class
of `x` has exactly `|s|` elements. -/
theorem index_centralizer_eq_ncard_of_card_le_card_mul_ncard (hH : H ≤ centralizer {x})
    (hs : s ⊆ (ConjClasses.mk x).carrier) (hcard : Nat.card G ≤ Nat.card H * s.ncard) :
    (centralizer {x}).index = s.ncard := by
  refine le_antisymm ?_ ((Set.ncard_le_ncard hs).trans_eq (ConjClasses.ncard_carrier_mk x))
  have hle : Nat.card (centralizer {x}) * (centralizer {x}).index ≤
      Nat.card (centralizer {x}) * s.ncard := by
    rw [card_mul_index]
    exact hcard.trans (Nat.mul_le_mul_right _ (card_le_of_le hH))
  exact Nat.le_of_mul_le_mul_left hle Nat.card_pos

/-- **Recognizing a centralizer by its order.** If `H` centralizes `x`, every element of `s` is
conjugate to `x`, and `|G| ≤ |H| · |s|`, then `H` is the whole centralizer of `x`. In particular
the centralizer has the order of `H`. -/
theorem eq_centralizer_of_card_le_card_mul_ncard (hH : H ≤ centralizer {x})
    (hs : s ⊆ (ConjClasses.mk x).carrier) (hcard : Nat.card G ≤ Nat.card H * s.ncard) :
    H = centralizer {x} := by
  have hindex := index_centralizer_eq_ncard_of_card_le_card_mul_ncard hH hs hcard
  have hpos : 0 < s.ncard := hindex.symm.trans_gt (Nat.pos_of_ne_zero index_ne_zero_of_finite)
  refine eq_of_le_of_card_ge hH (Nat.le_of_mul_le_mul_right ?_ hpos)
  calc Nat.card (centralizer {x}) * s.ncard = Nat.card G := by rw [← hindex, card_mul_index]
    _ ≤ Nat.card H * s.ncard := hcard

end Subgroup

namespace ConjClasses

/-- **Recognizing a conjugacy class by its size.** If `H` centralizes `x`, every element of `s`
is conjugate to `x`, and `|G| ≤ |H| · |s|`, then `s` is the whole conjugacy class of `x`. -/
theorem carrier_mk_eq_of_card_le_card_mul_ncard {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {x : G} {s : Set G}
    (hH : H ≤ Subgroup.centralizer {x}) (hs : s ⊆ (ConjClasses.mk x).carrier)
    (hcard : Nat.card G ≤ Nat.card H * s.ncard) : (ConjClasses.mk x).carrier = s :=
  (Set.eq_of_subset_of_ncard_le hs ((ncard_carrier_mk x).trans_le
    (Subgroup.index_centralizer_eq_ncard_of_card_le_card_mul_ncard hH hs hcard).le)).symm

end ConjClasses

namespace TauCeti

variable {G : Type*} [Group G]

/-- **A real conjugacy class**: one containing an element conjugate to its own inverse. -/
def IsRealClass (C : ConjClasses G) : Prop :=
  ∃ g : G, ConjClasses.mk g = C ∧ IsConj g g⁻¹

/-- **A class is real exactly when inversion fixes it.** -/
@[simp]
theorem isRealClass_iff_inv_eq {C : ConjClasses G} : IsRealClass C ↔ C⁻¹ = C := by
  constructor
  · rintro ⟨g, rfl, hg⟩
    rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
    exact hg.symm
  · intro h
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ⟨g, rfl, h.symm⟩

-- Not a `simp` lemma: `isRealClass_iff_inv_eq` and `ConjClasses.inv_mk` already rewrite the
-- left-hand side to `ConjClasses.mk g⁻¹ = ConjClasses.mk g`, so tagging it makes `simpNF` fail.
/-- The class of `g` is real exactly when `g` is conjugate to `g⁻¹`. -/
theorem isRealClass_mk_iff {g : G} : IsRealClass (ConjClasses.mk g) ↔ IsConj g g⁻¹ := by
  rw [isRealClass_iff_inv_eq, ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨IsConj.symm, IsConj.symm⟩

end TauCeti

/-! ### The size of a class against the order of a member -/

namespace ConjClasses

/-- **The size of a conjugacy class times the order of a member divides the order of the group.**

For a *finite* group this is what makes `Nat.card G / (Nat.card C.carrier * orderOf σ)` an exact
ratio rather than a truncated division, which
`card_div_card_carrier_mul_orderOf_eq_card_centralizer_div_orderOf` then evaluates. No finiteness
is assumed here: for an infinite group `Nat.card G` is `0`, and every natural number divides `0`. -/
theorem card_carrier_mul_orderOf_dvd {G : Type*} [Group G] (C : ConjClasses G) (σ : G)
    (hσ : σ ∈ C.carrier) :
    Nat.card C.carrier * orderOf σ ∣ Nat.card G := by
  rw [mem_carrier_iff_mk_eq] at hσ
  subst hσ
  obtain ⟨k, hk⟩ := (Subgroup.centralizer {σ}).orderOf_dvd_natCard
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  exact ⟨k, by rw [card_carrier_mk, mul_assoc, ← hk, Subgroup.index_mul_card]⟩

/-- **That quotient is positive.** For a finite group the class size times the order of a member
divides the group order and both are positive, so the ratio `Nat.card G / (#C.carrier * orderOf σ)`
is a positive natural number rather than a truncation to zero.

Finiteness is needed, and not only for convenience: for an infinite `G` every one of
`Nat.card G`, `Nat.card C.carrier` and `orderOf σ` may be `0`, and the quotient is then `0 / 0`. -/
theorem card_div_card_carrier_mul_orderOf_pos {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) (σ : G) (hσ : σ ∈ C.carrier) :
    0 < Nat.card G / (Nat.card C.carrier * orderOf σ) :=
  have : Nonempty C.carrier := ⟨⟨σ, hσ⟩⟩
  Nat.div_pos (Nat.le_of_dvd Nat.card_pos (C.card_carrier_mul_orderOf_dvd σ hσ))
    (Nat.mul_pos Nat.card_pos (orderOf_pos σ))

/-- **That quotient in closed form.** Dividing the order of the group by the class size times the
order of a member leaves the order of the centralizer divided by that same order.

`hindex` is what lets the centralizer's index cancel from both sides; it holds automatically when
`G` is finite. The statement is an equality of `Nat.div` values, and no more: for a finite `G` both
divisions are exact and it reads as an equality of ratios, but `hindex` alone does not give that.
An infinite abelian group with an element of infinite order satisfies `hindex` while `Nat.card G`,
the centralizer's cardinality and `orderOf σ` are all `0`, and the identity is then `0 / 0`. -/
theorem card_div_card_carrier_mul_orderOf_eq_card_centralizer_div_orderOf {G : Type*} [Group G]
    (C : ConjClasses G) (σ : G) (hσ : σ ∈ C.carrier)
    (hindex : (Subgroup.centralizer {σ}).index ≠ 0) :
    Nat.card G / (Nat.card C.carrier * orderOf σ)
      = Nat.card (Subgroup.centralizer {σ}) / orderOf σ := by
  rw [mem_carrier_iff_mk_eq] at hσ
  subst hσ
  rw [card_carrier_mk, ← Subgroup.index_mul_card (Subgroup.centralizer {σ}),
    Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hindex)]

/-- **Dividing `1 / orderOf σ` by that quotient leaves `#C / #G`.** Since
`#C.carrier * orderOf σ` divides `#G`, the quotient casts to the exact ratio, and in a division
semiring of characteristic zero
`(1 / orderOf σ) / (#G / (#C.carrier * orderOf σ)) = #C.carrier / #G`.
For infinite groups both sides vanish because `Nat.card G = 0`. -/
theorem one_div_orderOf_div_card_div_card_carrier_mul_orderOf {G : Type*} [Group G]
    {K : Type*} [DivisionSemiring K] [CharZero K] (C : ConjClasses G) (σ : G)
    (hσ : σ ∈ C.carrier) :
    (1 / orderOf σ : K) / ((Nat.card G / (Nat.card C.carrier * orderOf σ) : ℕ) : K) =
      Nat.card C.carrier / Nat.card G := by
  cases finite_or_infinite G with
  | inl h =>
      have : Nonempty C.carrier := ⟨⟨σ, hσ⟩⟩
      have hC : (Nat.card C.carrier : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hord : (orderOf σ : K) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos σ).ne'
      rw [Nat.cast_div (C.card_carrier_mul_orderOf_dvd σ hσ)
        (by push_cast; exact mul_ne_zero hC hord)]
      push_cast
      -- Natural-number casts commute, so `orderOf σ` cancels without commutativity of `K`.
      rw [div_div_eq_mul_div, (Nat.cast_commute (Nat.card C.carrier) (orderOf σ : K)).eq, one_div,
        inv_mul_cancel_left₀ hord]
  | inr h => simp [Nat.card_eq_zero_of_infinite]

/-- Conjugate elements lie in the same conjugacy classes. -/
theorem mem_carrier_iff_of_isConj {M : Type*} [Monoid M] {a b : M} {C : ConjClasses M}
    (h : IsConj a b) : a ∈ C.carrier ↔ b ∈ C.carrier := by
  rw [mem_carrier_iff_mk_eq, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj.mpr h]

/-- The class of the chosen representative of a conjugacy class is that class. -/
@[simp]
theorem mk_out {M : Type*} [Monoid M] (C : ConjClasses M) : ConjClasses.mk C.out = C :=
  -- `ConjClasses M` is the quotient by `IsConj.setoid M`, whose class map is `ConjClasses.mk`.
  Quotient.out_eq C

/-- The class of `1` is the class of `x` exactly when `x = 1`. -/
@[simp]
theorem mk_one_eq_mk_iff {M : Type*} [Monoid M] {x : M} :
    ConjClasses.mk 1 = ConjClasses.mk x ↔ x = 1 := by
  rw [mk_eq_mk_iff_isConj, isConj_one_right]

/-! ### Powers of a conjugacy class -/

variable {M : Type*} [Monoid M]

/-- **The `j`-th power of a conjugacy class.** Powering respects conjugacy (`IsConj.pow`), so it
descends to the conjugacy classes of a monoid: `C.pow j` is the class of the `j`-th powers of the
members of `C`. The `Pow` instance below spells it `C ^ j`, which is the form every lemma here
is stated in. -/
def pow (C : ConjClasses M) (j : ℕ) : ConjClasses M :=
  Quotient.map (· ^ j) (fun _ _ h ↦ IsConj.pow j h) C

instance instPowNat : Pow (ConjClasses M) ℕ :=
  ⟨pow⟩

/-- The `j`-th power of the class of `a` is the class of `a ^ j`. -/
@[simp]
theorem mk_pow (a : M) (j : ℕ) : ConjClasses.mk a ^ j = ConjClasses.mk (a ^ j) := by
  -- `pow` is sealed, so this is no longer `rfl`: a theorem exported from this module may only
  -- unfold exposed definitions. Go through `pow`'s equation lemma, after which the statement is
  -- exactly `Quotient`'s computation rule for `Quotient.map`.
  change pow (ConjClasses.mk a) j = ConjClasses.mk (a ^ j)
  rw [pow]
  exact Quotient.map_mk _ _ _

/-- An element lies in `C ^ j` exactly when it is a `j`-th power of a member of `C`. -/
@[simp]
theorem mem_pow_iff {C : ConjClasses M} {τ : M} {j : ℕ} :
    τ ∈ (C ^ j).carrier ↔ ∃ σ ∈ C.carrier, σ ^ j = τ := by
  obtain ⟨a, rfl⟩ := exists_rep C
  simp only [mk_pow, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj]
  refine ⟨fun h ↦ ?_, fun ⟨σ, ⟨c, hc⟩, hσ⟩ ↦ hσ ▸ ⟨c, hc.pow_right j⟩⟩
  -- Conjugating `a` by the unit carrying `a ^ j` to `τ` gives a member of `C` whose `j`-th power
  -- is `τ`.
  obtain ⟨c, hc⟩ := h.symm
  exact ⟨c * a * ↑c⁻¹, IsConj.symm ⟨c, Units.mk_semiconjBy c a⟩,
    by rw [Units.conj_pow, hc.eq, Units.mul_inv_cancel_right]⟩

/-- The zeroth power of any conjugacy class is the class of `1`. -/
@[simp]
theorem pow_zero (C : ConjClasses M) : C ^ 0 = 1 := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, _root_.pow_zero, ← one_eq_mk_one]

/-- The first power of a conjugacy class is the class itself. -/
@[simp]
theorem pow_one (C : ConjClasses M) : C ^ 1 = C := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, _root_.pow_one]

/-- Iterated powers compose: raising `C ^ i` to the `j`-th power gives `C ^ (i * j)`. Tagged
`@[simp]` because the single power is the normal form: it rewrites towards `C ^ (i * j)`, which
is the direction the rest of this API (`pow_zero`, `pow_one`, `mk_pow`) already normalises to.
Note this is the mirror image of Mathlib's root-level `pow_mul`, which orients the equation the
other way for monoid elements. -/
@[simp]
theorem pow_mul (C : ConjClasses M) (i j : ℕ) : (C ^ i) ^ j = C ^ (i * j) := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, mk_pow, mk_pow, _root_.pow_mul]

/-- The image of the class of `a` under `ConjClasses.map f` is the class of `f a`. -/
-- Mathlib defines `ConjClasses.map` as a `Quotient.lift` and provides no computation rule for it,
-- so this reduction is stated here once and every naturality statement below rewrites with it.
@[simp]
theorem map_mk {N : Type*} [Monoid N] (f : M →* N) (a : M) :
    map f (ConjClasses.mk a) = ConjClasses.mk (f a) := rfl

/-- The class of `a` maps to the class of `b` exactly when `b` is conjugate to `f a`. -/
theorem map_mk_eq_mk_iff_isConj {N : Type*} [Monoid N] {f : M →* N} {a : M} {b : N} :
    map f (ConjClasses.mk a) = ConjClasses.mk b ↔ IsConj b (f a) := by
  rw [map_mk, mk_eq_mk_iff_isConj, isConj_comm]

/-- A conjugacy class maps to the class of `b` exactly when `b` is conjugate to the image of the
chosen representative. -/
theorem map_eq_mk_iff_isConj_out {N : Type*} [Monoid N] {f : M →* N} {C : ConjClasses M} {b : N} :
    map f C = ConjClasses.mk b ↔ IsConj b (f C.out) := by
  rw [← map_mk_eq_mk_iff_isConj, mk_out]

/-- The map on conjugacy classes induced by a homomorphism `f` is injective exactly when `f`
reflects conjugacy. -/
theorem map_injective_iff {N : Type*} [Monoid N] {f : M →* N} :
    Function.Injective (map f) ↔ ∀ a b, IsConj (f a) (f b) → IsConj a b := by
  simp only [Function.Injective, forall_isConj, map_mk, mk_eq_mk_iff_isConj]

/-- Under a surjective homomorphism of groups, the image of a conjugacy class is the class whose
members are the images of its members. -/
theorem carrier_map_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) (C : ConjClasses G) : (map f C).carrier = f '' C.carrier := by
  obtain ⟨g, rfl⟩ := mk_surjective C
  ext x
  simp only [map_mk, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_image]
  refine ⟨fun hx => ?_, fun ⟨y, hy, hyx⟩ => hyx ▸ f.map_isConj hy⟩
  obtain ⟨z, hz⟩ := isConj_iff.mp hx.symm
  obtain ⟨w, rfl⟩ := hf z
  exact ⟨w * g * w⁻¹, (isConj_iff.mpr ⟨w, rfl⟩).symm, by rw [← hz, map_mul, map_mul, map_inv]⟩

end ConjClasses

namespace MulEquiv

variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]

/-- A multiplicative equivalence induces an equivalence of conjugacy classes. -/
def conjClassesEquiv (e : M ≃* N) : ConjClasses M ≃ ConjClasses N where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv C := by
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
    simp
  right_inv C := by
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
    simp

/-- The equivalence induced on conjugacy classes is the map induced by the underlying
multiplicative homomorphism. -/
theorem conjClassesEquiv_apply (e : M ≃* N) (C : ConjClasses M) :
    e.conjClassesEquiv C = ConjClasses.map e.toMonoidHom C := by
  rw [conjClassesEquiv]
  rfl

/-- The equivalence on conjugacy classes sends the class of a representative to the class of its
image. -/
@[simp]
theorem conjClassesEquiv_mk (e : M ≃* N) (a : M) :
    e.conjClassesEquiv (ConjClasses.mk a) = ConjClasses.mk (e a) :=
  ConjClasses.map_mk e.toMonoidHom a

/-- Equivalences on conjugacy classes respect composition of multiplicative equivalences. -/
@[simp]
theorem conjClassesEquiv_trans (e : M ≃* N) (f : N ≃* P) :
    (e.trans f).conjClassesEquiv = e.conjClassesEquiv.trans f.conjClassesEquiv := by
  ext C
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

/-- The equivalence on conjugacy classes induced by an inverse multiplicative equivalence is the
inverse equivalence. -/
@[simp]
theorem conjClassesEquiv_symm (e : M ≃* N) :
    e.symm.conjClassesEquiv = e.conjClassesEquiv.symm := by
  ext C
  rfl

/-- The inverse equivalence on conjugacy classes maps a representative by the inverse
multiplicative equivalence. -/
@[simp]
theorem conjClassesEquiv_symm_mk (e : M ≃* N) (b : N) :
    e.conjClassesEquiv.symm (ConjClasses.mk b) = ConjClasses.mk (e.symm b) := by
  rw [← conjClassesEquiv_symm, conjClassesEquiv_mk]

/-- The identity multiplicative equivalence induces the identity on conjugacy classes. -/
@[simp]
theorem conjClassesEquiv_refl :
    (refl M).conjClassesEquiv = Equiv.refl (ConjClasses M) := by
  ext C
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

/-- A multiplicative equivalence preserves and reflects conjugacy.

Not `@[simp]`: Mathlib's `isConj_iff` is itself `simp` and rewrites the left-hand side first. -/
theorem isConj_apply_iff (e : M ≃* N) {a b : M} : IsConj (e a) (e b) ↔ IsConj a b :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h, e.toMonoidHom.map_isConj⟩

end MulEquiv

namespace ConjClasses

variable {M : Type*} [Monoid M]

/-- Powering a conjugacy class is natural in the monoid. -/
@[simp]
theorem map_pow {N : Type*} [Monoid N] (f : M →* N) (C : ConjClasses M) (j : ℕ) :
    map f (C ^ j) = map f C ^ j := by
  obtain ⟨a, rfl⟩ := exists_rep C
  -- Every reduction here is named rather than left to definitional unfolding: `map_mk` computes
  -- the map on representatives, after which `mk_pow` handles both powers and `map_pow` finishes
  -- in `N`.
  rw [mk_pow, map_mk, map_mk, mk_pow, _root_.map_pow]

end ConjClasses

namespace MulEquiv

variable {M N : Type*} [Monoid M] [Monoid N]

/-- An equivalence induced on conjugacy classes commutes with powers. -/
@[simp]
theorem conjClassesEquiv_pow (e : M ≃* N) (C : ConjClasses M) (j : ℕ) :
    e.conjClassesEquiv (C ^ j) = e.conjClassesEquiv C ^ j :=
  ConjClasses.map_pow e.toMonoidHom C j

/-- An equivalence induced on conjugacy classes of groups commutes with inversion. -/
@[simp]
theorem conjClassesEquiv_inv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (C : ConjClasses G) : e.conjClassesEquiv C⁻¹ = (e.conjClassesEquiv C)⁻¹ := by
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  simp

/-- An equivalence induced on conjugacy classes preserves the size of a class: the carrier of the
image is the image of the carrier under the bijection `e`. See
`MulEquiv.card_carrier_conjClassesEquiv` for the `Nat.card` form. -/
@[simp]
theorem ncard_carrier_conjClassesEquiv (e : M ≃* N) (C : ConjClasses M) :
    (e.conjClassesEquiv C).carrier.ncard = C.carrier.ncard := by
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C
  rw [conjClassesEquiv_mk, ← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_apply_iff,
    Set.mem_image, e.injective.eq_iff, exists_eq_right]

/-- An equivalence induced on conjugacy classes preserves the size of a class, in `Nat.card` form.

Not `@[simp]`: Mathlib's `Nat.card_coe_set_eq` is itself `simp`, so the left-hand side simplifies
to `(e.conjClassesEquiv C).carrier.ncard`; that normalized form is
`MulEquiv.ncard_carrier_conjClassesEquiv`. -/
theorem card_carrier_conjClassesEquiv (e : M ≃* N) (C : ConjClasses M) :
    Nat.card (e.conjClassesEquiv C).carrier = Nat.card C.carrier := by
  simpa only [Nat.card_coe_set_eq] using ncard_carrier_conjClassesEquiv e C

/-- A multiplicative equivalence preserves the size of the conjugacy class of an element. This is
the form `MulEquiv.ncard_carrier_conjClassesEquiv` takes after `MulEquiv.conjClassesEquiv_mk`
rewrites `e.conjClassesEquiv (ConjClasses.mk a)`. See `MulEquiv.card_carrier_mk_apply` for the
`Nat.card` form. -/
@[simp]
theorem ncard_carrier_mk_apply (e : M ≃* N) (a : M) :
    (ConjClasses.mk (e a)).carrier.ncard = (ConjClasses.mk a).carrier.ncard := by
  rw [← conjClassesEquiv_mk, ncard_carrier_conjClassesEquiv]

/-- A multiplicative equivalence preserves the size of the conjugacy class of an element, in
`Nat.card` form; the `Set.ncard` form is `MulEquiv.ncard_carrier_mk_apply`. Not `@[simp]`, for the
same reason as `MulEquiv.card_carrier_conjClassesEquiv`. -/
theorem card_carrier_mk_apply (e : M ≃* N) (a : M) :
    Nat.card (ConjClasses.mk (e a)).carrier = Nat.card (ConjClasses.mk a).carrier := by
  simpa only [Nat.card_coe_set_eq] using ncard_carrier_mk_apply e a

/-- A multiplicative equivalence preserves the order of an element's centralizer.
No finiteness assumption is needed. -/
@[simp] theorem natCard_centralizer_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G) :
    Nat.card (Subgroup.centralizer {e g}) = Nat.card (Subgroup.centralizer {g}) :=
  (Nat.card_congr (e.centralizerMap (Set.image_singleton (f := e) (a := g))).toEquiv).symm

end MulEquiv

namespace IsConj

/-- Conjugate elements have centralizers of the same order. No finiteness assumption is needed. -/
theorem natCard_centralizer_eq {G : Type*} [Group G] {g h : G}
    (hgh : IsConj g h) :
    Nat.card (Subgroup.centralizer {g}) = Nat.card (Subgroup.centralizer {h}) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hgh
  simpa only [MulAut.conj_apply, hc] using ((MulAut.conj c).natCard_centralizer_apply g).symm

end IsConj

namespace ConjClasses

/-- The chosen representative of an element's class has the same centralizer order. -/
@[simp] theorem natCard_centralizer_out {G : Type*} [Group G] (g : G) :
    Nat.card (Subgroup.centralizer {(ConjClasses.mk g).out}) =
      Nat.card (Subgroup.centralizer {g}) :=
  (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk_out _)).natCard_centralizer_eq

variable {M : Type*} [Monoid M]

/-- Elements of different orders lie in different conjugacy classes, even in a monoid. -/
theorem mk_ne_mk_of_orderOf_ne {a b : M} (h : orderOf a ≠ orderOf b) :
    ConjClasses.mk a ≠ ConjClasses.mk b :=
  fun hclasses => h (mk_eq_mk_iff_isConj.mp hclasses).orderOf_eq

/-- Two units that are conjugate in the monoid `M` are conjugate in the group of units, so the
conjugacy classes of units inject into the conjugacy classes of `M`. -/
theorem map_coeHom_injective (M : Type*) [Monoid M] :
    Function.Injective (ConjClasses.map (Units.coeHom M)) :=
  map_injective_iff.mpr fun _ _ ↦ IsConj.units_val_iff.mp

/-- **A nonidentity square in the cyclic group of order four.** The generator has order four, its
class squares to the class of the element of order two, and those two classes are distinct. A group
of exponent two cannot witness this: it has no proper nonidentity square, so it cannot tell a
correct power operation from one that collapses to the identity. -/
private theorem pow_two_cyclicFour :
    orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 ∧
      ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 =
        ConjClasses.mk (Multiplicative.ofAdd (2 : ZMod 4)) ∧
      ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 4)) ≠
        ConjClasses.mk (Multiplicative.ofAdd (2 : ZMod 4)) := by
  have horder : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hsquare : Multiplicative.ofAdd (1 : ZMod 4) ^ 2 = Multiplicative.ofAdd (2 : ZMod 4) := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    norm_cast
  have horderSquare : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
    rw [← hsquare, orderOf_pow_of_dvd (by decide) (by rw [horder]; decide), horder]
  exact ⟨horder, by rw [mk_pow, hsquare],
    mk_ne_mk_of_orderOf_ne (by rw [horder, horderSquare]; decide)⟩

end ConjClasses

namespace List

/-- **Nonconjugacy from a separating class invariant.** If `f` is constant on conjugacy classes
and takes pairwise distinct values on the entries of `l`, then the entries of `l` are pairwise
nonconjugate. The invariant may be an element order, an invariant of a fixed power, a character
value, or a tuple of such values. -/
theorem pairwise_not_isConj_of_nodup_map {M α : Type*} [Monoid M] {f : M → α}
    (hf : ∀ ⦃x y : M⦄, IsConj x y → f x = f y) {l : List M} (hl : (l.map f).Nodup) :
    l.Pairwise fun x y => ¬ IsConj x y :=
  (pairwise_map.mp hl).imp fun hne hxy => hne (hf hxy)

end List

namespace TauCeti

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- An automorphism acts on conjugacy classes by mapping representatives. -/
instance instMulActionMulAutConjClasses : MulAction (MulAut G) (ConjClasses G) where
  smul φ c := ConjClasses.map φ.toMonoidHom c
  one_smul c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    -- Expose the action being constructed, so the representative formula applies.
    change ConjClasses.map (1 : MulAut G).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.mk x
    rw [ConjClasses.map_mk]
    simp
  mul_smul φ ψ c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    -- Expose the action being constructed and multiplication in `MulAut`.
    change ConjClasses.map (φ * ψ).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.map φ.toMonoidHom
        (ConjClasses.map ψ.toMonoidHom (ConjClasses.mk x))
    simp only [ConjClasses.map_mk]
    exact congrArg ConjClasses.mk (MulAut.mul_apply G φ ψ x)

end Monoid

end TauCeti

namespace MulAut

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- The automorphism action is computed on representatives. -/
@[simp]
theorem smul_conjClasses_mk (φ : MulAut G) (x : G) :
    φ • ConjClasses.mk x = ConjClasses.mk (φ x) :=
  ConjClasses.map_mk _ x

/-- The equivalence on conjugacy classes induced by an automorphism agrees with the existing
automorphism action. -/
theorem conjClassesEquiv_apply (φ : MulAut G) (C : ConjClasses G) :
    φ.conjClassesEquiv C = φ • C := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  rw [MulEquiv.conjClassesEquiv_mk, smul_conjClasses_mk]

/-- Automorphisms commute with powering conjugacy classes. -/
@[simp]
theorem smul_conjClasses_pow (φ : MulAut G) (c : ConjClasses G) (n : ℕ) :
    φ • (c ^ n) = (φ • c) ^ n :=
  ConjClasses.map_pow φ.toMonoidHom c n

end Monoid

variable [Group G]

/-- Automorphisms commute with inversion of conjugacy classes. -/
@[simp]
theorem smul_conjClasses_inv (φ : MulAut G) (c : ConjClasses G) :
    φ • c⁻¹ = (φ • c)⁻¹ := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  simp only [ConjClasses.inv_mk, smul_conjClasses_mk, map_inv]

end MulAut

namespace TauCeti

variable {G : Type*} [Group G]

/-- Inner automorphisms fix every conjugacy class. -/
@[simp]
theorem mulAut_conj_smul_conjClasses (g : G) (c : ConjClasses G) :
    MulAut.conj g • c = c := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  rw [MulAut.smul_conjClasses_mk]
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨g, (MulAut.conj_apply g x).symm⟩)).symm

end TauCeti
