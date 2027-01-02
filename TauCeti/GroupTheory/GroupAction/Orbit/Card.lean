/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Multiset.Fintype
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Orbit sizes and stabilizer-weighted orbit sums

For a group `G` acting on a type `X` with finitely many orbits, the multiset of orbit sizes
is preserved by equivariant bijections and by changes of the acting group that leave the orbits
unchanged. We measure sizes with `Nat.card`, so each infinite orbit contributes a zero.
We also compute the size of a cyclic orbit in terms of `Function.minimalPeriod` and bound the
length of a list of elements sending a point to distinct images in a finite orbit.

When `X` is finite and `f` is constant on orbits, we express `∑ₓ f x` as a sum over orbit
representatives weighted by orbit size. If these sizes are nonzero in the coefficient division
semiring, the normalized sum `|G|⁻¹ ∑ₓ f x` weights each representative by the inverse order of
its stabilizer.

By orbit–stabilizer, a point has finite orbit exactly when its stabilizer has finite index. Since
the stabilizer in a subgroup is the restriction of the ambient stabilizer, finiteness of an orbit
passes from a subgroup to any subgroup relative to which it has finite index.

## Main results

* `MulAction.natCard_orbit_zpowers`: the `Subgroup.zpowers a`-orbit of `b` has natural cardinality
  `Function.minimalPeriod (a • ·) b` (with both sides `0` for an infinite orbit).
* `MulAction.natCard_orbit_dvd_of_pow_smul`: if a generator `g` of `G` satisfies `g ^ n • x = x`,
  then the `G`-orbit size of `x` divides `n`.
* `MulAction.natCard_out_smul_eq`: for a surjective `f : H →* G` and the preimage `P` of the
  stabilizer of `x`, the cosets `i ∈ H ⧸ P` whose point `f i.out • x` satisfies a predicate are
  counted by the points of the orbit of `x` satisfying it.
* `MulAction.length_le_ncard_orbit`: a list of elements of a subset-like structure `K` with
  distinct images of `x` is no longer than the orbit of `x` under `K`, if that orbit is finite.
* `MulAction.sum_eq_sum_natCard_orbit_nsmul`: for a function constant on orbits, `∑ₓ f x` is the
  sum over the orbits of `|G • x| • f x`, each orbit represented by one of its points.
* `MulAction.natCast_natCard_orbit_ne_zero`: if `|G|` casts to a nonzero element of an additive
  monoid with one, so does the size of every `G`-orbit.
* `MulAction.inv_natCard_mul_sum_eq_sum_quotient`: for a function constant on orbits and
  nonvanishing orbit sizes in `K`, `|G|⁻¹ ∑ₓ f x` is the sum over the orbits of `|G_x|⁻¹ f x`,
  each point weighted by the inverse order of its stabilizer.

* `MulAction.natCast_natCard_orbitRelQuotient_eq_sum_inv`: the number of orbits is the sum of the
  inverse orbit sizes, and `MulAction.natCast_natCard_orbitRelQuotient_zpowers_eq_sum_inv` its
  cyclic case, the sum of the inverse minimal periods.

* `MulAction.finite_orbit_iff_finiteIndex_stabilizer`: a point has finite orbit precisely when
  its stabilizer has finite index.
* `MulAction.finite_orbit_of_isFiniteRelIndex`: finiteness of an orbit passes from a subgroup to
  a subgroup relative to which it has finite index, with
  `MulAction.finite_orbit_subgroup_iff_of_le` and
  `MulAction.finite_orbit_subgroup_iff_of_finiteIndex` the resulting equivalences.
* `MulAction.finiteIndex_stabilizer`: the stabilizer of a point with finite orbit has finite index.

* `MulAction.ncard_setOf_exists_smul_eq_and_smul_eq`: in a transitive action, the pairs in the orbit
  of `(x, y)` with a given second coordinate are as many as the points of the orbit of `x` under the
  stabilizer of `y`.
* `MulAction.ncard_orbit_stabilizer_comm`: in a transitive action on a finite set, the orbit of `y`
  under the stabilizer of `x` is as long as the orbit of `x` under the stabilizer of `y`.

* `MulAction.orbitRel.Quotient.card_orbit_ne_zero`: a finite orbit has nonzero natural cardinality.
* `MulAction.orbitRel.Quotient.card_filter_quotient_mk`: the fiber of the orbit quotient
  map has the cardinality of the corresponding orbit.

* `Equiv.map_card_orbit_eq_of_image_orbit_eq`: a bijection carrying the orbits of one action onto
  the orbits of another preserves the multiset of orbit sizes.
* `Equiv.map_card_orbit_eq_of_map_smul`: an equivariant bijection preserves the multiset of orbit
  sizes.
* `TauCeti.map_card_orbit_eq_of_orbit_eq`: two actions on the same type with the same orbits have
  the same multiset of orbit sizes.
-/

public section

open MulAction

namespace MulAction

/-- The `Subgroup.zpowers a`-orbit of `b` has `Function.minimalPeriod (a • ·) b` points. If the
orbit is infinite, then both sides are `0`. -/
@[to_additive /-- The `AddSubgroup.zmultiples a`-orbit of `b` has
`Function.minimalPeriod (a +ᵥ ·) b` points. If the orbit is infinite, then both sides are `0`. -/]
theorem natCard_orbit_zpowers {G β : Type*} [Group G] [MulAction G β] (a : G) (b : β) :
    Nat.card (orbit (Subgroup.zpowers a) b) = Function.minimalPeriod (a • ·) b :=
  (Nat.card_congr (orbitZPowersEquiv a b)).trans (Nat.card_zmod _)

/-- If `g` generates `G` and `g ^ n` fixes `x`, then the size of the `G`-orbit of `x` divides
`n`. -/
@[to_additive /-- If `g` generates `G` and `n • g` fixes `x`, then the size of the additive
`G`-orbit of `x` divides `n`. -/]
theorem natCard_orbit_dvd_of_pow_smul {G X : Type*} [Group G] [MulAction G X]
    {g : G} (hg : ∀ a, a ∈ Subgroup.zpowers g) {n : ℕ} {x : X} (hn : g ^ n • x = x) :
    Nat.card (orbit G x) ∣ n := by
  rw [← orbit_eq_of_eq_top ((Subgroup.eq_top_iff' _).2 hg), natCard_orbit_zpowers]
  exact pow_smul_eq_iff_minimalPeriod_dvd.mp hn

/-- Let `f : H →* G` be surjective and let `P ≤ H` be the preimage of the stabilizer of `x`.
Then `i ↦ f i.out • x` identifies `H ⧸ P` with the orbit of `x` (the orbit-stabilizer theorem
`MulAction.orbitEquivQuotientStabilizer` for `H` acting through `f`), so the cosets whose point
satisfies `p` are counted by the points of the orbit satisfying `p`. -/
@[to_additive
  /-- Let `f : H →+ G` be surjective and let `P ≤ H` be the preimage of the stabilizer of `x`.
  Then `i ↦ f i.out +ᵥ x` identifies `H ⧸ P` with the orbit of `x`, so the cosets whose point
  satisfies `p` are counted by the points of the orbit satisfying `p`. -/]
theorem natCard_out_smul_eq {G X H : Type*} [Group G] [MulAction G X] [Group H] (f : H →* G)
    (hf : Function.Surjective f) (x : X) {P : Subgroup H}
    (hP : ∀ γ, γ ∈ P ↔ f γ ∈ stabilizer G x) (p : X → Prop) :
    Nat.card {i : H ⧸ P // p (f i.out • x)} = Nat.card {y : X // y ∈ orbit G x ∧ p y} := by
  -- let `H` act on `X` through `f`
  let : MulAction H X := compHom X f
  obtain rfl : P = stabilizer H x :=
    Subgroup.ext fun γ ↦ (hP γ).trans (by simp only [mem_stabilizer_iff, compHom_smul_def])
  have horbit (y : X) : y ∈ orbit H x ↔ y ∈ orbit G x := by
    simp only [mem_orbit_iff, compHom_smul_def, hf.exists]
  refine Nat.card_congr (((orbitEquivQuotientStabilizer H x).symm.subtypeEquiv fun i ↦ ?_).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ orbit H x) p).trans
      (Equiv.subtypeEquivRight fun y ↦ and_congr_left' (horbit y))))
  conv_rhs => rw [← QuotientGroup.out_eq' i, orbitEquivQuotientStabilizer_symm_apply,
    compHom_smul_def]

/-- The images of `x` under a list of elements of a subset-like structure `K` lie in the orbit of
`x` under `K`, so if that orbit is finite, a list with distinct images of `x` is no longer than
it. -/
@[to_additive /-- The images of `x` under a list of elements of a subset-like structure `K` lie in
the additive orbit of `x` under `K`, so if that orbit is finite, a list with distinct images of `x`
is no longer than it. -/]
theorem length_le_ncard_orbit {G α S : Type*} [SetLike S G] [SMul G α] {K : S}
    {x : α} {R : List G} (hR : ∀ r ∈ R, r ∈ K) (hnodup : (R.map (· • x)).Nodup)
    (horbit : (orbit K x).Finite := by toFinite_tac) :
    R.length ≤ (orbit K x).ncard := by
  rw [← List.length_map (· • x)]
  refine hnodup.length_le_ncard horbit fun y hy ↦ ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  exact mem_orbit_iff.2 ⟨⟨r, hR r hr⟩, rfl⟩

/-- **Summing over the orbits.** For a function `f` constant on the orbits of a group action on
a finite type `X`, `∑ₓ f x = ∑_{orbits} |G • x| • f x`, where the right side evaluates at one
chosen point `x` of each orbit. The group need not be finite. -/
@[to_additive /-- **Summing over the orbits.** For a function `f` constant on the orbits of an
additive group action on a finite type `X`, `∑ₓ f x = ∑_{orbits} |G +ᵥ x| • f x`, where the right
side evaluates at one chosen point `x` of each orbit. The group need not be finite. -/]
theorem sum_eq_sum_natCard_orbit_nsmul {G X M : Type*} [Group G] [MulAction G X] [Fintype X]
    [Fintype (orbitRel.Quotient G X)] [AddCommMonoid M] (f : X → M)
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    ∑ x, f x = ∑ ω : orbitRel.Quotient G X, Nat.card (orbit G ω.out) • f ω.out := by
  classical
  rw [← (selfEquivSigmaOrbits G X).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hconst (y : orbit G ω.out) : f ((selfEquivSigmaOrbits G X).symm ⟨ω, y⟩) = f ω.out := by
    obtain ⟨_, g, rfl⟩ := y
    exact hf g _
  simp only [hconst, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- If the order of `G` casts to a nonzero element of `R`, so does the size of each orbit.
Indeed, `|G|` is the sum of `|G_x|` copies of `|G • x|`. -/
@[to_additive (dont_translate := R)
  /-- If the order of an additive group `G` casts to a nonzero element of `R`, so does the
  size of each orbit. -/]
theorem natCast_natCard_orbit_ne_zero {G X R : Type*} [Group G] [MulAction G X]
    [AddMonoidWithOne R] (h : (Nat.card G : R) ≠ 0) (x : X) :
    (Nat.card (orbit G x) : R) ≠ 0 := by
  intro hx
  apply h
  rw [← (stabilizer G x).card_mul_index, index_stabilizer, ← Nat.card_coe_set_eq,
    ← nsmul_one, mul_smul, nsmul_one, hx, smul_zero]

/-- **Weighting the points of a finite action by their stabilizers.** For a group `G` acting on
a finite type `X`, a function `f` constant on the orbits, and nonvanishing orbit sizes in `K`,
`|G|⁻¹ ∑ₓ f x = ∑_{orbits} |G_x|⁻¹ f x`, where the right side evaluates at one chosen point `x` of
each orbit. By orbit–stabilizer, the orbit of `x` has `[G : G_x]` points, and
`|G| = [G : G_x] · |G_x|`. In characteristic zero the default proof of `horbit` uses the fact
that each orbit is finite and contains its representative. In positive characteristic,
`MulAction.natCast_natCard_orbit_ne_zero` supplies `horbit` whenever `(Nat.card G : K) ≠ 0`.
For infinite `G`, the stabilizers have finite index and so are infinite as well, and both
sides are `0`. -/
@[to_additive (dont_translate := K) AddAction.inv_natCard_mul_sum_eq_sum_quotient
  /-- **Weighting the points of a finite additive action by their stabilizers.** For an additive
  group `G` acting on a finite type `X`, a function `f` constant on the orbits, and nonvanishing
  orbit sizes in `K`, `|G|⁻¹ ∑ₓ f x = ∑_{orbits} |G_x|⁻¹ f x`, where the right side evaluates at
  one chosen point `x` of each orbit. In characteristic zero, `horbit` is automatic. Otherwise
  use `AddAction.natCast_natCard_orbit_ne_zero` when `(Nat.card G : K) ≠ 0`. -/]
theorem inv_natCard_mul_sum_eq_sum_quotient {G X K : Type*} [Group G] [MulAction G X]
    [Fintype X] [Fintype (orbitRel.Quotient G X)] [DivisionSemiring K] (f : X → K)
    (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    (horbit : ∀ x : X, (Nat.card (orbit G x) : K) ≠ 0 := by
      intro x
      rw [Nat.cast_ne_zero, Nat.card_ne_zero, Set.nonempty_coe_sort]
      exact ⟨⟨x, by simp⟩, inferInstance⟩) :
    (Nat.card G : K)⁻¹ * ∑ x, f x =
      ∑ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : K)⁻¹ * f ω.out := by
  rw [sum_eq_sum_natCard_orbit_nsmul f hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [nsmul_eq_mul, ← (stabilizer G ω.out).index_mul_card, index_stabilizer,
    ← Nat.card_coe_set_eq, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (horbit _)]

/-- **Counting orbits by inverse orbit sizes.** For a group action on a finite type `X`, the number
of orbits is `∑ₓ 1 / |G • x|`, since each orbit contributes `|G • x|` terms equal to
`1 / |G • x|`. In characteristic zero the default proof of `horbit` applies. -/
@[to_additive (dont_translate := K) AddAction.natCast_natCard_orbitRelQuotient_eq_sum_inv
  /-- **Counting orbits by inverse orbit sizes.** For an additive group action on a finite type
  `X`, the number of orbits is `∑ₓ 1 / |G +ᵥ x|`. In characteristic zero, `horbit` is
  automatic. -/]
theorem natCast_natCard_orbitRelQuotient_eq_sum_inv {G X K : Type*} [Group G] [MulAction G X]
    [Fintype X] [DivisionSemiring K]
    (horbit : ∀ x : X, (Nat.card (orbit G x) : K) ≠ 0 := by
      intro x
      rw [Nat.cast_ne_zero, Nat.card_ne_zero, Set.nonempty_coe_sort]
      exact ⟨⟨x, by simp⟩, inferInstance⟩) :
    (Nat.card (orbitRel.Quotient G X) : K) = ∑ x : X, (Nat.card (orbit G x) : K)⁻¹ := by
  classical
  rw [sum_eq_sum_natCard_orbit_nsmul (fun x : X ↦ (Nat.card (orbit G x) : K)⁻¹)
    fun g x ↦ by rw [orbit_smul]]
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [nsmul_eq_mul, mul_inv_cancel₀ (horbit _), Nat.cast_one]

/-- **Counting the cycles of a cyclic action.** The number of orbits of `Subgroup.zpowers a` on a
finite type is the sum over the points `x` of `1 / p(x)`, where `p(x)` is the minimal period of
`x` under `a • ·`, provided these periods are nonzero in `K`. In characteristic zero the default
proof of `hperiod` applies. -/
@[to_additive (dont_translate := K)
  AddAction.natCast_natCard_orbitRelQuotient_zmultiples_eq_sum_inv
  /-- **Counting the cycles of a cyclic additive action.** The number of orbits of
  `AddSubgroup.zmultiples a` on a finite type is the sum over the points `x` of `1 / p(x)`, where
  `p(x)` is the minimal period of `x` under `a +ᵥ ·`, provided these periods are nonzero in `K`.
  In characteristic zero, `hperiod` is automatic. -/]
theorem natCast_natCard_orbitRelQuotient_zpowers_eq_sum_inv {G X K : Type*} [Group G]
    [MulAction G X] [Fintype X] [DivisionSemiring K] (a : G)
    (hperiod : ∀ x : X, (Function.minimalPeriod (a • ·) x : K) ≠ 0 := by
      intro x
      exact Nat.cast_ne_zero.2 (Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts (fun _ _ h ↦ by simpa using h) x)).ne') :
    (Nat.card (orbitRel.Quotient (Subgroup.zpowers a) X) : K) =
      ∑ x : X, (Function.minimalPeriod (a • ·) x : K)⁻¹ := by
  rw [natCast_natCard_orbitRelQuotient_eq_sum_inv (G := Subgroup.zpowers a) (X := X) (K := K)
    fun x ↦ by rw [natCard_orbit_zpowers]; exact hperiod x]
  simp only [natCard_orbit_zpowers]

section OrbitFiniteness

variable {G X : Type*} [Group G] [MulAction G X]

/-- A point has finite orbit precisely when its stabilizer has finite index. -/
@[to_additive]
theorem finite_orbit_iff_finiteIndex_stabilizer (x : X) :
    (orbit G x).Finite ↔ (stabilizer G x).FiniteIndex := by
  rw [← Set.finite_coe_iff, Subgroup.finiteIndex_iff_finite_quotient]
  exact (orbitEquivQuotientStabilizer G x).finite_iff

/-- Finiteness of a point's orbit passes from a subgroup `L` to a subgroup `H` relative to which
`L` has finite index. -/
@[to_additive]
theorem finite_orbit_of_isFiniteRelIndex {L H : Subgroup G} {x : X} (h : (orbit L x).Finite)
    (hLH : L.IsFiniteRelIndex H) : (orbit H x).Finite := by
  rw [finite_orbit_iff_finiteIndex_stabilizer, ← stabilizer_subgroupOf,
    ← Subgroup.isFiniteRelIndex_iff_finiteIndex] at h ⊢
  exact h.trans hLH

/-- For subgroups `L ≤ H` with `L` of finite index in `H`, a point has finite orbit under `L`
precisely when it has finite orbit under `H`. -/
@[to_additive]
theorem finite_orbit_subgroup_iff_of_le {L H : Subgroup G} (hLH : L ≤ H) [L.IsFiniteRelIndex H]
    (x : X) : (orbit L x).Finite ↔ (orbit H x).Finite :=
  ⟨(finite_orbit_of_isFiniteRelIndex · ‹_›), (·.subset (orbit_subgroup_mono hLH x))⟩

/-- Restricting to a subgroup of finite index preserves and reflects finiteness of a point's
orbit. -/
@[to_additive]
theorem finite_orbit_subgroup_iff_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] (x : X) :
    (orbit H x).Finite ↔ (orbit G x).Finite := by
  have : H.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance
  rw [← orbit_eq_of_eq_top (G := G) (H := ⊤) rfl x]
  exact finite_orbit_subgroup_iff_of_le (L := H) (H := ⊤) le_top x

/-- The stabilizer of a point with finite orbit has finite index. -/
@[to_additive /-- The stabilizer of a point with finite additive orbit has finite index. -/]
instance finiteIndex_stabilizer (x : X) [Finite (orbit G x)] :
    (stabilizer G x).FiniteIndex :=
  (finite_orbit_iff_finiteIndex_stabilizer x).mp (Set.toFinite _)

end OrbitFiniteness

section PairedOrbits

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- In a transitive action, the points `a` for which `(a, b)` lies in the orbit of the pair `(x, y)`
are as many as the points of the orbit of `x` under the stabilizer of `y`, whatever the point `b`:
they form a translate of that orbit. The point `x` may belong to another action of the group. -/
@[to_additive /-- In a transitive additive action, the points `a` for which `(a, b)` lies in the
orbit of the pair `(x, y)` are as many as the points of the orbit of `x` under the stabilizer of
`y`, whatever the point `b`: they form a translate of that orbit. The point `x` may belong to
another action of the group. -/]
theorem ncard_setOf_exists_smul_eq_and_smul_eq [IsPretransitive G Y] (x : X) (y b : Y) :
    {a | ∃ g : G, g • x = a ∧ g • y = b}.ncard = (orbit (stabilizer G y) x).ncard := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G y b
  rw [← Set.ncard_smul_set g (orbit _ x)]
  congr 1
  ext a
  obtain ⟨c, rfl⟩ := MulAction.surjective g a
  rw [Set.mem_ofPred_eq, exists_smul_eq_smul_and_smul_eq_smul, Set.smul_mem_smul_set_iff]
  exact ⟨fun ⟨k, hc, hk⟩ ↦ ⟨⟨k, hk⟩, hc⟩, fun ⟨k, hc⟩ ↦ ⟨k, hc, k.property⟩⟩

/-- **Paired suborbits have the same length.** If `G` acts transitively on a finite set, the orbit
of `y` under the stabilizer of `x` has as many points as the orbit of `x` under the stabilizer
of `y`. -/
@[to_additive /-- **Paired suborbits have the same length.** If an additive group `G` acts
transitively on a finite set, the orbit of `y` under the stabilizer of `x` has as many points as the
orbit of `x` under the stabilizer of `y`. -/]
theorem ncard_orbit_stabilizer_comm [Finite X] [IsPretransitive G X] (x y : X) :
    (orbit (stabilizer G x) y).ncard = (orbit (stabilizer G y) x).ncard := by
  classical
  have := Fintype.ofFinite X
  -- Both count, divided by the number of points, the pairs in the orbit of `(x, y)`.
  have h := Finset.card_mul_eq_card_mul (s := Finset.univ) (t := Finset.univ)
    (fun a b : X ↦ ∃ g : G, g • x = a ∧ g • y = b)
    (m := (orbit (stabilizer G x) y).ncard) (n := (orbit (stabilizer G y) x).ncard)
    (fun a _ ↦ ?_) fun b _ ↦ ?_
  · exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.2 ⟨x⟩) h
  · rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
    simpa [and_comm] using ncard_setOf_exists_smul_eq_and_smul_eq (G := G) y x a
  · rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
    simpa using ncard_setOf_exists_smul_eq_and_smul_eq (G := G) x y b

end PairedOrbits

end MulAction

namespace MulAction.orbitRel.Quotient

/-- Every finite orbit has nonzero natural cardinality. -/
@[to_additive /-- Every finite additive orbit has nonzero natural cardinality. -/]
theorem card_orbit_ne_zero {G X : Type*} [Group G] [MulAction G X]
    (O : orbitRel.Quotient G X) [Finite O.orbit] : Nat.card O.orbit ≠ 0 := by
  have : Nonempty O.orbit := O.nonempty_orbit.to_subtype
  exact Nat.card_pos.ne'

/-- The fiber of the orbit quotient map has the natural cardinality of that orbit. -/
@[to_additive /-- The fiber of the additive orbit quotient map has the natural cardinality of that
orbit. -/]
theorem card_filter_quotient_mk {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (O : orbitRel.Quotient G X) [DecidablePred fun x ↦ Quotient.mk (orbitRel G X) x = O] :
    (Finset.univ.filter (fun x ↦ Quotient.mk (orbitRel G X) x = O)).card =
      Nat.card O.orbit := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [orbitRel.Quotient.mem_orbit]

/-- For a finite acting group, the orbit projection has finite fibres.
This permits pulling back a Northcott height to representatives. -/
@[to_additive /-- For a finite additive group, the orbit projection has finite fibres. -/]
instance instTendstoCofiniteMk {G V : Type*} [Group G] [MulAction G V] [Finite G] :
    Filter.TendstoCofinite (Quotient.mk (orbitRel G V)) := by
  rw [Filter.tendstoCofinite_iff_finite_preimage_singleton]
  intro (q : orbitRel.Quotient G V)
  have h : Quotient.mk (orbitRel G V) ⁻¹' {q} = q.orbit := by
    ext v
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_orbit]
  rw [h, orbit_eq_orbit_out q Quotient.out_eq']
  exact Finite.finite_mulAction_orbit _

end MulAction.orbitRel.Quotient

namespace Equiv

/-- **A bijection matching the orbits preserves the orbit sizes.** If `e : X ≃ Y` carries every
orbit of `G` on `X` onto an orbit of `G'` on `Y`, then the multisets of orbit sizes of the two
actions agree. -/
theorem map_card_orbit_eq_of_image_orbit_eq {G G' X Y : Type*} [Group G] [Group G']
    [MulAction G X] [MulAction G' Y] [Fintype (orbitRel.Quotient G X)]
    [Fintype (orbitRel.Quotient G' Y)] (e : X ≃ Y)
    (h : ∀ x : X, e '' orbit G x = orbit G' (e x)) :
    (Finset.univ : Finset (orbitRel.Quotient G X)).val.map (fun ω => Nat.card ω.orbit) =
      (Finset.univ : Finset (orbitRel.Quotient G' Y)).val.map (fun ω => Nat.card ω.orbit) := by
  have key : ∀ x y : X, orbitRel G X x y ↔ orbitRel G' Y (e x) (e y) := fun x y => by
    rw [orbitRel_apply, orbitRel_apply, ← h, e.injective.mem_set_image]
  -- `e` induces an equivalence of the orbit quotients preserving orbit sizes.
  let e' : orbitRel.Quotient G X ≃ orbitRel.Quotient G' Y := Quotient.congr e key
  refine Multiset.map_univ_val_eq_of_equiv e' fun ω => ?_
  refine Quotient.inductionOn ω fun x => ?_
  rw [orbitRel.Quotient.orbit_mk, Quotient.congr_mk, ← Quotient.mk''_eq_mk,
    orbitRel.Quotient.orbit_mk, ← h, Nat.card_image_of_injective e.injective]

/-- **Equivariant bijections preserve orbit sizes.** If `X` and `Y` are `G`-sets with finitely many
orbits and `e : X ≃ Y` commutes with the action, then their multisets of orbit sizes agree. -/
theorem map_card_orbit_eq_of_map_smul {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype (orbitRel.Quotient G X)] [Fintype (orbitRel.Quotient G Y)] (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    (Finset.univ : Finset (orbitRel.Quotient G X)).val.map (fun ω => Nat.card ω.orbit) =
      (Finset.univ : Finset (orbitRel.Quotient G Y)).val.map (fun ω => Nat.card ω.orbit) :=
  e.map_card_orbit_eq_of_image_orbit_eq fun x => by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (he g x).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • x, ⟨g, rfl⟩, he g x⟩

end Equiv

namespace TauCeti

/-- **Same orbits, same orbit sizes.** If two group actions on the same type have the same orbits
and finitely many of them, then they have the same multiset of orbit sizes. -/
theorem map_card_orbit_eq_of_orbit_eq {G G' X : Type*} [Group G] [Group G'] [MulAction G X]
    [MulAction G' X] [Fintype (orbitRel.Quotient G X)] [Fintype (orbitRel.Quotient G' X)]
    (h : ∀ x : X, orbit G x = orbit G' x) :
    (Finset.univ : Finset (orbitRel.Quotient G X)).val.map (fun ω => Nat.card ω.orbit) =
      (Finset.univ : Finset (orbitRel.Quotient G' X)).val.map (fun ω => Nat.card ω.orbit) :=
  (Equiv.refl X).map_card_orbit_eq_of_image_orbit_eq fun x => by
    rw [Equiv.coe_refl, Set.image_id, h, id_eq]

end TauCeti

/-- An invariant multiset supported on the orbit of `x` has cardinality equal to the
orbit size times the multiplicity at `x`. -/
theorem Multiset.card_eq_ncard_orbit_mul_count {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] (s : Multiset X) (x : X) (hinv : ∀ g : G, s.map (g • ·) = s)
    (h : ∀ y ∈ s, y ∈ MulAction.orbit G x) :
    s.card = (MulAction.orbit G x).ncard * s.count x := by
  calc
    _ = ∑ᶠ y, s.count y := by
      simpa only [Nat.cast_id] using (Multiset.finsum_count_eq_card (R := ℕ) s).symm
    _ = ∑ᶠ y ∈ MulAction.orbit G x, s.count y := by
      rw [← finsum_mem_univ]
      apply finsum_mem_inter_support_eq'
      exact fun y hy ↦ iff_of_true (Set.mem_univ y) (h y (Multiset.count_ne_zero.mp hy))
    _ = ∑ᶠ _y ∈ MulAction.orbit G x, s.count x := by
      apply finsum_mem_congr rfl
      intro y hy
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact (congrArg (Multiset.count (g • x)) (hinv g).symm).trans
        (Multiset.count_map_eq_count' _ _ (MulAction.injective g) x)
    _ = _ := by rw [Set.finsum_mem_const, smul_eq_mul]
