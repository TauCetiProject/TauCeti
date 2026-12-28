/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Basic.Finite.Sum
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Logic.Equiv.Sigma
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Burnside's lemma on a product of two `G`-sets

A point of a product `G`-set `X × Y` is fixed by `g` exactly when both of its components are, so
Mathlib's Burnside lemma `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`, applied to
`X × Y`, reads

`∑ g : G, |X^g| * |Y^g| = |(X × Y) / G| * |G|`.

This is the shape in which Burnside's lemma computes the pairing of two permutation characters.
For disjoint unions, the analogous counting rules add the fixed-point counts, including for an
indexed family of sets on which the action leaves the index fixed.

The twisted form weights each `g` by `f g`. Counting the pairs `(g, x)` with `g • x = x` by `x`
first gives

`∑ g : G, |X^g| • f g = ∑ x : X, ∑ h ∈ G_x, f h`.

For a conjugation-invariant `f` the inner sum depends only on the orbit of `x`, and on a coset
space `G ⧸ H`, where all stabilizers are conjugate to `H`, the right side is
`[G : H] • ∑ h ∈ H, f h`.

Weighting the points instead, by a function `f : X → M` constant on the orbits, the same double
count gives `∑ g, ∑ x ∈ X^g, f x = |G| • ∑_{orbits} f x`, since by orbit–stabilizer the
stabilizers of the points of one orbit have orders summing to `|G|`.

Counting only the pairs whose point lies in a given set of orbits gives `|G|` times the number of
those orbits. For the orbits with nontrivial stabilizers this bounds their number by
`2 / |G| * ∑ g ≠ 1, |X^g|`: the pairs `(1, x)` with `x` in such an orbit are at most as many as the
pairs `(g, x)` with `g ≠ 1`.

## Main statements

* `TauCeti.fixedBy_prod`: the fixed points of `g` on `X × Y` are the product of its fixed points
  on `X` and on `Y`.
* `TauCeti.card_fixedBy_prod`: the corresponding count.
* `TauCeti.card_fixedBy_sum` and `TauCeti.card_fixedBy_sigma`: fixed-point counts on
  disjoint unions.
* `TauCeti.ncard_fixedBy_conj`: conjugate elements have equally many fixed points.
* `TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group`: Burnside's lemma
  on `X × Y`.
* `TauCeti.sum_card_fixedBy_nsmul`: the twisted double count, for any `f`.
* `TauCeti.sum_stabilizer_smul`: for a conjugation-invariant `f`, the sum of `f` over a stabilizer
  depends only on the orbit.
* `TauCeti.sum_sum_fixedBy_eq_natCard_nsmul_sum_quotient`: Burnside's lemma with weights on the
  points, `∑ g, ∑ x ∈ X^g, f x = |G| • ∑_{orbits} f x` for `f` constant on the orbits.
* `TauCeti.natCard_subtype_orbitRelQuotient_mul_natCard`: Burnside's lemma for the orbits with a
  given property.
* `TauCeti.natCard_orbitRelQuotient_stabilizer_ne_bot_mul_natCard_le`: the number of orbits with
  nontrivial stabilizers, times `|G|`, is at most `2 * ∑ g ≠ 1, |X^g|`.
* `Subgroup.sum_card_fixedBy_quotient_nsmul`: the twisted Burnside lemma on a coset space `G ⧸ H`.

## Implementation notes

Counts are phrased with `Nat.card`, with `Set.ncard` simp forms for disjoint unions and
conjugation.
Mathlib's Burnside lemma is stated with `Fintype.card` and
carries `Fintype` instances for each fixed-point set, which are supplied here from `Finite X` and
`Finite Y` rather than assumed.
The twisted statements carry no division, so they hold with values in any additive commutative
monoid, the weights acting by `•`; their normalized forms over a field are in
`TauCeti.RepresentationTheory.Induction.DoubleCosetPairing`.
-/

public section

open MulAction

namespace TauCeti

variable {G : Type*} (X Y : Type*)

section Monoid

variable [Monoid G] [MulAction G X] [MulAction G Y]

/-- A point of a product `G`-set is fixed exactly when both of its components are. -/
@[simp]
theorem fixedBy_prod (g : G) : fixedBy (X × Y) g = fixedBy X g ×ˢ fixedBy Y g := by
  ext p
  simp [mem_fixedBy, Prod.ext_iff, Set.mem_prod]

/-- The fixed points of `g` on a product `G`-set are counted by the product of the two
fixed-point counts. -/
theorem card_fixedBy_prod (g : G) :
    Nat.card (fixedBy (X × Y) g) = Nat.card (fixedBy X g) * Nat.card (fixedBy Y g) := by
  rw [fixedBy_prod, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

variable {X Y}

/-- The fixed points on a disjoint union are counted by the sum of the fixed-point counts,
provided both fixed-point sets are finite. -/
theorem card_fixedBy_sum (g : G) [Finite (fixedBy X g)] [Finite (fixedBy Y g)] :
    Nat.card (fixedBy (X ⊕ Y) g) = Nat.card (fixedBy X g) + Nat.card (fixedBy Y g) := by
  rw [← Nat.card_sum]
  exact Nat.card_congr <| Equiv.subtypeSum.trans <| .sumCongr
    (.subtypeEquivRight fun _ ↦ by simp [mem_fixedBy])
    (.subtypeEquivRight fun _ ↦ by simp [mem_fixedBy])

/-- The fixed-point count on a disjoint union, in simp normal form. -/
@[simp]
theorem ncard_fixedBy_sum (g : G) [Finite (fixedBy X g)] [Finite (fixedBy Y g)] :
    (fixedBy (X ⊕ Y) g).ncard = (fixedBy X g).ncard + (fixedBy Y g).ncard := by
  simpa only [Nat.card_coe_set_eq] using card_fixedBy_sum g

/-- For the fiberwise action on an indexed disjoint union, fixed-point counts add over the
indices, provided each fixed-point set is finite. The monoid fixes the index of each point. -/
theorem card_fixedBy_sigma {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)]
    (g : G) [∀ i, Finite (fixedBy (X i) g)] :
    Nat.card (fixedBy (Σ i, X i) g) = ∑ᶠ i, Nat.card (fixedBy (X i) g) := by
  have hset : fixedBy (Σ i, X i) g = Set.univ.sigma (fun i ↦ fixedBy (X i) g) := by
    ext ⟨i, x⟩
    simp [mem_fixedBy]
  have hcard : Nat.card (fixedBy (Σ i, X i) g) = Nat.card (Σ i, fixedBy (X i) g) := by
    rw [hset]
    exact Nat.card_congr <| (Equiv.Set.sigma _ _).trans <|
      .sigmaCongrLeft (β := fun i ↦ fixedBy (X i) g) (Equiv.Set.univ ι)
  rw [hcard, Nat.card_sigma_eq_finsum]

/-- The fixed-point count on a fiberwise indexed disjoint union, in simp normal form. -/
@[simp]
theorem ncard_fixedBy_sigma {ι : Type*} (X : ι → Type*) [∀ i, MulAction G (X i)]
    (g : G) [∀ i, Finite (fixedBy (X i) g)] :
    (fixedBy (Σ i, X i) g).ncard = ∑ᶠ i, (fixedBy (X i) g).ncard := by
  simpa only [Nat.card_coe_set_eq] using card_fixedBy_sigma X g

end Monoid

variable [Group G] [MulAction G X] [MulAction G Y]

variable {X} in
/-- **Conjugate elements have equally many fixed points**: `h` maps the fixed points of `g` onto
those of `h * g * h⁻¹`. -/
@[simp]
theorem ncard_fixedBy_conj (h g : G) :
    (fixedBy X (h * g * h⁻¹)).ncard = (fixedBy X g).ncard := by
  rw [← smul_fixedBy, Set.ncard_smul_set]

/-- **Burnside's lemma on a product.** For a finite group `G` acting on two finite sets `X` and
`Y`, the sum over `g : G` of the product of the two fixed-point counts is the number of orbits of
`G` on `X × Y`, times the order of `G`. -/
theorem sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group
    [Fintype G] [Finite X] [Finite Y] :
    ∑ g : G, Nat.card (fixedBy X g) * Nat.card (fixedBy Y g) =
      Nat.card (orbitRel.Quotient G (X × Y)) * Nat.card G := by
  classical
  have := Fintype.ofFinite (X × Y)
  have := Fintype.ofFinite (orbitRel.Quotient G (X × Y))
  simpa only [← Nat.card_eq_fintype_card, card_fixedBy_prod] using
    sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × Y)

section Twisted

variable {X} [Fintype G] {M : Type*} [AddCommMonoid M]

open scoped Classical in
/-- **Twisted double counting.** Counting the pairs `(g, x)` with `g • x = x`, each weighted by
`f g`, first by `g` and then by `x` gives

`∑ g, |X^g| • f g = ∑ x, ∑ h ∈ G_x, f h`.

For `f = 1` this is the first step of Burnside's lemma. No hypothesis on `f` is needed. -/
theorem sum_card_fixedBy_nsmul [Fintype X] (f : G → M) :
    ∑ g : G, Nat.card (fixedBy X g) • f g = ∑ x : X, ∑ h : stabilizer G x, f h := by
  have hfix (g : G) : Nat.card (fixedBy X g) • f g = ∑ x : X with g • x = x, f g := by
    rw [Finset.sum_const, Nat.card_eq_card_toFinset]
    congr 2
    ext x
    simp [mem_fixedBy]
  simp_rw [hfix]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun x ↦ {g | g • x = x}) (by simp)]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_subtype _ (by simp [mem_stabilizer_iff]) f

open scoped Classical in
/-- For a conjugation-invariant `f`, the sum of `f` over the stabilizer of a point depends only on
the orbit of the point: conjugation by `g` maps the stabilizer of `x` onto that of `g • x`. -/
theorem sum_stabilizer_smul {f : G → M} (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) (g : G) (x : X) :
    ∑ h : stabilizer G (g • x), f h = ∑ h : stabilizer G x, f h :=
  (Fintype.sum_equiv (stabilizerEquivStabilizer rfl).toEquiv _ _ fun h ↦ by
    simp [stabilizerEquivStabilizer_apply, hf]).symm

open scoped Classical in
/-- **Burnside's lemma with weights on the points.** For a function `f` constant on the orbits,
summing `f` over the fixed points of each `g` and then over `g` gives `|G|` times the sum of `f`
over one chosen point of each orbit:

`∑ g, ∑ x ∈ X^g, f x = |G| • ∑_{orbits} f x`.

For `f = 1` this is Burnside's lemma `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`. -/
theorem sum_sum_fixedBy_eq_natCard_nsmul_sum_quotient [Fintype X]
    [Fintype (orbitRel.Quotient G X)] (f : X → M) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    ∑ g : G, ∑ x : X with g • x = x, f x =
      Nat.card G • ∑ ω : orbitRel.Quotient G X, f ω.out := by
  -- Counting the pairs `(g, x)` with `g • x = x` by `x` weights each point by its stabilizer.
  have hstab (x : X) : ∑ g : G with g • x = x, f x = Nat.card (stabilizer G x) • f x := by
    rw [Finset.sum_const, ← Nat.card_eq_finsetCard]
    exact congrArg (· • f x) (Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by simp))
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun x ↦ {g | g • x = x}) (by simp)]
  simp_rw [hstab]
  rw [sum_eq_sum_natCard_orbit_nsmul _ fun g x ↦ by
    rw [hf, Nat.card_congr (stabilizerEquivStabilizer (rfl : g • x = g • x)).toEquiv.symm]]
  rw [← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  -- By orbit–stabilizer, `|G • x| * |G_x| = |G|`.
  rw [smul_smul, Nat.card_coe_set_eq, ← index_stabilizer, Subgroup.index_mul_card]

end Twisted

section Orbits

variable {X}

/-- **Burnside's lemma on a set of orbits.** For any property `p` of orbits, the number of orbits
with `p` times the order of `G` is the number of pairs `(g, x)` with `g • x = x` for which the
orbit of `x` has `p`. No finiteness is needed, as `Nat.card` vanishes on infinite types. -/
theorem natCard_subtype_orbitRelQuotient_mul_natCard (p : orbitRel.Quotient G X → Prop) :
    Nat.card {ω // p ω} * Nat.card G =
      Nat.card {q : Σ g : G, fixedBy X g // p ⟦(q.snd : X)⟧} := by
  -- Mathlib states no evaluation lemma for `sigmaFixedByEquivOrbitsProdGroup`, so the definition
  -- must be unfolded: its first component is the orbit of the fixed point.
  have hfst (q : Σ g : G, fixedBy X g) :
      (sigmaFixedByEquivOrbitsProdGroup G X q).fst = ⟦(q.snd : X)⟧ := rfl
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
    ((sigmaFixedByEquivOrbitsProdGroup G X).subtypeEquiv fun q ↦ by rw [hfst]).symm)

/-- **Orbits with a nontrivial stabilizer are few when nonidentity elements fix few points.** For
a finite group `G` acting on `X`, the number of orbits containing a point with nontrivial
stabilizer, times the order of `G`, is at most twice the sum over `g ≠ 1` of the number of fixed
points of `g`. If there are infinitely many such orbits, their `Nat.card` is `0`. -/
theorem natCard_orbitRelQuotient_stabilizer_ne_bot_mul_natCard_le [Fintype G] [DecidableEq G] :
    Nat.card {ω : orbitRel.Quotient G X // ∃ x, ⟦x⟧ = ω ∧ stabilizer G x ≠ ⊥} * Nat.card G ≤
      2 * ∑ g ∈ Finset.univ.erase (1 : G), Nat.card (fixedBy X g) := by
  rw [natCard_subtype_orbitRelQuotient_mul_natCard]
  set T := {q : Σ g : G, fixedBy X g // ∃ x, (⟦x⟧ : orbitRel.Quotient G X) = ⟦(q.snd : X)⟧ ∧
    stabilizer G x ≠ ⊥}
  rcases finite_or_infinite T with hT | hT
  swap
  · simp
  -- A pair `(g, x)` in `T` has `g ≠ 1`, or `g = 1` and `x` is fixed by some `b ≠ 1`.
  let U := Σ g : {g : G // g ≠ 1}, fixedBy X (g : G)
  have hU (u : U) : stabilizer G (u.snd : X) ≠ ⊥ :=
    Subgroup.ne_bot_iff_exists_ne_one.2 ⟨⟨u.fst, u.snd.property⟩, fun h ↦
      u.fst.property (congrArg Subtype.val h)⟩
  let i : U → T := fun u ↦ ⟨⟨u.fst, u.snd⟩, u.snd, rfl, hU u⟩
  let j : U → T := fun u ↦ ⟨⟨1, u.snd, one_smul G _⟩, u.snd, rfl, hU u⟩
  have hij : Function.Surjective (Sum.elim i j) := by
    rintro ⟨⟨g, x⟩, y, hy, hs⟩
    by_cases hg : g = 1
    · subst hg
      obtain ⟨a, rfl⟩ := Quotient.exact hy
      have hx : stabilizer G (x : X) ≠ ⊥ := fun h ↦ hs <| by
        rw [stabilizer_smul_eq_stabilizer_map_conj, h, Subgroup.map_bot]
      obtain ⟨⟨b, hb⟩, hb1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hx
      exact ⟨.inr ⟨⟨b, fun h ↦ hb1 (Subtype.ext h)⟩, x, hb⟩, rfl⟩
    · exact ⟨.inl ⟨⟨g, hg⟩, x⟩, rfl⟩
  have : Finite U := .of_injective i fun u v h ↦
    (Subtype.val_injective.sigma_map fun _ ↦ Function.injective_id) (congrArg Subtype.val h)
  have (g : {g : G // g ≠ 1}) : Finite (fixedBy X (g : G)) :=
    .of_injective (Sigma.mk g : _ → U) sigma_mk_injective
  calc Nat.card T ≤ Nat.card (U ⊕ U) := Nat.card_le_card_of_surjective _ hij
    _ = 2 * ∑ g ∈ Finset.univ.erase (1 : G), Nat.card (fixedBy X g) := by
      rw [Nat.card_sum, ← two_mul, Nat.card_sigma,
        Finset.sum_subtype (p := (· ≠ 1)) _ (by simp) fun g ↦ Nat.card (fixedBy X g)]

end Orbits

end TauCeti

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [Fintype G] {M : Type*} [AddCommMonoid M]

open scoped Classical in
/-- **The twisted Burnside lemma on a coset space, without division.** For a subgroup `H` and a
conjugation-invariant `f`, the sum of `f` weighted by the number of fixed cosets is `[G : H]`
times the sum of `f` over `H`: every coset `gH` has stabilizer `gHg⁻¹`, over which `f` sums as
over `H`. -/
theorem sum_card_fixedBy_quotient_nsmul (H : Subgroup G) {f : G → M}
    (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    ∑ g : G, Nat.card (fixedBy (G ⧸ H) g) • f g = H.index • ∑ h : H, f h := by
  rw [sum_card_fixedBy_nsmul, H.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hq : (g : G ⧸ H) = g • ((1 : G) : G ⧸ H) := by simp
    rw [hq, sum_stabilizer_smul hf]
    -- The decidability instances behind the two `Fintype` instances on the stabilizer differ.
    convert Fintype.sum_equiv (MulEquiv.subgroupCongr (stabilizer_quotient H)).toEquiv
      (fun h ↦ f h) (fun h ↦ f h) fun _ ↦ rfl

end Subgroup
