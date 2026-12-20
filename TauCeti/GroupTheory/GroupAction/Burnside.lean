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
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import Mathlib.Logic.Equiv.Sigma
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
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

There is also a version for an equivariant map `p : X → X`: the pairs `(x, g)` with `g • x = p x`
are in bijection with the pairs of an orbit that `p` maps to itself and an element of `G`. For the
identity map this is Burnside's lemma.

## Main statements

* `TauCeti.fixedBy_prod`: the fixed points of `g` on `X × Y` are the product of its fixed points
  on `X` and on `Y`.
* `TauCeti.card_fixedBy_prod`: the corresponding count.
* `TauCeti.card_fixedBy_sum` and `TauCeti.card_fixedBy_sigma`: fixed-point counts on
  disjoint unions.
* `TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group`: Burnside's lemma
  on `X × Y`.
* `TauCeti.sum_card_fixedBy_nsmul`: the twisted double count, for any `f`.
* `TauCeti.sum_stabilizer_smul`: for a conjugation-invariant `f`, the sum of `f` over a stabilizer
  depends only on the orbit.
* `TauCeti.sum_sum_fixedBy_eq_natCard_nsmul_sum_quotient`: Burnside's lemma with weights on the
  points, `∑ g, ∑ x ∈ X^g, f x = |G| • ∑_{orbits} f x` for `f` constant on the orbits.
* `Subgroup.sum_card_fixedBy_quotient_nsmul`: the twisted Burnside lemma on a coset space `G ⧸ H`.
* `MulActionHom.transporterPairsEquiv`: Burnside's lemma for an equivariant map, as a bijection.

## Implementation notes

Counts are phrased with `Nat.card`, with `Set.ncard` simp forms for disjoint unions.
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

namespace MulAction

/-- The bijection of Burnside's lemma sends a pair of an element `g` and a point `x` that `g` fixes
to a pair whose first component is the orbit of `x`. -/
@[simp]
theorem sigmaFixedByEquivOrbitsProdGroup_fst {G X : Type*} [Group G] [MulAction G X]
    (z : Σ g : G, fixedBy X g) :
    (sigmaFixedByEquivOrbitsProdGroup G X z).1 = Quotient.mk (orbitRel G X) z.2.val :=
  -- Mathlib's construction sorts the pairs by the orbit of `x` with `selfEquivSigmaOrbits`. Its
  -- other steps do not change this orbit, so both sides are equal by definition.
  (rfl)

end MulAction

namespace MulActionHom

variable {G X : Type*} [Group G] [MulAction G X] {σ : G → G}

/-- The pairs `(x, g)` with `g • x = p x` are in bijection with the pairs of an element `g` and a
point that `g` fixes and that `p` moves inside its orbit. The bijection does not change `x`. -/
private noncomputable def transporterPairsEquivSigmaFixedBy (p : X →ₑ[σ] X) :
    {z : X × G // z.2 • z.1 = p z.1} ≃ Σ g : G, fixedBy p.movedInOrbit g :=
  calc
    {z : X × G // z.2 • z.1 = p z.1}
      ≃ Σ x : p.movedInOrbit, {g : G // g • (x : X) = p x} :=
        (Equiv.subtypeProdEquivSigmaSubtype fun x g ↦ g • x = p x).trans
          (Equiv.sigmaSubtypeEquivOfSubset (fun x ↦ {g : G // g • x = p x}) (· ∈ p.movedInOrbit)
            fun _ g ↦ mem_movedInOrbit_iff.mpr ⟨g.val, g.property⟩).symm
    _ ≃ Σ x : p.movedInOrbit, stabilizer G x :=
        Equiv.sigmaCongrRight fun x ↦
          (stabilizerEquivTransporter (mem_movedInOrbit_iff.mp x.property).choose_spec).symm.trans
            (MulEquiv.subgroupCongr (SubMulAction.stabilizer_of_subMul x).symm).toEquiv
    _ ≃ Σ g : G, fixedBy p.movedInOrbit g :=
        -- Both sides are the pairs `(x, g)` with `g • x = x`, sorted by `x` and by `g`.
        (Equiv.subtypeProdEquivSigmaSubtype fun (x : p.movedInOrbit) (g : G) ↦ g • x = x).symm.trans
          (((Equiv.prodComm _ _).subtypeEquiv fun _ ↦ Iff.rfl).trans
            (Equiv.subtypeProdEquivSigmaSubtype fun (g : G) (x : p.movedInOrbit) ↦ g • x = x))

private theorem coe_transporterPairsEquivSigmaFixedBy_snd (p : X →ₑ[σ] X)
    (z : {z : X × G // z.2 • z.1 = p z.1}) :
    ((p.transporterPairsEquivSigmaFixedBy z).2.val : X) = z.val.1 :=
  (rfl)

/-- **Burnside's lemma for an equivariant map.** Let `p` be an equivariant map from a `G`-set `X` to
itself. The pairs `(x, g)` with `g • x = p x` are in bijection with the pairs of an orbit that `p`
maps to itself and an element of `G`. For the identity map this is Burnside's lemma. Only the first
component is canonical: it is the orbit of `x`. -/
noncomputable def transporterPairsEquiv (p : X →ₑ[σ] X) :
    {z : X × G // z.2 • z.1 = p z.1} ≃
      {ω : orbitRel.Quotient G X // p.orbitRelQuotientMap ω = ω} × G :=
  p.transporterPairsEquivSigmaFixedBy.trans <|
    (sigmaFixedByEquivOrbitsProdGroup G p.movedInOrbit).trans <|
      p.orbitsMovedInOrbitEquiv.prodCongr (Equiv.refl G)

/-- The first component of `transporterPairsEquiv` at `(x, g)` is the orbit of `x`. -/
@[simp]
theorem coe_transporterPairsEquiv_fst (p : X →ₑ[σ] X) (z : {z : X × G // z.2 • z.1 = p z.1}) :
    ((p.transporterPairsEquiv z).1 : orbitRel.Quotient G X) =
      Quotient.mk (orbitRel G X) z.val.1 := by
  rw [transporterPairsEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_fst]
  rw [sigmaFixedByEquivOrbitsProdGroup_fst, coe_orbitsMovedInOrbitEquiv_mk,
    coe_transporterPairsEquivSigmaFixedBy_snd]

end MulActionHom
