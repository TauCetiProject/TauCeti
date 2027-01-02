/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Rat
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.Stabilizer.RelIndex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Masses of the fibres of a map of orbit spaces

Let `p : X → Y` be an equivariant map of `G`-sets, and let `y : Y` have a finite fibre `p⁻¹(y)`.
The orbits of `G` on `X` above the orbit of `y` are the orbits of the stabilizer `G_y` on
`p⁻¹(y)`. Their number depends on the stabilizers, but weighting each orbit by the inverse of the
order of its stabilizer gives

`∑_{q ↦ G y} 1 / |G_q| = |p⁻¹(y)| / |G_y|`.

One may also count modulo a normal subgroup `N` of `G`, such as a central subgroup, with the index
`[G_x : N ∩ G_x]` in place of `|G_x|`. This index can be finite for an infinite stabilizer. If
`N ∩ G_x` is the same subgroup `M` for every `x` in `p⁻¹(y)`, then

`∑_{q ↦ G y} 1 / [G_q : N ∩ G_q] = |p⁻¹(y)| / [G_y : M]`.

Both formulas hold with the conventions that an infinite order or index is `0` and that `0⁻¹ = 0`.
The fibre has to be finite: `ℤ` acts on itself by translation with one orbit and trivial
stabilizers, so the fibre of `ℤ → {pt}` has mass `1`.

For subgroups `V ≤ U` of a group acting on one set, `TauCeti.GroupTheory.DoubleCoset.Mass` compares
the orbits of `V` with those of `U`. Here the group is fixed and the set varies.

## Main results

* `MulActionHom.finsum_mem_inv_relIndexStabilizerOnOrbit_preimage`: the mass of a fibre modulo `N`,
  where `[G_x : N ∩ G_x]` is the function `Subgroup.relIndexStabilizerOnOrbit N`.
* `MulActionHom.finsum_mem_inv_cardStabilizerOnOrbit_preimage`: the mass of a fibre.
-/

public section

open MulAction

namespace MulActionHom

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The points of `p⁻¹(y)` in the orbit of one of them, `x`, are `[G_y : G_x]` in number. -/
theorem ncard_preimage_singleton_inter_orbit (p : X →[G] Y) (x : X) :
    (p ⁻¹' {p x} ∩ orbit G x).ncard = (stabilizer G x).relIndex (stabilizer G (p x)) := by
  rw [Subgroup.relIndex, stabilizer_subgroupOf, index_stabilizer]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, g, rfl⟩
    exact ⟨⟨g, by simpa using hz⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(map_smul p g.val x).trans g.property, g, rfl⟩

/-- **The mass of a fibre of a map of orbit spaces, modulo a normal subgroup.** Let `p : X → Y` be
equivariant, let `p⁻¹(y)` be finite, and let `N ∩ G_x = M` for every `x` in it. Then the orbits
above the orbit of `y`, weighted by the inverses of the orders of their stabilizers modulo `N`, have
mass `|p⁻¹(y)| / [G_y : M]`. -/
theorem finsum_mem_inv_relIndexStabilizerOnOrbit_preimage (p : X →[G] Y) (N : Subgroup G)
    [N.Normal] {M : Subgroup G} {y : Y} (hfin : (p ⁻¹' {y}).Finite)
    (hM : ∀ x, p x = y → N ⊓ stabilizer G x = M) :
    ∑ᶠ q ∈ p.orbitRelQuotientMap ⁻¹' {Quotient.mk'' y}, (N.relIndexStabilizerOnOrbit q : ℚ)⁻¹ =
      (p ⁻¹' {y}).ncard / M.relIndex (stabilizer G y) := by
  classical
  have himage : p.orbitRelQuotientMap ⁻¹' {Quotient.mk'' y} =
      hfin.toFinset.image (Quotient.mk'' : X → orbitRel.Quotient G X) := by
    ext q
    simpa using p.orbitRelQuotientMap_eq_mk_iff Function.surjective_id
  rw [himage, finsum_mem_coe_finset, Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_image (Quotient.mk'' : X → orbitRel.Quotient G X), Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain rfl : p x = y := by simpa using hx
  have hcard : (hfin.toFinset.filter fun z ↦
      (Quotient.mk'' z : orbitRel.Quotient G X) = Quotient.mk'' x).card =
        (stabilizer G x).relIndex (stabilizer G (p x)) := by
    rw [← ncard_preimage_singleton_inter_orbit, ← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [Quotient.eq'', orbitRel_apply]
  have hle : stabilizer G x ≤ stabilizer G (p x) := p.stabilizer_le_of_apply_eq rfl
  have hne : (stabilizer G x).relIndex (stabilizer G (p x)) ≠ 0 := by
    rw [← ncard_preimage_singleton_inter_orbit]
    exact (Set.ncard_pos (hfin.inter_of_left _)).2 ⟨x, rfl, mem_orbit_self x⟩ |>.ne'
  rw [hcard, Subgroup.relIndexStabilizerOnOrbit_mk, ← Subgroup.inf_relIndex_right, hM x rfl,
    ← Subgroup.relIndex_mul_relIndex M _ _ (hM x rfl ▸ inf_le_right) hle, Nat.cast_mul,
    div_mul_cancel_right₀ (Nat.cast_ne_zero.2 hne)]

/-- **The mass of a fibre of a map of orbit spaces.** Let `p : X → Y` be equivariant and let
`p⁻¹(y)` be finite. Then the orbits above the orbit of `y`, weighted by the inverses of the orders
of their stabilizers, have mass `|p⁻¹(y)| / |G_y|`. -/
theorem finsum_mem_inv_cardStabilizerOnOrbit_preimage (p : X →[G] Y) {y : Y}
    (hfin : (p ⁻¹' {y}).Finite) :
    ∑ᶠ q ∈ p.orbitRelQuotientMap ⁻¹' {Quotient.mk'' y}, (TauCeti.cardStabilizerOnOrbit q : ℚ)⁻¹ =
      (p ⁻¹' {y}).ncard / Nat.card (stabilizer G y) := by
  simpa using p.finsum_mem_inv_relIndexStabilizerOnOrbit_preimage ⊥ (M := ⊥) hfin
    fun _ _ ↦ bot_inf_eq _

end MulActionHom
