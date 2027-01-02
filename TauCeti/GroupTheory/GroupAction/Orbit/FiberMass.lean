/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Rat
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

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

## Main definitions

* `TauCeti.relIndexStabilizerOnOrbit N q`: the index of `N ∩ G_x` in the stabilizer `G_x` of a point
  `x` of the orbit `q`, for a normal subgroup `N`.

## Main results

* `TauCeti.finsum_mem_inv_relIndexStabilizerOnOrbit_preimage_orbitRelQuotientMap`: the mass of a
  fibre modulo `N`.
* `TauCeti.finsum_mem_inv_cardStabilizerOnOrbit_preimage_orbitRelQuotientMap`: the mass of a fibre.
-/

public section

open MulAction

namespace TauCeti

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-! ### The order of the stabilizers modulo a normal subgroup -/

/-- **The stabilizer order modulo a normal subgroup, as a function on the orbit space**: the index
`[G_x : N ∩ G_x]` for any point `x` of the orbit. It is the order of the image of `G_x` in `G ⧸ N`,
and it is `0` when that image is infinite. -/
noncomputable def relIndexStabilizerOnOrbit (N : Subgroup G) [N.Normal]
    (q : orbitRel.Quotient G X) : ℕ :=
  Quotient.liftOn' q (fun x ↦ N.relIndex (stabilizer G x)) <| by
    rintro _ x ⟨g, rfl⟩
    -- The orbit relation presents the first point as the beta-redex `(fun g ↦ g • x) g`.
    change N.relIndex (stabilizer G (g • x)) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, ← Subgroup.relIndex_comap]
    congr 1
    ext n
    have h : N.Normal := inferInstance
    exact ⟨fun hn ↦ by simpa [mul_assoc] using h.conj_mem _ hn g⁻¹, fun hn ↦ h.conj_mem n hn g⟩

/-- On the orbit of `x`, `relIndexStabilizerOnOrbit N` is the index of `N ∩ G_x` in `G_x`. -/
@[simp]
theorem relIndexStabilizerOnOrbit_mk (N : Subgroup G) [N.Normal] (x : X) :
    relIndexStabilizerOnOrbit N (Quotient.mk'' x : orbitRel.Quotient G X) =
      N.relIndex (stabilizer G x) :=
  (rfl)

/-- Modulo the trivial subgroup, `relIndexStabilizerOnOrbit` is the order of the stabilizer. -/
@[simp]
theorem relIndexStabilizerOnOrbit_bot (q : orbitRel.Quotient G X) :
    relIndexStabilizerOnOrbit ⊥ q = cardStabilizerOnOrbit q := by
  induction q using Quotient.inductionOn with | h x => ?_
  rw [relIndexStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk, Subgroup.relIndex_bot_left]

/-- The stabilizer order modulo `N` divides the stabilizer order. -/
theorem relIndexStabilizerOnOrbit_dvd_cardStabilizerOnOrbit (N : Subgroup G) [N.Normal]
    (q : orbitRel.Quotient G X) : relIndexStabilizerOnOrbit N q ∣ cardStabilizerOnOrbit q := by
  induction q using Quotient.inductionOn with | h x => ?_
  rw [relIndexStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk]
  exact Subgroup.relIndex_dvd_card N (stabilizer G x)

/-! ### The mass of a fibre -/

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
theorem finsum_mem_inv_relIndexStabilizerOnOrbit_preimage_orbitRelQuotientMap (N : Subgroup G)
    [N.Normal] {M : Subgroup G} (p : X →[G] Y) {y : Y} (hfin : (p ⁻¹' {y}).Finite)
    (hM : ∀ x, p x = y → N ⊓ stabilizer G x = M) :
    ∑ᶠ q ∈ p.orbitRelQuotientMap ⁻¹' {Quotient.mk'' y}, (relIndexStabilizerOnOrbit N q : ℚ)⁻¹ =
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
  have hle : stabilizer G x ≤ stabilizer G (p x) := fun g hg ↦
    (map_smul p g x).symm.trans (congrArg p hg)
  have hne : (stabilizer G x).relIndex (stabilizer G (p x)) ≠ 0 := by
    rw [← ncard_preimage_singleton_inter_orbit]
    exact (Set.ncard_pos (hfin.inter_of_left _)).2 ⟨x, rfl, mem_orbit_self x⟩ |>.ne'
  rw [hcard, relIndexStabilizerOnOrbit_mk, ← Subgroup.inf_relIndex_right, hM x rfl,
    ← Subgroup.relIndex_mul_relIndex M _ _ (hM x rfl ▸ inf_le_right) hle, Nat.cast_mul,
    div_mul_cancel_right₀ (Nat.cast_ne_zero.2 hne)]

/-- **The mass of a fibre of a map of orbit spaces.** Let `p : X → Y` be equivariant and let
`p⁻¹(y)` be finite. Then the orbits above the orbit of `y`, weighted by the inverses of the orders
of their stabilizers, have mass `|p⁻¹(y)| / |G_y|`. -/
theorem finsum_mem_inv_cardStabilizerOnOrbit_preimage_orbitRelQuotientMap (p : X →[G] Y) {y : Y}
    (hfin : (p ⁻¹' {y}).Finite) :
    ∑ᶠ q ∈ p.orbitRelQuotientMap ⁻¹' {Quotient.mk'' y}, (cardStabilizerOnOrbit q : ℚ)⁻¹ =
      (p ⁻¹' {y}).ncard / Nat.card (stabilizer G y) := by
  simpa using finsum_mem_inv_relIndexStabilizerOnOrbit_preimage_orbitRelQuotientMap ⊥
    (M := ⊥) p hfin fun _ _ ↦ bot_inf_eq _

end TauCeti
