/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.Index.Basic

/-!
# The order of a stabilizer modulo a normal subgroup

Let `G` act on `X` and let `N` be a normal subgroup of `G`. The image in `G ⧸ N` of the stabilizer
`G_x` of a point `x` has order `[G_x : N ∩ G_x]`, which is constant on orbits. This file defines the
resulting function `Subgroup.relIndexStabilizerOnOrbit N` on the orbit space. For `N = ⊥` it is the
order `TauCeti.cardStabilizerOnOrbit` of the stabilizer. In general it can be finite when the
stabilizer is infinite, for instance when `N` is a central subgroup fixing every point.

## Main definitions

* `Subgroup.relIndexStabilizerOnOrbit N q`: the index of `N ∩ G_x` in the stabilizer `G_x` of a
  point `x` of the orbit `q`, or `0` if this index is infinite.

## Main results

* `Subgroup.relIndexStabilizerOnOrbit_dvd_orbitRelQuotientMap`: the order modulo `N` at an orbit
  divides the order at its image under an equivariant map.
* `Subgroup.inf_stabilizer_quotientGroup_mk_of_le_center`: a subgroup acting through the centre of a
  group meets the stabilizers of all the points of a coset space in the same subgroup.
-/

public section

open MulAction

open scoped Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- The index of `N ∩ G_x` in the stabilizer `G_x` is the same at all points of an orbit, for a
normal subgroup `N`. -/
theorem relIndex_stabilizer_smul (N : Subgroup G) [N.Normal] (g : G) (x : X) :
    N.relIndex (stabilizer G (g • x)) = N.relIndex (stabilizer G x) := by
  rw [← conj_smul_stabilizer]
  conv_lhs => rw [← Normal.conj_smul_eq_self g N]
  exact relIndex_pointwise_smul _ _ _

/-- **The stabilizer order modulo a normal subgroup, as a function on the orbit space**: the index
`[G_x : N ∩ G_x]` for any point `x` of the orbit. It is the order of the image of `G_x` in `G ⧸ N`,
and it is `0` when that image is infinite. -/
noncomputable def relIndexStabilizerOnOrbit (N : Subgroup G) [N.Normal]
    (q : orbitRel.Quotient G X) : ℕ :=
  Quotient.liftOn' q (fun x ↦ N.relIndex (stabilizer G x)) fun _ x ⟨g, hg⟩ ↦
    hg ▸ N.relIndex_stabilizer_smul g x

/-- On the orbit of `x`, `relIndexStabilizerOnOrbit N` is the index of `N ∩ G_x` in `G_x`. -/
@[simp]
theorem relIndexStabilizerOnOrbit_mk (N : Subgroup G) [N.Normal] (x : X) :
    N.relIndexStabilizerOnOrbit (Quotient.mk'' x : orbitRel.Quotient G X) =
      N.relIndex (stabilizer G x) :=
  (rfl)

/-- Modulo the trivial subgroup, `relIndexStabilizerOnOrbit` is the order of the stabilizer. -/
@[simp]
theorem relIndexStabilizerOnOrbit_bot (q : orbitRel.Quotient G X) :
    (⊥ : Subgroup G).relIndexStabilizerOnOrbit q = TauCeti.cardStabilizerOnOrbit q := by
  induction q using Quotient.inductionOn with | h x => ?_
  rw [relIndexStabilizerOnOrbit_mk, TauCeti.cardStabilizerOnOrbit_mk, relIndex_bot_left]

/-- The stabilizer order modulo `N` divides the stabilizer order. -/
theorem relIndexStabilizerOnOrbit_dvd_cardStabilizerOnOrbit (N : Subgroup G) [N.Normal]
    (q : orbitRel.Quotient G X) :
    N.relIndexStabilizerOnOrbit q ∣ TauCeti.cardStabilizerOnOrbit q := by
  induction q using Quotient.inductionOn with | h x => ?_
  rw [relIndexStabilizerOnOrbit_mk, TauCeti.cardStabilizerOnOrbit_mk]
  exact N.relIndex_dvd_card (stabilizer G x)

/-- The stabilizer order modulo `N` of an orbit divides the one of its image under an equivariant
map. -/
theorem relIndexStabilizerOnOrbit_dvd_orbitRelQuotientMap {Y : Type*} [MulAction G Y]
    (N : Subgroup G) [N.Normal] (p : X →[G] Y) (q : orbitRel.Quotient G X) :
    N.relIndexStabilizerOnOrbit q ∣ N.relIndexStabilizerOnOrbit (p.orbitRelQuotientMap q) := by
  induction q using Quotient.inductionOn with | h x => ?_
  rw [MulActionHom.orbitRelQuotientMap_mk, relIndexStabilizerOnOrbit_mk]
  exact relIndex_dvd_of_le_right (p.stabilizer_le_of_apply_eq rfl)

/-- **Subgroups acting through the centre meet all coset stabilizers alike.** Let `Γ` act on `G ⧸ U`
through `φ : Γ →* G`, and let `φ` send `N ≤ Γ` into the centre of `G`. Then `N` meets the stabilizer
of every coset `g U` in the same subgroup `N ∩ φ⁻¹(U)`. -/
theorem inf_stabilizer_quotientGroup_mk_of_le_center {Γ : Type*} [Group Γ] (φ : Γ →* G)
    {U : Subgroup G} [MulAction Γ (G ⧸ U)]
    (hφ : ∀ (γ : Γ) (g : G), γ • (g : G ⧸ U) = ((φ γ * g : G) : G ⧸ U)) {N : Subgroup Γ}
    (hN : N ≤ (center G).comap φ) (g : G) :
    N ⊓ stabilizer Γ (g : G ⧸ U) = N ⊓ U.comap φ := by
  ext γ
  rw [mem_inf, mem_inf, mem_stabilizer_iff, hφ, eq_comm, QuotientGroup.eq, mem_comap]
  refine and_congr_right fun hγ ↦ ?_
  rw [← mem_center_iff.1 (hN hγ) g, inv_mul_cancel_left]

end Subgroup
