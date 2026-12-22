/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Centralizers of elements of a normal extraspecial subgroup

Let `Q` be a normal subgroup of a group `G` that is extraspecial for a prime `p`, and let `a` be
an element of `Q` outside the centre `Z(Q)`. This file computes the centralizer `C_G(a)` and the
conjugacy class of `a` in `G` from the action of `G` on `Q / Z(Q)` induced by conjugation.

Inside `Q`, the conjugacy class of `a` is the coset `a Z(Q)`, and the centralizer `C_Q(a)` has
index `p` (`TauCeti.IsExtraspecial.isConj_iff_mul_inv_mem_center`,
`TauCeti.IsExtraspecial.index_centralizer_singleton`). Hence an element `g` of `G` stabilizes the
coset `a Z(Q)` exactly when `g a g⁻¹` is conjugate to `a` under `Q`, that is, when `g` lies in
`C_G(a) Q` (`TauCeti.IsExtraspecial.mem_centralizer_singleton_sup_iff`). The subgroup `C_G(a)`
meets `Q` in `C_Q(a)`, of index `p` in `Q`
(`TauCeti.IsExtraspecial.relIndex_centralizer_singleton`), so the order of `C_G(a) Q` is `p` times
that of `C_G(a)` (`TauCeti.IsExtraspecial.natCard_centralizer_singleton_sup`). In the same way,
two elements `a` and `b` of `Q`, with `a` not central, are conjugate in `G` exactly when some
conjugate of `b` under `G` lies in `a Z(Q)`
(`TauCeti.IsExtraspecial.isConj_coe_iff_exists_mul_inv_mem_center`).

As in `TauCeti.GroupTheory.NormalSubgroup.Extraspecial.Basic`, the quotient `Q / Z(Q)` is
presented by a homomorphism `φ` from `Q` to an additive group `V` on which `G` acts, with kernel
`Z(Q)` and with `φ (g * q * g⁻¹) = g • φ q`; it need not be surjective, and only the addition and
the zero of `V` are used. In these terms:

* `C_G(a) Q` is the stabilizer of `φ a` in `G`
  (`TauCeti.IsExtraspecial.centralizer_singleton_sup_eq_stabilizer`);
* `a` and `b` are conjugate in `G` exactly when `φ a` and `φ b` lie in one orbit of `G`
  (`TauCeti.IsExtraspecial.isConj_coe_iff_mem_orbit`).

A second form starts from a surjection `π : G → H` with extraspecial kernel `Q` and from an action
of `H` on `V`, with `φ (g * q * g⁻¹) = π g • φ q`. Then `π` maps `C_G(a)` onto the stabilizer of
`φ a` in `H` (`TauCeti.IsExtraspecial.map_centralizer_singleton_eq_stabilizer`), with kernel
`C_G(a) ∩ Q`, so that `|C_G(a)| * p = |Q| * |Stab_H(φ a)|`
(`TauCeti.IsExtraspecial.natCard_centralizer_singleton_mul`), and `a` and `b` are conjugate in `G`
exactly when `φ a` and `φ b` lie in one orbit of `H`
(`TauCeti.IsExtraspecial.isConj_coe_ker_iff_mem_orbit`).

The smallest example is `G = SL(2, 3)`, with `Q` the quaternion group, `H` cyclic of order three
and `V` the plane over the field with two elements, on which a generator of `H` permutes the
three nonzero vectors cyclically. The stabilizer in `H` of a nonzero vector is trivial, so the
centralizer in `SL(2, 3)` of an element of order four has order `8 * 1 / 2 = 4`, and the six
elements of order four form one conjugacy class. The example that motivates the file is the
centralizer `2^{1+24}.Co₁` of a `2B` involution of the Monster, where `V` is the Leech lattice
modulo two: for `a` in `Q` mapping to the class of a minimal vector of the Leech lattice, whose
stabilizer in the first Conway group is the second Conway group, the centralizer of `a` in this
group has order `2^24 * |Co₂|`.

The element `a` must not be central in `Q`. The extraspecial group `Q` of order `27` and
exponent `3` has an automorphism of order two that inverts its centre. In the semidirect product
`G` of `Q` with the group of order two that this automorphism generates, a nontrivial central
element `a` of `Q` has `C_G(a) Q = Q`, whereas the stabilizer of `φ a = 0` is `G`.

## Main results

* `TauCeti.IsExtraspecial.relIndex_centralizer_singleton`: `C_G(a) ∩ Q` has index `p` in `Q`.
* `TauCeti.IsExtraspecial.mem_centralizer_singleton_sup_iff`: `C_G(a) Q` consists of the `g` with
  `g a g⁻¹ ∈ a Z(Q)`.
* `TauCeti.IsExtraspecial.centralizer_singleton_sup_eq_stabilizer`: `C_G(a) Q` is the stabilizer
  of the class of `a` in `Q / Z(Q)`.
* `TauCeti.IsExtraspecial.map_centralizer_singleton_eq_stabilizer`: the image of `C_G(a)` in
  `H = G / Q` is the stabilizer of the class of `a`.
* `TauCeti.IsExtraspecial.natCard_centralizer_singleton_mul`: the order of `C_G(a)`.
* `TauCeti.IsExtraspecial.isConj_coe_iff_mem_orbit`,
  `TauCeti.IsExtraspecial.isConj_coe_ker_iff_mem_orbit`: conjugacy in `G` of noncentral elements
  of `Q` is the orbit relation on `Q / Z(Q)`.

## References

* D. Gorenstein, *Finite Groups*, second edition, Chelsea, 1980, Chapter 5, §5.
* M. Aschbacher, *Finite Group Theory*, second edition, Cambridge University Press, 2000, §23.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037
  (the centralizer `2^{1+24}.Co₁` of a `2B` involution of the Monster).
-/

public section

open Function MulAction Subgroup

open scoped commutatorElement

namespace TauCeti.IsExtraspecial

/-- Let `φ` be a homomorphism from a group `Q` to `V`, written additively, whose kernel is the
centre of `Q`, and let `x` be an element of `Q` with image `v`. Then `x` lies in the coset
`a Z(Q)` if and only if `v` is the image of `a`. -/
private theorem mul_inv_mem_center_iff_of_map_eq {Q V : Type*} [Group Q] [AddZeroClass V]
    {φ : Q →* Multiplicative V} (hker : φ.ker = center Q) {x a : Q} {v : V}
    (hx : φ x = .ofAdd v) : x * a⁻¹ ∈ center Q ↔ v = (φ a).toAdd := by
  rw [← hker, ← div_eq_mul_inv, φ.div_mem_ker_iff, hx]
  -- `Multiplicative.toAdd` is by definition the inverse of the equivalence `Multiplicative.ofAdd`.
  exact Multiplicative.ofAdd.eq_symm_apply.symm

variable {p : ℕ} {G : Type*} [Group G]

section Subgroup

variable {Q : Subgroup G} (hQ : IsExtraspecial p Q) {a b : Q}

include hQ

/-- **The centralizer in `G` of a noncentral element of an extraspecial subgroup `Q`** meets `Q`
in a subgroup of index `p`. -/
theorem relIndex_centralizer_singleton (ha : a ∉ center Q) :
    (centralizer {(a : G)}).relIndex Q = p := by
  have h : (centralizer {(a : G)}).subgroupOf Q = centralizer {a} := by
    simpa using comap_centralizer_image_of_injective Q.subtype_injective {a}
  rw [relIndex, h, hQ.index_centralizer_singleton ha]

variable [Q.Normal]

/-- Let `Q` be a normal extraspecial subgroup of a group `G`, and `a` an element of `Q` that is
not central in `Q`. An element `g` of `G` lies in `C_G(a) Q` if and only if `g a g⁻¹` lies in the
coset `a Z(Q)`, which is the conjugacy class of `a` in `Q`. -/
theorem mem_centralizer_singleton_sup_iff (ha : a ∉ center Q) {g : G} :
    g ∈ centralizer {(a : G)} ⊔ Q ↔ MulAut.conjNormal g a * a⁻¹ ∈ center Q := by
  constructor
  · rw [sup_comm, mem_sup_of_normal_left]
    rintro ⟨q, hq, c, hc, rfl⟩
    have hc' : MulAut.conjNormal c a = a :=
      Subtype.ext <| by
        rw [MulAut.conjNormal_apply, (mem_centralizer_singleton_iff.1 hc).eq, mul_inv_cancel_right]
    have hq' : MulAut.conjNormal q a * a⁻¹ = ⁅(⟨q, hq⟩ : Q), a⁆ :=
      Subtype.ext <| by simp [commutatorElement_def]
    rw [map_mul, MulAut.mul_apply, hc', hq']
    exact hQ.commutatorElement_mem_center _ _
  · intro h
    obtain ⟨u, hu⟩ := isConj_iff.1 ((hQ.isConj_iff_mul_inv_mem_center ha).2 h)
    have hu' : g * a = u * a * (u : G)⁻¹ * g := by
      simpa [mul_inv_eq_iff_eq_mul] using congrArg Subtype.val hu.symm
    have hc : (u : G)⁻¹ * g ∈ centralizer {(a : G)} := by
      rw [mem_centralizer_singleton_iff, commute_iff_eq, mul_assoc, hu']
      group
    simpa [sup_comm] using mul_mem_sup u.property hc

/-- Let `Q` be a normal extraspecial subgroup of a group `G`, and `a` an element of `Q` that is
not central in `Q`. The order of `C_G(a) Q` is `p` times the order of the centralizer `C_G(a)`. -/
theorem natCard_centralizer_singleton_sup (ha : a ∉ center Q) :
    Nat.card (centralizer {(a : G)} ⊔ Q : Subgroup G) = p * Nat.card (centralizer {(a : G)}) := by
  have h₁ := relIndex_mul_card (H := Q) (K := centralizer {(a : G)} ⊔ Q)
  have h₂ := relIndex_mul_card (H := Q) (K := centralizer {(a : G)})
  have h₃ := relIndex_mul_card (H := centralizer {(a : G)}) (K := Q)
  rw [relIndex_sup_right, inf_of_le_left le_sup_right] at h₁
  rw [hQ.relIndex_centralizer_singleton ha, inf_comm] at h₃
  rw [← h₁, ← h₂, ← h₃]
  ring

/-- **Conjugacy of elements of a normal extraspecial subgroup.** Let `Q` be a normal extraspecial
subgroup of a group `G`, and `a` and `b` elements of `Q`, with `a` not central in `Q`. Then `a`
and `b` are conjugate in `G` if and only if some conjugate of `b` under `G` lies in the coset
`a Z(Q)`. -/
theorem isConj_coe_iff_exists_mul_inv_mem_center (ha : a ∉ center Q) :
    IsConj (a : G) (b : G) ↔ ∃ g : G, MulAut.conjNormal g b * a⁻¹ ∈ center Q := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    have hg' : MulAut.conjNormal g⁻¹ b = a := Subtype.ext <| by simp [← hg, mul_assoc]
    exact ⟨g⁻¹, by rw [hg', mul_inv_cancel]; exact one_mem _⟩
  · rintro ⟨g, hg⟩
    have h := Q.subtype.map_isConj ((hQ.isConj_iff_mul_inv_mem_center ha).2 hg)
    exact h.trans (isConj_iff.2 ⟨g⁻¹, by simp [mul_assoc]⟩)

variable {V : Type*} [AddZeroClass V] [MulAction G V] {φ : Q →* Multiplicative V}

/-- **The stabilizer of a class modulo the centre of a normal extraspecial subgroup.** Let `Q` be
a normal extraspecial subgroup of a group `G`, and `φ` a homomorphism from `Q` to `V`, written
additively, where `G` acts on `V`, with kernel the centre of `Q` and with
`φ (g * q * g⁻¹) = g • φ q`. For an element `a` of `Q` that is not central in `Q`, the stabilizer
of `φ a` in `G` is `C_G(a) Q`. -/
theorem centralizer_singleton_sup_eq_stabilizer (hker : φ.ker = center Q)
    (hφ : ∀ (g : G) (q : Q), φ (MulAut.conjNormal g q) = .ofAdd (g • (φ q).toAdd))
    (ha : a ∉ center Q) :
    centralizer {(a : G)} ⊔ Q = stabilizer G (φ a).toAdd := by
  ext g
  rw [hQ.mem_centralizer_singleton_sup_iff ha, mul_inv_mem_center_iff_of_map_eq hker (hφ g a),
    mem_stabilizer_iff]

/-- **Conjugacy of elements of a normal extraspecial subgroup, in terms of orbits.** Let `Q` be a
normal extraspecial subgroup of a group `G`, and `φ` a homomorphism from `Q` to `V`, written
additively, where `G` acts on `V`, with kernel the centre of `Q` and with
`φ (g * q * g⁻¹) = g • φ q`. Two elements `a` and `b` of `Q`, with `a` not central in `Q`, are
conjugate in `G` if and only if `φ a` and `φ b` lie in the same orbit of `G`. -/
theorem isConj_coe_iff_mem_orbit (hker : φ.ker = center Q)
    (hφ : ∀ (g : G) (q : Q), φ (MulAut.conjNormal g q) = .ofAdd (g • (φ q).toAdd))
    (ha : a ∉ center Q) :
    IsConj (a : G) (b : G) ↔ (φ b).toAdd ∈ orbit G (φ a).toAdd := by
  rw [hQ.isConj_coe_iff_exists_mul_inv_mem_center ha, mem_orbit_symm, mem_orbit_iff]
  exact exists_congr fun g ↦ mul_inv_mem_center_iff_of_map_eq hker (hφ g b)

end Subgroup

section Ker

variable {H V : Type*} [Group H] [AddZeroClass V] [MulAction H V] {π : G →* H}
  (hQ : IsExtraspecial p π.ker) {a b : π.ker} {φ : π.ker →* Multiplicative V}

include hQ

/-- **The image of the centralizer of an element of an extraspecial kernel.** Let `π` be a
homomorphism from a group `G` onto a group `H`, with extraspecial kernel `Q`, and `φ` a
homomorphism from `Q` to `V`, written additively, where `H` acts on `V`, with kernel the centre
of `Q` and with `φ (g * q * g⁻¹) = π g • φ q`. For an element `a` of `Q` that is not central in
`Q`, the image under `π` of the centralizer of `a` in `G` is the stabilizer of `φ a` in `H`. -/
theorem map_centralizer_singleton_eq_stabilizer (hπ : Surjective π) (hker : φ.ker = center π.ker)
    (hφ : ∀ (g : G) (q : π.ker), φ (MulAut.conjNormal g q) = .ofAdd (π g • (φ q).toAdd))
    (ha : a ∉ center π.ker) :
    (centralizer {(a : G)}).map π = stabilizer H (φ a).toAdd := by
  ext h
  obtain ⟨g, rfl⟩ := hπ h
  rw [← mem_comap, comap_map_eq, hQ.mem_centralizer_singleton_sup_iff ha,
    mul_inv_mem_center_iff_of_map_eq hker (hφ g a), mem_stabilizer_iff]

/-- **The order of the centralizer of an element of an extraspecial kernel.** Let `π` be a
homomorphism from a group `G` onto a group `H`, with extraspecial kernel `Q`, and `φ` a
homomorphism from `Q` to `V`, written additively, where `H` acts on `V`, with kernel the centre
of `Q` and with `φ (g * q * g⁻¹) = π g • φ q`. For an element `a` of `Q` that is not central in
`Q`, the order of the centralizer of `a` in `G`, multiplied by `p`, is the product of the orders
of `Q` and of the stabilizer of `φ a` in `H`: the centralizer maps onto this stabilizer, and
meets `Q` in a subgroup of index `p`. -/
theorem natCard_centralizer_singleton_mul (hπ : Surjective π) (hker : φ.ker = center π.ker)
    (hφ : ∀ (g : G) (q : π.ker), φ (MulAut.conjNormal g q) = .ofAdd (π g • (φ q).toAdd))
    (ha : a ∉ center π.ker) :
    Nat.card (centralizer {(a : G)}) * p =
      Nat.card π.ker * Nat.card (stabilizer H (φ a).toAdd) := by
  have h₁ := relIndex_mul_card (H := π.ker) (K := centralizer {(a : G)})
  have h₂ := relIndex_mul_card (H := centralizer {(a : G)}) (K := π.ker)
  rw [relIndex_ker, hQ.map_centralizer_singleton_eq_stabilizer hπ hker hφ ha] at h₁
  rw [hQ.relIndex_centralizer_singleton ha, inf_comm] at h₂
  rw [← h₁, ← h₂]
  ring

/-- **Conjugacy of elements of an extraspecial kernel, in terms of orbits.** Let `π` be a
homomorphism from a group `G` onto a group `H`, with extraspecial kernel `Q`, and `φ` a
homomorphism from `Q` to `V`, written additively, where `H` acts on `V`, with kernel the centre
of `Q` and with `φ (g * q * g⁻¹) = π g • φ q`. Two elements `a` and `b` of `Q`, with `a` not
central in `Q`, are conjugate in `G` if and only if `φ a` and `φ b` lie in the same orbit of
`H`. -/
theorem isConj_coe_ker_iff_mem_orbit (hπ : Surjective π) (hker : φ.ker = center π.ker)
    (hφ : ∀ (g : G) (q : π.ker), φ (MulAut.conjNormal g q) = .ofAdd (π g • (φ q).toAdd))
    (ha : a ∉ center π.ker) :
    IsConj (a : G) (b : G) ↔ (φ b).toAdd ∈ orbit H (φ a).toAdd := by
  rw [hQ.isConj_coe_iff_exists_mul_inv_mem_center ha, mem_orbit_symm, mem_orbit_iff, hπ.exists]
  exact exists_congr fun g ↦ mul_inv_mem_center_iff_of_map_eq hker (hφ g b)

end Ker

end TauCeti.IsExtraspecial
