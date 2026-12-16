/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.GroupExtension.Basic

/-!
# Commutators of lifts in a group extension

Let `S : 1 → A → E → G → 1` be a group extension. For commuting `x, y ∈ G` and lifts `X, Y ∈ E`,
the commutator `⁅X, Y⁆ = X Y X⁻¹ Y⁻¹` lies over `⁅x, y⁆ = 1`, so it lies in `A`. When the extension
is central it does not depend on the lifts: changing `X` or `Y` by an element of `A` changes
nothing. This element is the *lift commutator* `κ_E(x, y) ∈ A`, `GroupExtension.liftCommutator`.
In any extension it is antisymmetric and `κ_E(x, x) = 1`, for the chosen lifts. In a central
extension it is moreover multiplicative in each variable, trivial when the extension splits, and
natural for maps of extensions.

The class map of a central extension evaluates the homological commutator of `x` and `y` to
`κ_E(x, y)`; see `TauCeti.GroupTheory.GroupExtension.ClassMap`.

## Main definitions

* `GroupExtension.liftCommutator S h`: the lift commutator `κ_E(x, y) ∈ A` of commuting `x, y`.
* `GroupExtension.liftCommutatorHom S hS x`: for a central extension of a commutative group, the
  homomorphism `y ↦ κ_E(x, y)` from the quotient to the kernel.

## Main results

* `GroupExtension.inl_liftCommutator`: in a central extension, the commutator of *any* lifts of
  `x` and `y` is the image of `κ_E(x, y)`.
* `GroupExtension.liftCommutator_eq_one_iff_commute`: in a central extension, `κ_E(x, y) = 1`
  exactly when some, equivalently every, pair of lifts of `x` and `y` commutes.
* `GroupExtension.liftCommutator_symm`: `κ_E(y, x) = κ_E(x, y)⁻¹`.
* `GroupExtension.liftCommutator_mul_left`, `GroupExtension.liftCommutator_mul_right`: in a central
  extension, `κ_E` is multiplicative in each variable.
* `GroupExtension.map_liftCommutator`: naturality of `κ` for maps of central extensions.

## References

* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1 and the proof of Theorem 2.5.
-/

public section

noncomputable section

open scoped commutatorElement

namespace GroupExtension

variable {A E G : Type*} [Group A] [Group E] [Group G] (S : GroupExtension A E G) {x y z : G}

/-- The **lift commutator** `κ_E(x, y) ∈ A` of commuting elements `x, y` of the quotient: the
preimage in `A` of the commutator `X Y X⁻¹ Y⁻¹` of lifts `X, Y` of `x, y`. Here the lifts are
those of `GroupExtension.surjInvRightHom`; for a central extension every choice of lifts gives the
same element (`GroupExtension.inl_liftCommutator`). -/
def liftCommutator (h : Commute x y) : A :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨⁅S.surjInvRightHom x, S.surjInvRightHom y⁆, by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.commutatorElement_mem_ker_iff]
      simpa using h⟩

/-- The defining property of the lift commutator, for the chosen lifts. -/
theorem inl_liftCommutator_surjInvRightHom (h : Commute x y) :
    S.inl (S.liftCommutator h) = ⁅S.surjInvRightHom x, S.surjInvRightHom y⁆ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

/-- **The commutator of any lifts.** In a central extension, the commutator of arbitrary lifts
`X, Y` of commuting `x, y` is the image of `κ_E(x, y)`; in particular it does not change when a
lift is multiplied by an element of the kernel. -/
theorem inl_liftCommutator (hS : S.inl.range ≤ Subgroup.center E) (h : Commute x y) {X Y : E}
    (hX : S.rightHom X = x) (hY : S.rightHom Y = y) :
    S.inl (S.liftCommutator h) = ⁅X, Y⁆ := by
  rw [inl_liftCommutator_surjInvRightHom]
  exact MonoidHom.commutatorElement_eq_of_ker_le_center (S.range_inl_eq_ker_rightHom ▸ hS)
    (by simp [hX]) (by simp [hY])

/-- In a central extension, `κ_E(x, y) = a` exactly when the commutator of some, equivalently
every, pair of lifts of `x` and `y` is the image of `a`. -/
theorem liftCommutator_eq_iff (hS : S.inl.range ≤ Subgroup.center E) (h : Commute x y) {X Y : E}
    (hX : S.rightHom X = x) (hY : S.rightHom Y = y) {a : A} :
    S.liftCommutator h = a ↔ ⁅X, Y⁆ = S.inl a := by
  rw [← S.inl_liftCommutator hS h hX hY, S.inl_injective.eq_iff]

/-- In a central extension, `κ_E(x, y) = 1` exactly when some, equivalently every, pair of lifts
of `x` and `y` commutes. -/
theorem liftCommutator_eq_one_iff_commute (hS : S.inl.range ≤ Subgroup.center E)
    (h : Commute x y) {X Y : E} (hX : S.rightHom X = x) (hY : S.rightHom Y = y) :
    S.liftCommutator h = 1 ↔ Commute X Y := by
  rw [S.liftCommutator_eq_iff hS h hX hY, map_one, commutatorElement_eq_one_iff_commute]

/-- `κ_E(y, x) = κ_E(x, y)⁻¹`. -/
theorem liftCommutator_symm (h : Commute x y) :
    S.liftCommutator h.symm = (S.liftCommutator h)⁻¹ := by
  apply S.inl_injective
  rw [map_inv, inl_liftCommutator_surjInvRightHom, inl_liftCommutator_surjInvRightHom,
    commutatorElement_inv]

/-- `κ_E(x, x) = 1`. -/
@[simp]
theorem liftCommutator_self (x : G) : S.liftCommutator (Commute.refl x) = 1 := by
  apply S.inl_injective
  rw [inl_liftCommutator_surjInvRightHom, commutatorElement_self, map_one]

/-- In a central extension, `κ_E(1, y) = 1`. Centrality is needed: the chosen lift of `1` is an
element of the kernel, which in general need not commute with the lift of `y`. -/
@[simp]
theorem liftCommutator_one_left (hS : S.inl.range ≤ Subgroup.center E) (y : G) :
    S.liftCommutator (Commute.one_left y) = 1 := by
  rw [S.liftCommutator_eq_iff hS _ (map_one S.rightHom) (S.surjInvRightHom.rightHom_section y),
    commutatorElement_one_left, map_one]

/-- In a central extension, `κ_E(x, 1) = 1`. -/
@[simp]
theorem liftCommutator_one_right (hS : S.inl.range ≤ Subgroup.center E) (x : G) :
    S.liftCommutator (Commute.one_right x) = 1 := by
  rw [S.liftCommutator_eq_iff hS _ (S.surjInvRightHom.rightHom_section x) (map_one S.rightHom),
    commutatorElement_one_right, map_one]

/-- In a central extension, `κ_E(x y, z) = κ_E(x, z) κ_E(y, z)`. -/
theorem liftCommutator_mul_left (hS : S.inl.range ≤ Subgroup.center E) (hxz : Commute x z)
    (hyz : Commute y z) :
    S.liftCommutator (hxz.mul_left hyz) = S.liftCommutator hxz * S.liftCommutator hyz := by
  apply S.inl_injective
  rw [S.inl_liftCommutator hS _ (X := S.surjInvRightHom x * S.surjInvRightHom y)
      (by simp) (S.surjInvRightHom.rightHom_section z), commutatorElement_mul_left_eq_conj_mul,
    ← S.inl_liftCommutator_surjInvRightHom hyz, ← S.inl_liftCommutator_surjInvRightHom hxz,
    conj_inl_of_le_center hS, map_mul]
  exact (Subgroup.mem_center_iff.mp (hS ⟨_, rfl⟩) _).symm

/-- In a central extension, `κ_E(x, y z) = κ_E(x, y) κ_E(x, z)`. -/
theorem liftCommutator_mul_right (hS : S.inl.range ≤ Subgroup.center E) (hxy : Commute x y)
    (hxz : Commute x z) :
    S.liftCommutator (hxy.mul_right hxz) = S.liftCommutator hxy * S.liftCommutator hxz := by
  apply S.inl_injective
  rw [S.inl_liftCommutator hS _ (S.surjInvRightHom.rightHom_section x)
      (Y := S.surjInvRightHom y * S.surjInvRightHom z) (by simp),
    commutatorElement_mul_right_eq_mul_conj, ← S.inl_liftCommutator_surjInvRightHom hxy,
    ← S.inl_liftCommutator_surjInvRightHom hxz, mul_assoc _ (S.surjInvRightHom y),
    mul_assoc (S.inl _), conj_inl_of_le_center hS, map_mul]

section CommGroup

variable {Q : Type*} [CommGroup Q] (S : GroupExtension A E Q)

/-- **The lift commutator with a fixed element, as a homomorphism.** In a central extension of a
commutative group `Q`, the lift commutator `y ↦ κ_E(x, y)` with a fixed `x` is a homomorphism from
`Q` to the kernel. -/
def liftCommutatorHom (hS : S.inl.range ≤ Subgroup.center E) (x : Q) : Q →* A :=
  MonoidHom.mk' (fun y ↦ S.liftCommutator (Commute.all x y)) fun _ _ ↦
    S.liftCommutator_mul_right hS _ _

@[simp]
theorem liftCommutatorHom_apply (hS : S.inl.range ≤ Subgroup.center E) (x y : Q) :
    S.liftCommutatorHom hS x y = S.liftCommutator (Commute.all x y) :=
  (rfl)

/-- In a central extension of a commutative group, the commutator of two elements of `E` is the
image of the lift commutator homomorphism at their images in the quotient. -/
theorem inl_liftCommutatorHom (hS : S.inl.range ≤ Subgroup.center E) (X Y : E) :
    S.inl (S.liftCommutatorHom hS (S.rightHom X) (S.rightHom Y)) = ⁅X, Y⁆ :=
  S.inl_liftCommutator hS (Commute.all _ _) rfl rfl

end CommGroup

/-- In a split central extension every lift commutator is trivial: the values of a splitting at
commuting elements are commuting lifts. -/
theorem liftCommutator_eq_one_of_splitting (hS : S.inl.range ≤ Subgroup.center E)
    (s : S.Splitting) (h : Commute x y) : S.liftCommutator h = 1 := by
  rw [S.liftCommutator_eq_iff hS h (s.rightHom_splitting x) (s.rightHom_splitting y),
    ← map_commutatorElement, commutatorElement_eq_one_iff_commute.2 h, map_one, map_one]

/-- **Naturality of the lift commutator.** Let `φ : E →* E'` be a map of extensions restricting to
`α : A →* A'` on the kernels and inducing `β : G →* G'` on the quotients. If the target extension
is central, then `κ_{E'}(β x, β y) = α (κ_E(x, y))`. -/
theorem map_liftCommutator {A' E' G' : Type*} [Group A'] [Group E'] [Group G']
    {S' : GroupExtension A' E' G'} (hS' : S'.inl.range ≤ Subgroup.center E') (φ : E →* E')
    (α : A →* A') (β : G →* G') (hinl : φ.comp S.inl = S'.inl.comp α)
    (hright : S'.rightHom.comp φ = β.comp S.rightHom) (h : Commute x y) :
    S'.liftCommutator (h.map β) = α (S.liftCommutator h) := by
  rw [S'.liftCommutator_eq_iff hS' _ (S.surjInvRightHom.rightHom_map_section φ β hright x)
      (S.surjInvRightHom.rightHom_map_section φ β hright y), ← MonoidHom.comp_apply S'.inl, ← hinl,
    MonoidHom.comp_apply, inl_liftCommutator_surjInvRightHom, map_commutatorElement]

end GroupExtension
