/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.CSA
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.SurfaceGroup.Boundary

/-!
# The algebraic pure mapping class group of a surface group

For a family `p` of elements of a group `G`, `TauCeti.autFixingConjClasses p` is the subgroup of
automorphisms of `G` sending each `p i` to a conjugate of itself. It contains every inner
automorphism, and it is everything when the family is empty.

For the orientable surface group `S⁺(g, m)` and its peripheral elements this is the algebraic pure
mapping class group `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut g m`, the automorphisms
sending each peripheral element `pⱼ` to a conjugate of `pⱼ`. The based action of the pure mapping
class group of a punctured surface on its fundamental group lands in this subgroup, under the
standard presentation of the fundamental group.

Unless the surface is the disc, no peripheral element is conjugate to its inverse: the group
`S⁺(g, m)` is free for `m ≥ 1`, free groups are commutative-transitive and torsion-free, and the
peripheral elements are nontrivial. Hence no element of the pure group sends `pⱼ` to a conjugate of
`pⱼ⁻¹`.

## Main definitions

* `TauCeti.autFixingConjClasses`: the automorphisms fixing the conjugacy class of every member
  of a family.
* `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut`: the algebraic pure mapping class group
  of `S⁺(g, m)`.

## Main results

* `TauCeti.range_conj_le_autFixingConjClasses`: inner automorphisms fix every conjugacy class.
* `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut_zero`: without peripheral elements the
  pure group is the whole automorphism group.
* `TauCeti.SurfaceGroup.Orientable.not_isConj_peripheral_inv`: away from the disc, `pⱼ` is not
  conjugate to `pⱼ⁻¹`.
* `TauCeti.SurfaceGroup.Orientable.not_isConj_apply_peripheral_inv`: away from the disc, no
  element of the pure group sends `pⱼ` to a conjugate of `pⱼ⁻¹`.
* `TauCeti.SurfaceGroup.Orientable.annulusInversion_not_mem_pureMappingClassAut`: the inversion
  of the annulus group `S⁺(0, 2) ≅ ℤ` is an automorphism outside the pure group.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1, where MCG-finiteness is defined through the action of the
  mapping class group on conjugacy classes of representations of the surface group.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {ι : Type*}

/-- The automorphisms of `G` sending each member `p i` of a family to a conjugate of `p i`. -/
def autFixingConjClasses (p : ι → G) : Subgroup (MulAut G) where
  carrier := {φ | ∀ i, IsConj (φ (p i)) (p i)}
  one_mem' _ := IsConj.refl _
  mul_mem' {φ ψ} hφ hψ i := (φ.toMonoidHom.map_isConj (hψ i)).trans (hφ i)
  inv_mem' {φ} hφ i := by
    simpa using ((φ⁻¹ : MulAut G).toMonoidHom.map_isConj (hφ i)).symm

variable {p : ι → G} {φ : MulAut G}

@[simp]
theorem mem_autFixingConjClasses : φ ∈ autFixingConjClasses p ↔ ∀ i, IsConj (φ (p i)) (p i) :=
  Iff.rfl

/-- Inner automorphisms send every element to a conjugate. -/
theorem range_conj_le_autFixingConjClasses (p : ι → G) :
    (MulAut.conj : G →* MulAut G).range ≤ autFixingConjClasses p := by
  rintro _ ⟨c, rfl⟩ i
  exact (isConj_iff.2 ⟨c, rfl⟩).symm

/-- For the empty family every automorphism fixes all the conjugacy classes. -/
theorem autFixingConjClasses_of_isEmpty [IsEmpty ι] (p : ι → G) :
    autFixingConjClasses p = ⊤ :=
  eq_top_iff.2 fun _ _ i ↦ isEmptyElim i

/-- An automorphism fixing the class of `p i` sends `p i` to a conjugate of `(p i)⁻¹` only if
`p i` is conjugate to its inverse. -/
theorem isConj_inv_of_mem_autFixingConjClasses (hφ : φ ∈ autFixingConjClasses p) {i : ι}
    (h : IsConj (φ (p i)) (p i)⁻¹) : IsConj (p i) (p i)⁻¹ :=
  (hφ i).symm.trans h

namespace SurfaceGroup

namespace Orientable

variable {g m : ℕ}

/-- **The algebraic pure mapping class group** of the orientable surface group `S⁺(g, m)`: the
automorphisms sending each peripheral element `pⱼ` to a conjugate of `pⱼ`. -/
abbrev pureMappingClassAut (g m : ℕ) : Subgroup (MulAut (Orientable g m)) :=
  autFixingConjClasses (peripheral g m)

theorem mem_pureMappingClassAut {φ : MulAut (Orientable g m)} :
    φ ∈ pureMappingClassAut g m ↔ ∀ j, IsConj (φ (peripheral g m j)) (peripheral g m j) :=
  Iff.rfl

/-- The pure mapping class group contains every inner automorphism. -/
theorem range_conj_le_pureMappingClassAut :
    (MulAut.conj : Orientable g m →* MulAut (Orientable g m)).range ≤ pureMappingClassAut g m :=
  range_conj_le_autFixingConjClasses _

/-- For a closed surface the pure mapping class group is the whole automorphism group. -/
@[simp]
theorem pureMappingClassAut_zero (g : ℕ) : pureMappingClassAut g 0 = ⊤ :=
  autFixingConjClasses_of_isEmpty _

/-- **Peripheral elements are not conjugate to their inverses.** Unless the surface is the disc
`S⁺(0, 1)`, where `p₁ = 1`, no peripheral element of `S⁺(g, m)` is conjugate to its inverse. -/
theorem not_isConj_peripheral_inv (h : g ≠ 0 ∨ m ≠ 1) (j : Fin m) :
    ¬IsConj (peripheral g m j) (peripheral g m j)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  have hne : peripheral g (m + 1) j ≠ 1 := fun h1 ↦
    not_isOfFinOrder_peripheral h j (h1 ▸ IsOfFinOrder.one)
  exact IsFreeGroup.isCommTransitive.not_isConj_inv hne

/-- Unless the surface is the disc, no element of the pure mapping class group sends a peripheral
element `pⱼ` to a conjugate of `pⱼ⁻¹`. -/
theorem not_isConj_apply_peripheral_inv (h : g ≠ 0 ∨ m ≠ 1) {φ : MulAut (Orientable g m)}
    (hφ : φ ∈ pureMappingClassAut g m) (j : Fin m) :
    ¬IsConj (φ (peripheral g m j)) (peripheral g m j)⁻¹ := fun hj ↦
  not_isConj_peripheral_inv h j (isConj_inv_of_mem_autFixingConjClasses hφ hj)

/-! ### The annulus -/

private theorem peripheral_zero_mul_one_annulus :
    peripheral 0 2 0 * peripheral 0 2 1 = 1 := by
  have h := orientableWord_a_b_peripheral 0 2
  rwa [orientableWord_of_commute finZeroElim, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h

private theorem orientableWord_inv_peripheral_annulus :
    orientableWord (finZeroElim : Fin 0 → Orientable 0 2) finZeroElim
      (fun j ↦ (peripheral 0 2 j)⁻¹) = 1 := by
  rw [orientableWord_of_commute finZeroElim, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← mul_inv_rev, inv_eq_one]
  exact mul_eq_one_comm.1 peripheral_zero_mul_one_annulus

/-- The endomorphism of the annulus group `S⁺(0, 2) ≅ ℤ` inverting both peripheral elements. -/
private def annulusInversionHom : Orientable 0 2 →* Orientable 0 2 :=
  lift finZeroElim finZeroElim (fun j ↦ (peripheral 0 2 j)⁻¹)
    orientableWord_inv_peripheral_annulus

private theorem annulusInversionHom_comp_self :
    annulusInversionHom.comp annulusInversionHom = MonoidHom.id _ := by
  ext j
  · exact j.elim0
  · exact j.elim0
  · simp [annulusInversionHom]

/-- The automorphism of the annulus group `S⁺(0, 2) ≅ ℤ` inverting both peripheral elements. -/
def annulusInversion : MulAut (Orientable 0 2) :=
  MonoidHom.toMulEquiv annulusInversionHom annulusInversionHom annulusInversionHom_comp_self
    annulusInversionHom_comp_self

@[simp]
theorem annulusInversion_peripheral (j : Fin 2) :
    annulusInversion (peripheral 0 2 j) = (peripheral 0 2 j)⁻¹ := by
  simp [annulusInversion, annulusInversionHom]

/-- The automorphism of the annulus group inverting the peripheral elements is not pure: in
`S⁺(0, 2) ≅ ℤ` a peripheral element is conjugate only to itself. -/
theorem annulusInversion_not_mem_pureMappingClassAut :
    annulusInversion ∉ pureMappingClassAut 0 2 := fun h ↦
  not_isConj_apply_peripheral_inv (by decide) h 0 (by
    rw [annulusInversion_peripheral])

end Orientable

end SurfaceGroup

end TauCeti
