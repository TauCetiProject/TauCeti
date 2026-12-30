/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.Congruence.Hom

/-!
# The quotient of a commutative monoid by a submonoid

For a submonoid `S` of a commutative monoid `M`, the congruence `S.quotientCon` relates `x` and `y`
if `x * a = y * b` for some `a` and `b` in `S`. It is the smallest congruence relating every element
of `S` to `1` (`Submonoid.quotientCon_le_iff`), so its quotient is the cokernel of the inclusion of
`S` in the category of commutative monoids: a homomorphism that is trivial on `S` factors through it
by `Con.lift` and `Submonoid.quotientCon_le_ker_iff`.

## Main definitions

* `Submonoid.quotientCon`, `AddSubmonoid.quotientAddCon`: the congruence defined by a submonoid.
* `Submonoid.quotientConCommGroup`, `AddSubmonoid.quotientAddConAddCommGroup`: the group structure
  on its quotient when every element of `M` has a multiple in `S`.

## Main results

* `Submonoid.isUnit_coe_quotientCon_iff`: the class of `x` is invertible if and only if `x` has a
  multiple in `S`.
-/

public section

namespace Submonoid

variable {M : Type*} [CommMonoid M] (S : Submonoid M)

/-- The congruence defined by a submonoid `S` of a commutative monoid: `x` and `y` are related if
they become equal after multiplying each by an element of `S`. -/
@[to_additive quotientAddCon
  /-- The congruence defined by a submonoid `S` of an additive commutative monoid: `x`
and `y` are related if they become equal after adding an element of `S` to each. -/]
def quotientCon : Con M where
  r x y := ∃ a ∈ S, ∃ b ∈ S, x * a = y * b
  iseqv :=
    { refl x := ⟨1, one_mem S, 1, one_mem S, rfl⟩
      symm := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.symm⟩
      trans := fun ⟨a, ha, b, hb, h⟩ ⟨a', ha', b', hb', h'⟩ ↦
        ⟨a * a', mul_mem ha ha', b' * b, mul_mem hb' hb, by
          rw [← mul_assoc, h, mul_right_comm, h', mul_assoc]⟩ }
  mul' := fun ⟨a, ha, b, hb, h⟩ ⟨a', ha', b', hb', h'⟩ ↦
    ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', by
      rw [mul_mul_mul_comm, h, h', mul_mul_mul_comm]⟩

variable {S}

/-- Two elements are related if and only if they become equal after multiplying each by an element
of `S`. -/
@[to_additive quotientAddCon_rel_iff
  /-- Two elements are related if and only if they become equal after adding an element
of `S` to each. -/]
theorem quotientCon_rel_iff {x y : M} : S.quotientCon x y ↔ ∃ a ∈ S, ∃ b ∈ S, x * a = y * b :=
  Con.rel_mk

/-- The elements of `S` are related to `1`. -/
@[to_additive quotientAddCon_zero_of_mem
  /-- The elements of `S` are related to `0`. -/]
theorem quotientCon_one_of_mem {x : M} (hx : x ∈ S) : S.quotientCon x 1 :=
  quotientCon_rel_iff.2 ⟨1, one_mem S, x, hx, by rw [mul_one, one_mul]⟩

/-- `S.quotientCon` is the smallest congruence relating every element of `S` to `1`. -/
@[to_additive quotientAddCon_le_iff
  /-- `S.quotientAddCon` is the smallest congruence relating every element of `S` to
`0`. -/]
theorem quotientCon_le_iff {c : Con M} : S.quotientCon ≤ c ↔ ∀ x ∈ S, c x 1 := by
  refine ⟨fun h x hx ↦ h (quotientCon_one_of_mem hx), fun h x y hxy ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := quotientCon_rel_iff.1 hxy
  have key (z : M) {s : M} (hs : s ∈ S) : c (z * s) z := by
    simpa using c.mul (c.refl z) (h s hs)
  exact c.trans (c.symm (key x ha)) (hab ▸ key y hb)

/-- A homomorphism is compatible with `S.quotientCon`, and so factors through its quotient, if and
only if it is trivial on `S`. -/
@[to_additive quotientAddCon_le_ker_iff
  /-- A homomorphism is compatible with `S.quotientAddCon`, and so factors through its
quotient, if and only if it vanishes on `S`. -/]
theorem quotientCon_le_ker_iff {N : Type*} [MulOneClass N] {f : M →* N} :
    S.quotientCon ≤ Con.ker f ↔ S ≤ MonoidHom.mker f := by
  simp [quotientCon_le_iff, IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_mker]

/-- The class of `x` in the quotient by `S.quotientCon` is invertible if and only if `x` has a
multiple in `S`. -/
@[to_additive isAddUnit_coe_quotientAddCon_iff
  /-- The class of `x` in the quotient by `S.quotientAddCon` has a negative if and only if `x + y`
lies in `S` for some `y`. -/]
theorem isUnit_coe_quotientCon_iff {x : M} :
    IsUnit (x : S.quotientCon.Quotient) ↔ ∃ y, x * y ∈ S := by
  rw [isUnit_iff_exists_inv]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨y, S.quotientCon.eq.2 (quotientCon_one_of_mem hy)⟩⟩
  obtain ⟨y, rfl⟩ := Con.mk'_surjective y
  obtain ⟨a, -, b, hb, h⟩ := quotientCon_rel_iff.1 (S.quotientCon.eq.1 hy)
  exact ⟨y * a, by rw [← mul_assoc, h, one_mul]; exact hb⟩

/-- If every element of `M` has a multiple in `S`, the quotient by `S.quotientCon` is a group. -/
@[to_additive quotientAddConAddCommGroup
  /-- If for every `x` some `x + y` lies in `S`, the quotient by `S.quotientAddCon` is a group. -/]
noncomputable abbrev quotientConCommGroup (h : ∀ x, ∃ y, x * y ∈ S) :
    CommGroup S.quotientCon.Quotient :=
  have hu (x : S.quotientCon.Quotient) : IsUnit x := by
    obtain ⟨x, rfl⟩ := Con.mk'_surjective x
    exact isUnit_coe_quotientCon_iff.2 (h x)
  { (inferInstance : CommMonoid S.quotientCon.Quotient) with
    inv x := ↑(hu x).unit⁻¹
    inv_mul_cancel x := (hu x).val_inv_mul }

end Submonoid
