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
by `Con.lift` and `Submonoid.quotientCon_le_ker_iff`. If every element of `M` has an inverse up to
`S`, the quotient is a group.

## Main definitions

* `Submonoid.quotientCon`, `AddSubmonoid.quotientAddCon`: the congruence defined by a submonoid.
* `Submonoid.quotientCommGroup`, `AddSubmonoid.quotientAddCommGroup`: the quotient by a submonoid is
  a group if every element has an inverse up to the submonoid.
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

variable (S) in
/-- The quotient of a commutative monoid by a submonoid `S` is a group if every element has an
inverse up to `S`. The inverse is chosen; it is determined by `eq_inv_of_mul_eq_one_left`. -/
@[to_additive
  /-- The quotient of an additive commutative monoid by a submonoid `S` is a group if every
element has a negative up to `S`. The negative is chosen; it is determined by
`eq_neg_of_add_eq_zero_left`. -/]
noncomputable abbrev quotientCommGroup (h : ∀ x, ∃ y, x * y ∈ S) :
    CommGroup S.quotientCon.Quotient :=
  have hinv (x : S.quotientCon.Quotient) : ∃ y, y * x = 1 := by
    induction x using Con.induction_on with | H x =>
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, ?_⟩
    rw [← Con.coe_mul, mul_comm, ← Con.coe_one, Con.eq]
    exact quotientCon_one_of_mem hy
  { inv x := (hinv x).choose
    inv_mul_cancel x := (hinv x).choose_spec
    mul_comm := mul_comm }

end Submonoid
