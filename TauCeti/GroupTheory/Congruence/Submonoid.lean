/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Algebra.Group.Ext

/-!
# The quotient of a commutative semigroup by a subsemigroup

For a nonempty subsemigroup `S` of a commutative semigroup `M`, the congruence `S.quotientCon`
relates `x` and `y` if `x * a = y * b` for some `a` and `b` in `S`. All elements of `S` have the
same class, which is a unit for the multiplication of the quotient, so that the quotient is a
commutative monoid even if `M` has no unit. It is the smallest congruence for which multiplication
by elements of `S` does not change the class (`Subsemigroup.quotientCon_le_iff`). A multiplicative
map to a monoid that is trivial on `S` factors uniquely through the quotient
(`Subsemigroup.quotientConLift`, `Subsemigroup.quotientCon_hom_ext`).

For a submonoid `S` of a commutative monoid `M`, the congruence `S.quotientCon` relates `x` and `y`
if `x * a = y * b` for some `a` and `b` in `S`. It is the smallest congruence relating every element
of `S` to `1` (`Submonoid.quotientCon_le_iff`), so its quotient is the cokernel of the inclusion of
`S` in the category of commutative monoids: a homomorphism that is trivial on `S` factors through it
by `Con.lift` and `Submonoid.quotientCon_le_ker_iff`.

## Main definitions

* `Subsemigroup.quotientCon`, `AddSubsemigroup.quotientAddCon`: the congruence defined by a nonempty
  subsemigroup of a commutative semigroup.
* `Subsemigroup.quotientConCommMonoid`, `AddSubsemigroup.quotientAddConAddCommMonoid`: the monoid
  structure on its quotient.
* `Subsemigroup.quotientConLift`, `AddSubsemigroup.quotientAddConLift`: the homomorphism on the
  quotient induced by a multiplicative map that is trivial on the subsemigroup.
* `Submonoid.quotientCon`, `AddSubmonoid.quotientAddCon`: the congruence defined by a submonoid.
* `Submonoid.quotientConCommGroup`, `AddSubmonoid.quotientAddConAddCommGroup`: the group structure
  on its quotient when every element of `M` has a multiple in `S`.

## Main results

* `Subsemigroup.coe_quotientCon_eq_one_iff`, `Subsemigroup.isUnit_coe_quotientCon_iff`: the elements
  whose class is trivial, and those whose class is invertible.
* `Submonoid.isUnit_coe_quotientCon_iff`: the class of `x` is invertible if and only if `x` has a
  multiple in `S`.
-/

public section

namespace Subsemigroup

variable {M : Type*} [CommSemigroup M] (S : Subsemigroup M) [Nonempty S]

/-- The congruence defined by a nonempty subsemigroup `S` of a commutative semigroup: `x` and `y`
are related if they become equal after multiplying each by an element of `S`. -/
@[to_additive quotientAddCon
  /-- The congruence defined by a nonempty subsemigroup `S` of an additive commutative semigroup:
`x` and `y` are related if they become equal after adding an element of `S` to each. -/]
def quotientCon : Con M where
  r x y := ∃ a ∈ S, ∃ b ∈ S, x * a = y * b
  iseqv :=
    { refl x := let ⟨a, ha⟩ := ‹Nonempty S›; ⟨a, ha, a, ha, rfl⟩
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

/-- All elements of `S` are related to each other. -/
@[to_additive quotientAddCon_of_mem /-- All elements of `S` are related to each other. -/]
theorem quotientCon_of_mem {x y : M} (hx : x ∈ S) (hy : y ∈ S) : S.quotientCon x y :=
  quotientCon_rel_iff.2 ⟨y, hy, x, hx, mul_comm x y⟩

/-- `S.quotientCon` is the smallest congruence relating `x * a` to `x` for all `x` and all `a` in
`S`. -/
@[to_additive quotientAddCon_le_iff
  /-- `S.quotientAddCon` is the smallest congruence relating `x + a` to `x` for all `x` and all `a`
in `S`. -/]
theorem quotientCon_le_iff {c : Con M} : S.quotientCon ≤ c ↔ ∀ a ∈ S, ∀ x, c (x * a) x := by
  refine ⟨fun h a ha x ↦ h (quotientCon_rel_iff.2 ⟨a, ha, a * a, mul_mem ha ha, mul_assoc x a a⟩),
    fun h x y hxy ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := quotientCon_rel_iff.1 hxy
  exact c.trans (c.symm (h a ha x)) (hab ▸ h b hb y)

/-- A multiplicative map is compatible with `S.quotientCon`, and so factors through its quotient, if
and only if multiplication by elements of `S` does not change its values. -/
@[to_additive quotientAddCon_le_ker_iff
  /-- An additive map is compatible with `S.quotientAddCon`, and so factors through its quotient, if
and only if adding elements of `S` does not change its values. -/]
theorem quotientCon_le_ker_iff {N : Type*} [Mul N] {f : M →ₙ* N} :
    S.quotientCon ≤ Con.ker f ↔ ∀ a ∈ S, ∀ x, f (x * a) = f x := by
  simp only [quotientCon_le_iff, Con.ker_rel]

variable (S)

/-- The quotient of a commutative semigroup by a nonempty subsemigroup `S` is a commutative monoid,
whose unit is the class of any element of `S`. -/
@[to_additive quotientAddConAddCommMonoid
  /-- The quotient of an additive commutative semigroup by a nonempty subsemigroup `S` is an
additive commutative monoid, whose zero is the class of any element of `S`. -/]
noncomputable abbrev quotientConCommMonoid : CommMonoid S.quotientCon.Quotient :=
  have one_mul (x : S.quotientCon.Quotient) :
      (↑(Classical.arbitrary S : M) : S.quotientCon.Quotient) * x = x := by
    induction x using Con.induction_on with | H x =>
    have ha := (Classical.arbitrary S).property
    exact S.quotientCon.eq.2 <| quotientCon_rel_iff.2
      ⟨_, ha, _, mul_mem ha ha, by dsimp only; rw [mul_comm _ x, mul_assoc]⟩
  { (inferInstance : CommSemigroup S.quotientCon.Quotient) with
    one := ↑(Classical.arbitrary S : M)
    one_mul := one_mul
    mul_one x := (mul_comm x _).trans (one_mul x) }

attribute [local instance] quotientConCommMonoid AddSubsemigroup.quotientAddConAddCommMonoid

variable {S}

/-- The class of `x` in the quotient by `S` is trivial if and only if `x * a` lies in `S` for some
`a` in `S`. -/
@[to_additive coe_quotientAddCon_eq_zero_iff
  /-- The class of `x` in the quotient by `S` is zero if and only if `x + a` lies in `S` for some
`a` in `S`. -/]
theorem coe_quotientCon_eq_one_iff {x : M} :
    (x : S.quotientCon.Quotient) = 1 ↔ ∃ a ∈ S, x * a ∈ S := by
  refine (S.quotientCon.eq (b := (Classical.arbitrary S : M))).trans
    (quotientCon_rel_iff.trans ⟨?_, ?_⟩)
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, h ▸ mul_mem (Classical.arbitrary S).property hb⟩
  · rintro ⟨a, ha, h⟩
    have hs := (Classical.arbitrary S).property
    exact ⟨a * _, mul_mem ha hs, x * a, h, by rw [← mul_assoc, mul_comm]⟩

/-- The elements of `S` have trivial class in the quotient by `S`. -/
@[to_additive (attr := simp) coe_quotientAddCon_eq_zero_of_mem
  /-- The elements of `S` have class zero in the quotient by `S`. -/]
theorem coe_quotientCon_eq_one_of_mem {x : M} (hx : x ∈ S) : (x : S.quotientCon.Quotient) = 1 :=
  coe_quotientCon_eq_one_iff.2 ⟨x, hx, mul_mem hx hx⟩

/-- The class of `x` in the quotient by `S` is invertible if and only if `x` has a multiple in
`S`. -/
@[to_additive isAddUnit_coe_quotientAddCon_iff
  /-- The class of `x` in the quotient by `S` has a negative if and only if `x + y` lies in `S` for
some `y`. -/]
theorem isUnit_coe_quotientCon_iff {x : M} :
    IsUnit (x : S.quotientCon.Quotient) ↔ ∃ y, x * y ∈ S := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, hy⟩
    induction y using Con.induction_on with | H y =>
    obtain ⟨a, -, h⟩ := coe_quotientCon_eq_one_iff.1 ((Con.coe_mul x y).trans hy)
    exact ⟨y * a, by rwa [← mul_assoc]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (Con.coe_mul x y).symm.trans
      (coe_quotientCon_eq_one_of_mem hy)⟩

variable {N : Type*} [MulOneClass N]

variable (S) in
/-- The homomorphism on the quotient by `S` induced by a multiplicative map that is trivial on
`S`. -/
@[to_additive quotientAddConLift
  /-- The homomorphism on the quotient by `S` induced by an additive map that vanishes on `S`. -/]
noncomputable def quotientConLift (f : M →ₙ* N) (hf : ∀ a ∈ S, f a = 1) :
    S.quotientCon.Quotient →* N where
  toFun x := Con.liftOn x f fun _ _ h ↦ (Con.ker_rel f).1 <|
    quotientCon_le_ker_iff.2 (fun a ha x ↦ by rw [map_mul, hf a ha, mul_one]) h
  map_one' := hf _ (Classical.arbitrary S).property
  map_mul' x y := Con.induction_on₂ x y fun x y ↦ map_mul f x y

@[to_additive (attr := simp) quotientAddConLift_coe]
theorem quotientConLift_coe (f : M →ₙ* N) (hf : ∀ a ∈ S, f a = 1) (x : M) :
    S.quotientConLift f hf (x : S.quotientCon.Quotient) = f x :=
  (rfl)

/-- Homomorphisms on the quotient by `S` that agree on the classes of elements of `M` are equal. -/
@[to_additive quotientAddCon_hom_ext
  /-- Homomorphisms on the quotient by `S` that agree on the classes of elements of `M` are
equal. -/]
theorem quotientCon_hom_ext {f g : S.quotientCon.Quotient →* N} (h : ∀ x : M, f x = g x) : f = g :=
  MonoidHom.ext fun x ↦ Con.induction_on x h

end Subsemigroup

namespace Submonoid

variable {M : Type*} [CommMonoid M] (S : Submonoid M)

/-- The congruence defined by a submonoid `S` of a commutative monoid: `x` and `y` are related if
they become equal after multiplying each by an element of `S`. -/
@[to_additive quotientAddCon
  /-- The congruence defined by a submonoid `S` of an additive commutative monoid: `x`
and `y` are related if they become equal after adding an element of `S` to each. -/]
def quotientCon : Con M :=
  have : Nonempty S.toSubsemigroup := ⟨1, one_mem S⟩
  S.toSubsemigroup.quotientCon

variable {S}

/-- Two elements are related if and only if they become equal after multiplying each by an element
of `S`. -/
@[to_additive quotientAddCon_rel_iff
  /-- Two elements are related if and only if they become equal after adding an element
of `S` to each. -/]
theorem quotientCon_rel_iff {x y : M} : S.quotientCon x y ↔ ∃ a ∈ S, ∃ b ∈ S, x * a = y * b :=
  have : Nonempty S.toSubsemigroup := ⟨1, one_mem S⟩
  Subsemigroup.quotientCon_rel_iff (S := S.toSubsemigroup)

/-- The elements of `S` are related to `1`. -/
@[to_additive quotientAddCon_zero_of_mem
  /-- The elements of `S` are related to `0`. -/]
theorem quotientCon_one_of_mem {x : M} (hx : x ∈ S) : S.quotientCon x 1 :=
  have : Nonempty S.toSubsemigroup := ⟨1, one_mem S⟩
  Subsemigroup.quotientCon_of_mem (S := S.toSubsemigroup) hx (one_mem S)

/-- `S.quotientCon` is the smallest congruence relating every element of `S` to `1`. -/
@[to_additive quotientAddCon_le_iff
  /-- `S.quotientAddCon` is the smallest congruence relating every element of `S` to
`0`. -/]
theorem quotientCon_le_iff {c : Con M} : S.quotientCon ≤ c ↔ ∀ x ∈ S, c x 1 := by
  have : Nonempty S.toSubsemigroup := ⟨1, one_mem S⟩
  refine (Subsemigroup.quotientCon_le_iff (S := S.toSubsemigroup)).trans
    ⟨fun h a ha ↦ ?_, fun h a ha x ↦ ?_⟩
  · simpa using h a ha 1
  · simpa using c.mul (c.refl x) (h a ha)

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
  have : Nonempty S.toSubsemigroup := ⟨1, one_mem S⟩
  -- By definition `S.quotientCon` is the congruence of `S.toSubsemigroup`, and both monoid
  -- structures on its quotient have the multiplication of `Con.hasMul`; so they are equal.
  have h : S.quotientCon.monoid = S.toSubsemigroup.quotientConCommMonoid.toMonoid := Monoid.ext rfl
  rw [h]
  exact Subsemigroup.isUnit_coe_quotientCon_iff (S := S.toSubsemigroup)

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
