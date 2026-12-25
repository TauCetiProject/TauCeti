/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Regular.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Regular
import TauCeti.Order.Interval.Finset.Basic

/-!
# Units of the incidence algebra

Let `α` be a locally finite partial order and `R` a ring. An incidence function `f` is invertible
exactly when its values `f(a, a)` on the one-element intervals are units of `R`. This generalizes
the invertibility of the zeta function, whose inverse is the Möbius function.

The equation `f * g = 1` says that `f(a, a) g(a, a) = 1` for every `a`, and that
`f(a, a) g(a, b) = -∑_{a < x ≤ b} f(a, x) g(x, b)` for all `a < b`. So a choice of right inverses of
the values `f(a, a)` yields a right inverse `g` of `f`, whose value at `(a, b)` is defined by
recursion on the number of elements of `[a, b]`. For the zeta function this is the recursion with
which Mathlib shows that `IncidenceAlgebra.mu` is a right inverse; Mathlib defines `mu` as a left
inverse, by the mirror recursion over `a ≤ x < b`. If every `f(a, a)` is a unit, then `f` can be
cancelled on the left, so `g` is a two-sided inverse.

## Main results

* `IncidenceAlgebra.mul_eq_one_iff`: the recursion equivalent to `f * g = 1`.
* `IncidenceAlgebra.exists_right_inv_iff_forall_exists_right_inv_apply_self`,
  `IncidenceAlgebra.exists_left_inv_iff_forall_exists_left_inv_apply_self`: `f` has a right (left)
  inverse exactly when every `f(a, a)` has one.
* `IncidenceAlgebra.isUnit_iff_forall_isUnit_apply_self`: `f` is a unit exactly when every
  `f(a, a)` is a unit.
* `IncidenceAlgebra.inverse_apply_self`, `IncidenceAlgebra.inverse_apply_of_ne`: the values of the
  inverse of a unit.
* `IncidenceAlgebra.instIsDedekindFiniteMonoid`: if one-sided inverses in `R` are two-sided, for
  instance if `R` is commutative or a division ring, then so are those in the incidence algebra. For
  this `R` may be a semiring, provided that its addition is cancellative.
* `IncidenceAlgebra.tfae_isUnit`: over a division ring, the existence of a left inverse, of a right
  inverse and of a two-sided inverse, and `f(a, a) ≠ 0` for all `a`, are equivalent.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 3.6.2 and
  (3.12)–(3.13).
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 2 (1964), 340–368, §3, Proposition 1 (the case of the
  zeta function).
-/

public section

open Finset
open scoped Ring

namespace IncidenceAlgebra

variable {R α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **The recursion for a right inverse**: `f * g = 1` exactly when `f(a, a) g(a, a) = 1` for every
`a` and `f(a, a) g(a, b) = -∑_{a < x ≤ b} f(a, x) g(x, b)` for all `a < b`. -/
theorem mul_eq_one_iff [NonAssocRing R] {f g : IncidenceAlgebra R α} :
    f * g = 1 ↔ (∀ a, f a a * g a a = 1) ∧
      ∀ a b, a < b → f a a * g a b = -∑ x ∈ Ioc a b, f a x * g x b := by
  have hlt {a b : α} (hab : a < b) :
      (f * g) a b = f a a * g a b + ∑ x ∈ Ioc a b, f a x * g x b := by
    rw [mul_apply, Icc_eq_cons_Ioc hab.le, sum_cons]
  refine ⟨fun h => ⟨fun a => ?_, fun a b hab => ?_⟩, fun ⟨hdiag, hrec⟩ => ?_⟩
  · simpa using congrFun (DFunLike.congr_fun h a) a
  · rw [← add_eq_zero_iff_eq_neg, ← hlt hab, h, one_apply, ite_eq_right hab.ne]
  · ext a b hab
    obtain rfl | hab := hab.eq_or_lt
    · simpa using hdiag a
    · rw [hlt hab, hrec a b hab, neg_add_cancel, one_apply, ite_eq_right hab.ne]

section Ring

variable [Ring R]

/-- The values `g(·, b)` of the right inverse `g` of `f` with diagonal `d`, by the recursion
`g(a, b) = -d(a) ∑_{a < x ≤ b} f(a, x) g(x, b)`. -/
private def rightInvFun (f : IncidenceAlgebra R α) (d : α → R) (b a : α) : R :=
  if a = b then d a
  else
    -(d a * ∑ x ∈ (Ioc a b).attach,
      have hx := mem_Ioc.1 x.property
      have : #(Icc x.val b) < #(Icc a b) :=
        card_Icc_lt_card_Icc_left (hx.1.le.trans hx.2) hx.1 le_rfl
      f a x * rightInvFun f d b x)
termination_by #(Icc a b)

private theorem rightInvFun_eq (f : IncidenceAlgebra R α) (d : α → R) (a b : α) :
    rightInvFun f d b a =
      if a = b then d a else -(d a * ∑ x ∈ Ioc a b, f a x * rightInvFun f d b x) := by
  rw [rightInvFun, ← sum_attach (Ioc a b)]

/-- Over a ring, an incidence function `f` has a right inverse exactly when every `f(a, a)` has a
right inverse. -/
theorem exists_right_inv_iff_forall_exists_right_inv_apply_self {f : IncidenceAlgebra R α} :
    (∃ g, f * g = 1) ↔ ∀ a, ∃ r, f a a * r = 1 := by
  refine ⟨fun ⟨g, hg⟩ a => ⟨g a a, (mul_eq_one_iff.1 hg).1 a⟩, fun h => ?_⟩
  choose d hd using h
  let g : IncidenceAlgebra R α := ⟨fun a b => rightInvFun f d b a, fun a b hab => by
    rw [rightInvFun_eq, ite_eq_right fun h => hab h.le, Ioc_eq_empty fun h => hab h.le, sum_empty,
      mul_zero, neg_zero]⟩
  have hg (a b : α) : g a b = if a = b then d a else -(d a * ∑ x ∈ Ioc a b, f a x * g x b) := by
    simpa only [g, coe_mk] using rightInvFun_eq f d a b
  refine ⟨g, mul_eq_one_iff.2 ⟨fun a => by rw [hg, ite_eq_left rfl, hd], fun a b hab => ?_⟩⟩
  rw [hg, ite_eq_right hab.ne, mul_neg, ← mul_assoc, hd, one_mul]

/-- **Units of the incidence algebra**: over a ring, an incidence function `f` is a unit exactly
when every `f(a, a)` is a unit. -/
theorem isUnit_iff_forall_isUnit_apply_self {f : IncidenceAlgebra R α} :
    IsUnit f ↔ ∀ a, IsUnit (f a a) := by
  refine ⟨fun ⟨u, hu⟩ a => ?_, fun h => ?_⟩
  · subst hu
    exact ⟨⟨u.val a a, u.inv a a, (mul_eq_one_iff.1 u.val_inv).1 a,
      (mul_eq_one_iff.1 u.inv_val).1 a⟩, rfl⟩
  · obtain ⟨g, hg⟩ :=
      exists_right_inv_iff_forall_exists_right_inv_apply_self.2 fun a => (h a).exists_right_inv
    have hf := f.isLeftRegular_of_forall_isLeftRegular fun a => (h a).isRegular.left
    exact ⟨⟨f, g, hg, hf.mul_eq_one_symm hg⟩, rfl⟩

/-- Over a ring, an incidence function `f` has a left inverse exactly when every `f(a, a)` has a
left inverse. -/
theorem exists_left_inv_iff_forall_exists_left_inv_apply_self {f : IncidenceAlgebra R α} :
    (∃ g, g * f = 1) ↔ ∀ a, ∃ r, r * f a a = 1 := by
  refine ⟨fun ⟨g, hg⟩ a => ⟨g a a, (mul_eq_one_iff.1 hg).1 a⟩, fun h => ?_⟩
  choose d hd using h
  -- the product of the diagonal function `d` with `f` has diagonal `1`, so it is a unit
  let D : IncidenceAlgebra R α :=
    ⟨fun a b => if a = b then d a else 0, fun a b hab => ite_eq_right fun h => hab h.le⟩
  obtain ⟨u, hu⟩ : IsUnit (D * f) :=
    isUnit_iff_forall_isUnit_apply_self.2 fun a => by simp [D, hd]
  exact ⟨↑u⁻¹ * D, by rw [mul_assoc, ← hu, u.inv_mul]⟩

/-- The value of the inverse of a unit `f` at `(a, a)` is the inverse of `f(a, a)`. -/
theorem inverse_apply_self {f : IncidenceAlgebra R α} (hf : IsUnit f) (a : α) :
    f⁻¹ʳ a a = (f a a)⁻¹ʳ := by
  have ha := isUnit_iff_forall_isUnit_apply_self.1 hf a
  have hmul := (mul_eq_one_iff.1 (Ring.mul_inverse_cancel f hf)).1 a
  exact ha.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ ha).symm)

/-- The values of the inverse of a unit `f` off the diagonal, by recursion on the interval:
`f⁻¹(a, b) = -f(a, a)⁻¹ ∑_{a < x ≤ b} f(a, x) f⁻¹(x, b)` for `a ≠ b`. If `f` is not a unit, both
sides are zero. -/
theorem inverse_apply_of_ne (f : IncidenceAlgebra R α) {a b : α} (hab : a ≠ b) :
    f⁻¹ʳ a b = -((f a a)⁻¹ʳ * ∑ x ∈ Ioc a b, f a x * f⁻¹ʳ x b) := by
  by_cases hf : IsUnit f
  · by_cases hle : a ≤ b
    · have ha := isUnit_iff_forall_isUnit_apply_self.1 hf a
      have hrec := (mul_eq_one_iff.1 (Ring.mul_inverse_cancel f hf)).2 a b (hle.lt_of_ne hab)
      rw [← mul_neg, ← hrec, Ring.inverse_mul_cancel_left _ _ ha]
    · rw [apply_eq_zero_of_not_le hle, Ioc_eq_empty fun h => hle h.le, sum_empty, mul_zero,
        neg_zero]
  · simp [Ring.inverse_non_unit f hf]

end Ring

/-- Let addition in the semiring `R` be cancellative, as it is in every ring. If one-sided inverses
in `R` are two-sided, for instance if `R` is commutative or a division ring, then one-sided inverses
in the incidence algebra are two-sided. -/
instance instIsDedekindFiniteMonoid [Semiring R] [IsCancelAdd R] [IsDedekindFiniteMonoid R] :
    IsDedekindFiniteMonoid (IncidenceAlgebra R α) where
  mul_eq_one_symm {f g} h := by
    have hdiag (a : α) : f a a * g a a = 1 := by simpa using congrFun (DFunLike.congr_fun h a) a
    have hf := f.isLeftRegular_of_forall_isLeftRegular fun a =>
      (IsUnit.of_mul_eq_one _ (hdiag a)).isRegular.left
    exact hf.mul_eq_one_symm h

/-- Over a division ring, the following are equivalent for an incidence function `f`: it has a left
inverse, it has a right inverse, it is a unit, and `f(a, a) ≠ 0` for every `a`. By
`IncidenceAlgebra.instIsDedekindFiniteMonoid`, every one-sided inverse of `f` is two-sided. -/
theorem tfae_isUnit [DivisionRing R] (f : IncidenceAlgebra R α) :
    [∃ g, g * f = 1, ∃ g, f * g = 1, IsUnit f, ∀ a, f a a ≠ 0].TFAE := by
  simp only [← isUnit_iff_exists_inv, ← isUnit_iff_exists_inv',
    isUnit_iff_forall_isUnit_apply_self, isUnit_iff_ne_zero]
  tfae_finish

end IncidenceAlgebra
