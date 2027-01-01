/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Automorphisms trivial on a quotient by a cyclic subgroup

A finite subgroup of automorphisms of a torsion-free abelian group acting trivially on the
quotient by a cyclic subgroup embeds into the two possible images of its generator.

An endomorphism of an abelian group that is trivial on the quotient by an infinite cyclic subgroup
`ℤa` has the form `x ↦ x - c(x) • a` for a unique homomorphism `c` to the integers. If it
negates `a`, then `c(a) = 2` and it is a reflection.

The cyclic subgroup need not be a direct summand.

## Main results

* `MulAut.apply_eq_self_or_inv_of_quotient_zpowers_of_not_isOfFinOrder`: in any group, an
  automorphism that preserves the left cosets of the powers of `a`, for `a` of infinite order, fixes
  or inverts `a`.
* `Subgroup.enatCard_le_two_of_quotient_zpowers`: a finite group of automorphisms of a torsion-free
  abelian group that act trivially modulo the powers of `a` has at most two elements.
* `AddMonoidHom.existsUnique_apply_eq_sub_zsmul` and
  `MonoidHom.existsUnique_apply_eq_mul_zpow_of_quotient_zpowers`: for `a` of infinite order in an
  abelian group, the unique coefficient homomorphism of an endomorphism trivial modulo `a`, in
  additive and multiplicative notation.
* `AddMonoidHom.existsUnique_reflection_of_sub_mem_zmultiples`: for `a` of infinite order in an
  abelian group, if an endomorphism trivial modulo `a` also negates `a`, then its coefficient
  homomorphism takes the value two at `a`.
-/

public section

namespace MulAut

/-- An automorphism preserving each left coset of an infinite cyclic subgroup sends its
generator to itself or its inverse. -/
theorem apply_eq_self_or_inv_of_quotient_zpowers_of_not_isOfFinOrder
    {G : Type*} [Group G] {a : G} {w : MulAut G}
    (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) (ha : ¬ IsOfFinOrder a) :
    w a = a ∨ w a = a⁻¹ := by
  have hmem (x : G) : w x ∈ Subgroup.zpowers a ↔ x ∈ Subgroup.zpowers a := by
    rw [← QuotientGroup.mk_eq_one_iff, hw, QuotientGroup.mk_eq_one_iff]
  have he : (Subgroup.zpowers a).map w.toMonoidHom = Subgroup.zpowers a := by
    ext x
    rw [Subgroup.mem_map_equiv]
    simpa only [MulEquiv.apply_symm_apply] using (hmem (w.symm x)).symm
  rw [MonoidHom.map_zpowers] at he
  exact ((Subgroup.zpowers_eq_zpowers_iff ha).1 he.symm).imp Eq.symm Eq.symm

/-- In a torsion-free group, an automorphism preserving each left coset of a cyclic subgroup
sends its generator to itself or its inverse. -/
theorem apply_eq_self_or_inv_of_quotient_zpowers
    {G : Type*} [Group G] [IsMulTorsionFree G] {a : G} {w : MulAut G}
    (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) :
    w a = a ∨ w a = a⁻¹ := by
  by_cases ha : a = 1
  · simp [ha]
  exact apply_eq_self_or_inv_of_quotient_zpowers_of_not_isOfFinOrder
    hw (not_isOfFinOrder_of_isMulTorsionFree ha)

variable {G : Type*} [CommGroup G] [IsMulTorsionFree G] {a : G} {w : MulAut G}

/-- A finite-order automorphism that fixes a cyclic subgroup pointwise and induces the
identity on the quotient is the identity. -/
theorem eq_one_of_isOfFinOrder_of_quotient_zpowers (hfin : IsOfFinOrder w)
    (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) (ha : w a = a) :
    w = 1 := by
  obtain ⟨n, hn, hp⟩ := hfin.exists_pow_eq_one
  ext x
  have hmem := QuotientGroup.eq_iff_div_mem.mp (hw x)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hfix : w (w x / x) = w x / x := by rw [← hm, map_zpow, ha]
  have hpow (j : ℕ) : (w ^ j) x = x * (w x / x) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply, ih, map_mul, map_pow, hfix, pow_succ']
      rw [← mul_assoc, mul_comm x, div_mul_cancel]
  have h := hpow n
  rw [hp, one_apply, eq_comm, mul_eq_left] at h
  have hdiv : w x / x = 1 := (pow_eq_one_iff_left hn.ne').1 h
  simpa only [one_apply, div_eq_one] using hdiv

end MulAut

namespace Subgroup

variable {G : Type*} [CommGroup G] [IsMulTorsionFree G]

/-- Evaluation at the cyclic generator is injective on a finite group of automorphisms
acting trivially modulo that generator. -/
theorem injective_eval_of_quotient_zpowers (W : Subgroup (MulAut G)) [Finite W] (a : G)
    (hW : ∀ w : W, ∀ x : G, ((w : MulAut G) x : G ⧸ Subgroup.zpowers a) = x) :
    Function.Injective (fun w : W ↦ (w : MulAut G) a) := by
  intro u v huv
  dsimp only at huv
  have hw : (u⁻¹ * v : W) = 1 := by
    apply Subtype.ext
    apply MulAut.eq_one_of_isOfFinOrder_of_quotient_zpowers
      (a := a) (W.subtype.isOfFinOrder (isOfFinOrder_of_finite (u⁻¹ * v)))
      (hW (u⁻¹ * v))
    rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply,
      ← huv, MulAut.inv_apply_self]
  exact inv_mul_eq_one.mp hw

/-- A finite group of automorphisms of a torsion-free abelian group acting trivially on the
quotient by a cyclic subgroup has at most two elements. -/
theorem enatCard_le_two_of_quotient_zpowers (W : Subgroup (MulAut G)) [Finite W] {a : G}
    (hW : ∀ w : W, ∀ x : G, ((w : MulAut G) x : G ⧸ Subgroup.zpowers a) = x) :
    ENat.card W ≤ 2 := by
  classical
  let f (w : W) : Bool := decide ((w : MulAut G) a = a)
  have hf : Function.Injective f := by
    intro u v huv
    apply W.injective_eval_of_quotient_zpowers a hW
    have hu := MulAut.apply_eq_self_or_inv_of_quotient_zpowers (hW u)
    have hv := MulAut.apply_eq_self_or_inv_of_quotient_zpowers (hW v)
    by_cases h : a⁻¹ = a <;>
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [f]
  simpa [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using
    ENat.card_le_card_of_injective hf

end Subgroup

namespace AddMonoidHom

/-- An endomorphism of an abelian group that induces the identity modulo `ℤa`, for `a` of infinite
order, has the form `x ↦ x - c(x) • a` for a unique homomorphism `c` to the integers. -/
theorem existsUnique_apply_eq_sub_zsmul {A : Type*} [AddCommGroup A] (w : A →+ A) {a : A}
    (ha : ¬ IsOfFinAddOrder a) (hw : ∀ x : A, x - w x ∈ AddSubgroup.zmultiples a) :
    ∃! c : A →+ ℤ, ∀ x : A, w x = x - c x • a := by
  have he (c : A →+ ℤ) :
      (∀ x, w x = x - c x • a) ↔ (zmultiplesHom A a).comp c = AddMonoidHom.id A - w := by
    rw [DFunLike.ext_iff]
    refine forall_congr' fun x ↦ ?_
    rw [comp_apply, zmultiplesHom_apply, _root_.sub_apply, id_apply, eq_sub_iff_add_eq,
      eq_sub_iff_add_eq, add_comm]
  simp_rw [he]
  have hi : Function.Injective (zmultiplesHom A a) := by
    simpa only [Function.Injective, zmultiplesHom_apply] using
      injective_zsmul_iff_not_isOfFinAddOrder.mpr ha
  refine ((AddMonoidHom.id A - w).existsUnique_comp_eq_iff_of_injective (zmultiplesHom A a)
    hi).mpr fun x ↦ ?_
  simpa only [_root_.sub_apply, id_apply, Set.mem_range, zmultiplesHom_apply,
    AddSubgroup.mem_zmultiples_iff] using hw x

/-- An endomorphism of an abelian group that induces the identity modulo `ℤa` and negates `a`, for
`a` of infinite order, is a reflection with a unique integral coefficient homomorphism. -/
theorem existsUnique_reflection_of_sub_mem_zmultiples {A : Type*} [AddCommGroup A]
    (w : A →+ A) {a : A} (ha : ¬ IsOfFinAddOrder a)
    (hw : ∀ x : A, x - w x ∈ AddSubgroup.zmultiples a) (hneg : w a = -a) :
    ∃! c : A →+ ℤ, c a = 2 ∧ ∀ x : A, w x = x - c x • a := by
  obtain ⟨c, hc, hu⟩ := w.existsUnique_apply_eq_sub_zsmul ha hw
  refine ⟨c, ⟨injective_zsmul_iff_not_isOfFinAddOrder.mpr ha ?_, hc⟩, fun d hd ↦ hu d hd.2⟩
  have h := hc a
  rw [hneg, eq_sub_iff_add_eq] at h
  dsimp only
  rw [two_zsmul, ← neg_add_eq_iff_eq_add, h]

end AddMonoidHom

namespace MonoidHom

/-- An endomorphism of a commutative group that induces the identity modulo the powers of an element
`a` of infinite order has the form `x ↦ x * a ^ (-c(x))` for a unique homomorphism `c` to the
integers. -/
theorem existsUnique_apply_eq_mul_zpow_of_quotient_zpowers {G : Type*} [CommGroup G] (w : G →* G)
    {a : G} (ha : ¬ IsOfFinOrder a) (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) :
    ∃! c : G →* Multiplicative ℤ, ∀ x, w x = x * a ^ (-(c x).toAdd) := by
  have h := w.toAdditive.existsUnique_apply_eq_sub_zsmul (a := .ofMul a)
    (by rwa [isOfFinAddOrder_ofMul_iff]) fun x ↦ by
      rw [toAdditive_apply_apply, ← SetLike.mem_coe, ← ofMul_image_zpowers_eq_zmultiples_ofMul]
      exact ⟨_, QuotientGroup.eq_iff_div_mem.mp (hw x.toMul).symm, by rw [ofMul_div, ofMul_toMul]⟩
  refine (toAdditiveLeft.existsUnique_congr fun {c} ↦
    Additive.ofMul.forall_congr fun {x} ↦ ?_).mpr h
  rw [toAdditive_apply_apply, toMul_ofMul, toAdditiveLeft_apply_apply, toMul_ofMul, ← ofMul_zpow,
    ← ofMul_div, Additive.ofMul.injective.eq_iff, zpow_neg, div_eq_mul_inv]

end MonoidHom
