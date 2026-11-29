/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import TauCeti.GroupTheory.Coprod.Abelianization
public import TauCeti.GroupTheory.TriangleGroup.Basic
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.Coprod.NormalForm
import TauCeti.GroupTheory.Coprod.Torsion
import TauCeti.GroupTheory.Index.Torsion
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Free-product triangle groups `Δ(a, b, 0)`

When the third parameter of the oriented triangle group `Δ(a, b, c)` is `0`, the power relator
`z ^ 0 = 1` is trivial and the product relator `z * y * x = 1` eliminates `z = (y * x)⁻¹`, leaving
no relation between `x` and `y` beyond `x ^ a = 1` and `y ^ b = 1`. Thus `Δ(a, b, 0)` is
isomorphic to the free product `Multiplicative (ZMod a) ∗ Multiplicative (ZMod b)` for all natural
numbers `a` and `b` (including `a = 0` or `b = 0`, where `ZMod 0 = ℤ`).

From this decomposition we deduce for all `a b : ℕ`:

* the exact generator orders `orderOf (x a b 0) = a`, `orderOf (y a b 0) = b`, and
  `orderOf (z a b 0) = 0` whenever `a ≠ 1` and `b ≠ 1`;
* the abelianization `Additive (Group.Abelianization (TriangleGroup a b 0)) ≃+ ZMod a × ZMod b`;
* the classification of finite-order elements up to conjugacy as powers of `x a b 0` or `y a b 0`;
* for `a, b ≠ 0`, divisibility `Nat.lcm a b ∣ H.index` for every torsion-free subgroup `H`.

## Main definitions and results

* `TauCeti.TriangleGroup.equivCoprod`: the isomorphism
  `TriangleGroup a b 0 ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))`.
* `TauCeti.TriangleGroup.abelianizationAddEquivProd`: the abelianization of `TriangleGroup a b 0`
  as `ZMod a × ZMod b`.
* `TauCeti.TriangleGroup.orderOf_x_zero`, `TauCeti.TriangleGroup.orderOf_y_zero`,
  `TauCeti.TriangleGroup.not_isOfFinOrder_z_zero`,
  `TauCeti.TriangleGroup.orderOf_z_zero_of_ne_one`,
  `TauCeti.TriangleGroup.orderOf_z_zero_one_left`,
  `TauCeti.TriangleGroup.orderOf_z_zero_one_right`,
  `TauCeti.TriangleGroup.orderOf_z_zero`: exact orders of the three generators.
* `TauCeti.TriangleGroup.isOfFinOrder_iff`, `TauCeti.TriangleGroup.isOfFinOrder_iff_of_neZero`,
  `TauCeti.TriangleGroup.orderOf_eq_iff`: torsion and order classification in `Δ(a, b, 0)`.
* `TauCeti.TriangleGroup.lcm_dvd_index_of_isMulTorsionFree`: `Nat.lcm a b` divides the index of
  every torsion-free subgroup of `Δ(a, b, 0)` when `a, b ≠ 0`.
-/

public section

noncomputable section

namespace TauCeti.TriangleGroup

/-! ### Isomorphism with `Multiplicative (ZMod a) ∗ Multiplicative (ZMod b)` -/

/-- **Free-product decomposition of `Δ(a, b, 0)`.** For all `a b : ℕ`, the triangle group
`TriangleGroup a b 0` is isomorphic to `Multiplicative (ZMod a) ∗ Multiplicative (ZMod b)`,
sending `x` to `inl (ofAdd 1)` and `y` to `inr (ofAdd 1)`. -/
def equivCoprod (a b : ℕ) :
    TriangleGroup a b 0 ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) :=
  MonoidHom.toMulEquiv
    (lift (.inl (.ofAdd 1)) (.inr (.ofAdd 1)) (.inr (.ofAdd 1) * .inl (.ofAdd 1))⁻¹
      (by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one])
      (by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one])
      (pow_zero _)
      (by rw [mul_assoc, inv_mul_cancel]))
    (Monoid.Coprod.lift (zmodLift (x a b 0) (x_pow a b 0) (fun _ ↦ Group.isUnit _))
      (zmodLift (y a b 0) (y_pow a b 0) (fun _ ↦ Group.isUnit _)))
    (by ext <;> simp)
    (Monoid.Coprod.hom_ext (MonoidHom.ext_mzmod (by simp)) (MonoidHom.ext_mzmod (by simp)))

/-- `equivCoprod` maps the first generator `x a b 0` to `inl (ofAdd 1)`. -/
@[simp]
theorem equivCoprod_x (a b : ℕ) :
    equivCoprod a b (x a b 0) = .inl (.ofAdd 1) := by
  simp [equivCoprod]

/-- `equivCoprod` maps the second generator `y a b 0` to `inr (ofAdd 1)`. -/
@[simp]
theorem equivCoprod_y (a b : ℕ) :
    equivCoprod a b (y a b 0) = .inr (.ofAdd 1) := by
  simp [equivCoprod]

/-- `equivCoprod` maps the third generator `z a b 0` to `inl (ofAdd (-1)) * inr (ofAdd (-1))`. -/
@[simp]
theorem equivCoprod_z (a b : ℕ) :
    equivCoprod a b (z a b 0) = .inl (.ofAdd (-1)) * .inr (.ofAdd (-1)) := by
  simp [equivCoprod]

/-- The inverse of `equivCoprod` sends `inl (ofAdd 1)` to `x a b 0`. -/
@[simp]
theorem equivCoprod_symm_inl_ofAdd_one (a b : ℕ) :
    (equivCoprod a b).symm (.inl (.ofAdd 1)) = x a b 0 := by
  rw [← equivCoprod_x a b, MulEquiv.symm_apply_apply]

/-- The inverse of `equivCoprod` sends `inr (ofAdd 1)` to `y a b 0`. -/
@[simp]
theorem equivCoprod_symm_inr_ofAdd_one (a b : ℕ) :
    (equivCoprod a b).symm (.inr (.ofAdd 1)) = y a b 0 := by
  rw [← equivCoprod_y a b, MulEquiv.symm_apply_apply]

/-- The inverse of `equivCoprod` sends `inl (ofAdd k)` to `x a b 0 ^ k`. -/
@[simp]
theorem equivCoprod_symm_inl_ofAdd_intCast (a b : ℕ) (k : ℤ) :
    (equivCoprod a b).symm (.inl (.ofAdd (k : ZMod a))) = x a b 0 ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, equivCoprod_symm_inl_ofAdd_one]

/-- The inverse of `equivCoprod` sends `inr (ofAdd k)` to `y a b 0 ^ k`. -/
@[simp]
theorem equivCoprod_symm_inr_ofAdd_intCast (a b : ℕ) (k : ℤ) :
    (equivCoprod a b).symm (.inr (.ofAdd (k : ZMod b))) = y a b 0 ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, equivCoprod_symm_inr_ofAdd_one]

/-! ### Exact orders of the generators -/

/-- The first generator `x a b 0` of `Δ(a, b, 0)` has order `a` (for `a = 0`, infinite order). -/
@[simp]
theorem orderOf_x_zero (a b : ℕ) : orderOf (x a b 0) = a := by
  rw [← (equivCoprod a b).orderOf_eq, equivCoprod_x,
    orderOf_injective (Monoid.Coprod.inl :
      Multiplicative (ZMod a) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)))
      Monoid.Coprod.inl_injective (.ofAdd 1),
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- The second generator `y a b 0` of `Δ(a, b, 0)` has order `b` (for `b = 0`, infinite order). -/
@[simp]
theorem orderOf_y_zero (a b : ℕ) : orderOf (y a b 0) = b := by
  rw [← (equivCoprod a b).orderOf_eq, equivCoprod_y,
    orderOf_injective (Monoid.Coprod.inr :
      Multiplicative (ZMod b) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)))
      Monoid.Coprod.inr_injective (.ofAdd 1),
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- When `a ≠ 1` and `b ≠ 1`, the third generator `z a b 0 = (y a b 0 * x a b 0)⁻¹` of
`Δ(a, b, 0)` has infinite order. -/
theorem not_isOfFinOrder_z_zero {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬IsOfFinOrder (z a b 0) := by
  rw [← (equivCoprod a b).isOfFinOrder_iff, equivCoprod_z]
  exact Monoid.Coprod.not_isOfFinOrder_inl_mul_inr
    (by simp [ZMod.one_eq_zero_iff, ha]) (by simp [ZMod.one_eq_zero_iff, hb])

/-- When `a ≠ 1` and `b ≠ 1`, `orderOf (z a b 0) = 0`. -/
theorem orderOf_z_zero_of_ne_one {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    orderOf (z a b 0) = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_z_zero ha hb)

/-- When `a = 1`, `x 1 b 0 = 1`, so `z 1 b 0 = (y 1 b 0)⁻¹` has order `b`. -/
@[simp]
theorem orderOf_z_zero_one_left (b : ℕ) : orderOf (z 1 b 0) = b := by
  have hx : x 1 b 0 = 1 := by simpa using x_pow 1 b 0
  rw [z_eq, hx, mul_one, orderOf_inv, orderOf_y_zero]

/-- When `b = 1`, `y a 1 0 = 1`, so `z a 1 0 = (x a 1 0)⁻¹` has order `a`. -/
@[simp]
theorem orderOf_z_zero_one_right (a : ℕ) : orderOf (z a 1 0) = a := by
  have hy : y a 1 0 = 1 := by simpa using y_pow a 1 0
  rw [z_eq, hy, one_mul, orderOf_inv, orderOf_x_zero]

/-- Exact order of the third generator `z a b 0` in `Δ(a, b, 0)` for all `a, b : ℕ`. -/
theorem orderOf_z_zero (a b : ℕ) :
    orderOf (z a b 0) = if a = 1 then b else if b = 1 then a else 0 := by
  split_ifs with ha hb
  · subst ha; exact orderOf_z_zero_one_left b
  · subst hb; exact orderOf_z_zero_one_right a
  · exact orderOf_z_zero_of_ne_one ha hb

/-! ### Abelianization -/

private def abelianizationMulEquivProd (a b : ℕ) :
    Group.Abelianization (TriangleGroup a b 0) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) :=
  ((equivCoprod a b).abelianizationCongr.trans Group.Abelianization.coprodMulEquiv).trans
    (MulEquiv.prodCongr Group.Abelianization.equivOfComm.symm
      Group.Abelianization.equivOfComm.symm)

/-- **Additive abelianization of `Δ(a, b, 0)`.** Written additively, the abelianization of
`TriangleGroup a b 0` is isomorphic to `ZMod a × ZMod b`, sending `x` to `(1, 0)`, `y` to `(0, 1)`
and `z` to `(-1, -1)`. -/
def abelianizationAddEquivProd (a b : ℕ) :
    Additive (Group.Abelianization (TriangleGroup a b 0)) ≃+ ZMod a × ZMod b :=
  MulEquiv.toAdditiveLeft
    ((abelianizationMulEquivProd a b).trans
      (MulEquiv.prodMultiplicative (G := ZMod a) (H := ZMod b)).symm)

/-- `abelianizationAddEquivProd` maps the class of `x a b 0` to `(1, 0)`. -/
@[simp]
theorem abelianizationAddEquivProd_ofMul_of_x (a b : ℕ) :
    abelianizationAddEquivProd a b (.ofMul (Group.Abelianization.of (x a b 0))) = (1, 0) := by
  simp [abelianizationAddEquivProd, abelianizationMulEquivProd, MulEquiv.prodCongr]

/-- `abelianizationAddEquivProd` maps the class of `y a b 0` to `(0, 1)`. -/
@[simp]
theorem abelianizationAddEquivProd_ofMul_of_y (a b : ℕ) :
    abelianizationAddEquivProd a b (.ofMul (Group.Abelianization.of (y a b 0))) = (0, 1) := by
  simp [abelianizationAddEquivProd, abelianizationMulEquivProd, MulEquiv.prodCongr]

/-- `abelianizationAddEquivProd` maps the class of `z a b 0` to `(-1, -1)`. -/
@[simp]
theorem abelianizationAddEquivProd_ofMul_of_z (a b : ℕ) :
    abelianizationAddEquivProd a b (.ofMul (Group.Abelianization.of (z a b 0))) = (-1, -1) := by
  simp [abelianizationAddEquivProd, abelianizationMulEquivProd, MulEquiv.prodCongr]

/-- The inverse of `abelianizationAddEquivProd` maps `((m : ZMod a), (n : ZMod b))` to the
abelianization class of `x a b 0 ^ m * y a b 0 ^ n`. -/
@[simp]
theorem abelianizationAddEquivProd_symm_intCast (a b : ℕ) (m n : ℤ) :
    (abelianizationAddEquivProd a b).symm ((m : ZMod a), (n : ZMod b)) =
      .ofMul (Group.Abelianization.of (x a b 0 ^ m * y a b 0 ^ n)) := by
  apply (abelianizationAddEquivProd a b).injective
  simp [map_zpow, ofMul_zpow]

/-- `Nat.card (Group.Abelianization (TriangleGroup a b 0))` equals `a * b`. Since `Nat.card` of an
infinite type is `0`, when `a = 0` or `b = 0` the abelianization is infinite and `Nat.card` gives
`0`. -/
@[simp]
theorem natCard_abelianization (a b : ℕ) :
    Nat.card (Group.Abelianization (TriangleGroup a b 0)) = a * b := by
  rw [Nat.card_congr (abelianizationMulEquivProd a b).toEquiv, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]

/-! ### Torsion classification and index divisibility -/

/-- An element of `Δ(a, b, 0)` has finite order if and only if it is conjugate to a finite-order
integer power of `x a b 0` or `y a b 0`. -/
theorem isOfFinOrder_iff {a b : ℕ} {g : TriangleGroup a b 0} :
    IsOfFinOrder g ↔
      (∃ k : ℤ, IsOfFinOrder (x a b 0 ^ k) ∧ IsConj g (x a b 0 ^ k)) ∨
        (∃ k : ℤ, IsOfFinOrder (y a b 0 ^ k) ∧ IsConj g (y a b 0 ^ k)) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hg' : IsOfFinOrder (equivCoprod a b g) :=
      (equivCoprod a b).toMonoidHom.isOfFinOrder hg
    rw [Monoid.Coprod.isOfFinOrder_iff] at hg'
    rcases hg' with ⟨u, hu, hconj⟩ | ⟨v, hv, hconj⟩
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective u.toAdd
      have hu' : u = .ofAdd (k : ZMod a) := by rw [hk, ofAdd_toAdd]
      subst hu'
      have hc := (equivCoprod a b).symm.toMonoidHom.map_isConj hconj
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        equivCoprod_symm_inl_ofAdd_intCast] at hc
      have hfin : IsOfFinOrder (x a b 0 ^ k) := by
        rw [← equivCoprod_symm_inl_ofAdd_intCast]
        exact (equivCoprod a b).symm.toMonoidHom.isOfFinOrder
          ((Monoid.Coprod.inl :
            Multiplicative (ZMod a) →*
              Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))).isOfFinOrder hu)
      exact Or.inl ⟨k, hfin, hc⟩
    · obtain ⟨k, hk⟩ := ZMod.intCast_surjective v.toAdd
      have hv' : v = .ofAdd (k : ZMod b) := by rw [hk, ofAdd_toAdd]
      subst hv'
      have hc := (equivCoprod a b).symm.toMonoidHom.map_isConj hconj
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        equivCoprod_symm_inr_ofAdd_intCast] at hc
      have hfin : IsOfFinOrder (y a b 0 ^ k) := by
        rw [← equivCoprod_symm_inr_ofAdd_intCast]
        exact (equivCoprod a b).symm.toMonoidHom.isOfFinOrder
          ((Monoid.Coprod.inr :
            Multiplicative (ZMod b) →*
              Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))).isOfFinOrder hv)
      exact Or.inr ⟨k, hfin, hc⟩
  · rintro (⟨k, hfin, hconj⟩ | ⟨k, hfin, hconj⟩)
    · exact hconj.symm.isOfFinOrder hfin
    · exact hconj.symm.isOfFinOrder hfin

/-- When `a` and `b` are nonzero, an element of `Δ(a, b, 0)` has finite order if and only if it is
conjugate to `x a b 0 ^ k` for some `k < a` or to `y a b 0 ^ k` for some `k < b`. -/
theorem isOfFinOrder_iff_of_neZero {a b : ℕ} [NeZero a] [NeZero b] {g : TriangleGroup a b 0} :
    IsOfFinOrder g ↔
      (∃ k < a, IsConj g (x a b 0 ^ k)) ∨ (∃ k < b, IsConj g (y a b 0 ^ k)) := by
  classical
  have hx : IsOfFinOrder (x a b 0) :=
    orderOf_pos_iff.mp (by rw [orderOf_x_zero]; exact Nat.pos_of_ne_zero (NeZero.ne a))
  have hy : IsOfFinOrder (y a b 0) :=
    orderOf_pos_iff.mp (by rw [orderOf_y_zero]; exact Nat.pos_of_ne_zero (NeZero.ne b))
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases isOfFinOrder_iff.mp hg with ⟨k, -, hconj⟩ | ⟨k, -, hconj⟩
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp
        (hx.mem_zpowers_iff_mem_range_orderOf.mp ⟨k, rfl⟩)
      rw [Finset.mem_range, orderOf_x_zero] at hm
      exact Or.inl ⟨m, hm, hm_eq ▸ hconj⟩
    · obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp
        (hy.mem_zpowers_iff_mem_range_orderOf.mp ⟨k, rfl⟩)
      rw [Finset.mem_range, orderOf_y_zero] at hm
      exact Or.inr ⟨m, hm, hm_eq ▸ hconj⟩
  · rintro (⟨k, -, hconj⟩ | ⟨k, -, hconj⟩)
    · exact hconj.symm.isOfFinOrder (hx.pow (n := k))
    · exact hconj.symm.isOfFinOrder (hy.pow (n := k))

/-- For `1 < n`, an element of `Δ(a, b, 0)` has order `n` if and only if it is conjugate to an
integer power of `x a b 0` or `y a b 0` of order `n`. -/
theorem orderOf_eq_iff {a b n : ℕ} (hn : 1 < n) {g : TriangleGroup a b 0} :
    orderOf g = n ↔
      (∃ k : ℤ, orderOf (x a b 0 ^ k) = n ∧ IsConj g (x a b 0 ^ k)) ∨
        (∃ k : ℤ, orderOf (y a b 0 ^ k) = n ∧ IsConj g (y a b 0 ^ k)) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
    rcases isOfFinOrder_iff.mp hfin with ⟨k, -, hconj⟩ | ⟨k, -, hconj⟩
    · exact Or.inl ⟨k, by rw [← hconj.orderOf_eq, hg], hconj⟩
    · exact Or.inr ⟨k, by rw [← hconj.orderOf_eq, hg], hconj⟩
  · rintro (⟨k, hk, hconj⟩ | ⟨k, hk, hconj⟩) <;> rw [hconj.orderOf_eq, hk]

/-- When `a` and `b` are nonzero, `Nat.lcm a b` divides the index of every torsion-free subgroup
`H ≤ TriangleGroup a b 0`. -/
theorem lcm_dvd_index_of_isMulTorsionFree {a b : ℕ} [NeZero a] [NeZero b]
    (H : Subgroup (TriangleGroup a b 0)) [IsMulTorsionFree H] :
    Nat.lcm a b ∣ H.index := by
  have hx : IsOfFinOrder (x a b 0) :=
    orderOf_pos_iff.mp (by rw [orderOf_x_zero]; exact Nat.pos_of_ne_zero (NeZero.ne a))
  have hy : IsOfFinOrder (y a b 0) :=
    orderOf_pos_iff.mp (by rw [orderOf_y_zero]; exact Nat.pos_of_ne_zero (NeZero.ne b))
  refine Nat.lcm_dvd ?_ ?_
  · simpa [orderOf_x_zero] using H.orderOf_dvd_index_of_isMulTorsionFree hx
  · simpa [orderOf_y_zero] using H.orderOf_dvd_index_of_isMulTorsionFree hy

end TauCeti.TriangleGroup
