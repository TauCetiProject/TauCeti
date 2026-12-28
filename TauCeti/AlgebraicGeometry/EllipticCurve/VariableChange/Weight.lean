/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Weight under Weierstrass changes of variables

For a commutative ring `R` and any type with scalar multiplication by `VariableChange R`,
a rule of weight `k` transforms by the factor `C.u ^ (-k)` under a change of variables `C`.
The integer power is taken in the group of units of `R`. Rules of a fixed weight are closed
under addition and scalar multiplication. Weights add under multiplication, so the `n`-th
power of a rule of weight `k` has weight `k * n`, also for negative `n` over a field.

Precomposition with an equivariant map preserves weight. With
`TauCeti.PointedWeierstrassCurve` open, a weight law `h` on Weierstrass curves gives
`h.comp curveMulActionHom` on pointed curves and, over a field `F`,
`h.comp (curveMulActionHom.comp (exactOrder F N).subtype)` at level `N`.
-/

public section

namespace TauCeti.WeierstrassCurve

open _root_.WeierstrassCurve

variable {R α : Type*} [CommRing R] [SMul (VariableChange R) α]

/-- The transformation law of a weight-`k` rule under Weierstrass changes of variables. -/
def HasWeight (k : ℤ) (s : α → R) : Prop :=
  ∀ (C : VariableChange R) (X : α), s (C • X) = ↑(C.u ^ (-k)) * s X

variable {k l : ℤ} {s t : α → R}

/-- A rule has weight `k` precisely when it scales by `u^(-k)` under every change of variables. -/
theorem hasWeight_iff :
    HasWeight k s ↔ ∀ (C : VariableChange R) (X : α), s (C • X) = ↑(C.u ^ (-k)) * s X :=
  Iff.rfl

/-- Evaluate a rule of weight `k` after a change of variables. -/
theorem HasWeight.apply_smul (hs : HasWeight k s) (C : VariableChange R) (X : α) :
    s (C • X) = ↑(C.u ^ (-k)) * s X :=
  hasWeight_iff.mp hs C X

/-- Recover the value before a change of variables from the value on the resulting model. -/
theorem HasWeight.apply_of_smul_eq (hs : HasWeight k s) {C : VariableChange R} {X Y : α}
    (h : C • X = Y) : s X = ↑(C.u ^ k) * s Y := by
  simp [← h, hs.apply_smul, ← mul_assoc]

/-- Evaluate a rule of weight `k` after the inverse change of variables. -/
theorem HasWeight.apply_inv_smul (hs : HasWeight k s) (C : VariableChange R) (X : α) :
    s (C⁻¹ • X) = ↑(C.u ^ k) * s X := by
  simp [hs.apply_smul, VariableChange.inv_def]

/-- The zero rule has every weight. -/
@[simp]
theorem hasWeight_zero (k : ℤ) : HasWeight k (0 : α → R) :=
  fun C X ↦ by simp

/-- Constant rules have weight zero. -/
@[simp]
theorem hasWeight_const (a : R) : HasWeight 0 (fun _ : α ↦ a) :=
  fun C X ↦ by simp

/-- The unit rule has weight zero. -/
@[simp]
theorem hasWeight_one : HasWeight 0 (1 : α → R) := by
  rw [Pi.one_def]
  exact hasWeight_const 1

/-- The sum of two rules of the same weight has that weight. -/
theorem HasWeight.add (hs : HasWeight k s) (ht : HasWeight k t) : HasWeight k (s + t) :=
  fun C X ↦ by simp only [Pi.add_apply, hs.apply_smul, ht.apply_smul, mul_add]

/-- Negation preserves weight. -/
theorem HasWeight.neg (hs : HasWeight k s) : HasWeight k (-s) :=
  fun C X ↦ by simp only [Pi.neg_apply, hs.apply_smul, mul_neg]

/-- The difference of two rules of the same weight has that weight. -/
theorem HasWeight.sub (hs : HasWeight k s) (ht : HasWeight k t) : HasWeight k (s - t) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

/-- Scalar multiplication preserves weight. -/
theorem HasWeight.smul {S : Type*} [SMul S R] [SMulCommClass S R R] (hs : HasWeight k s) (a : S) :
    HasWeight k (a • s) :=
  fun C X ↦ by simp only [Pi.smul_apply, hs.apply_smul, mul_smul_comm]

/-- The weight of a product is the sum of the weights. -/
theorem HasWeight.mul (hs : HasWeight k s) (ht : HasWeight l t) : HasWeight (k + l) (s * t) :=
  fun C X ↦ by
    simp only [Pi.mul_apply, hs.apply_smul, ht.apply_smul, neg_add, zpow_add, Units.val_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Taking the `n`-th power multiplies the weight by `n`. -/
theorem HasWeight.pow (hs : HasWeight k s) (n : ℕ) : HasWeight (k * n) (s ^ n) :=
  fun C X ↦ by simp [hs.apply_smul, mul_pow, ← neg_mul, zpow_mul]

/-- Pulling a rule back along an equivariant map preserves its weight. -/
theorem HasWeight.comp {β : Type*} [SMul (VariableChange R) β] (hs : HasWeight k s)
    (f : β →[VariableChange R] α) : HasWeight k (s ∘ f) :=
  fun C X ↦ by simp only [Function.comp_apply, map_smul, hs.apply_smul]

/-- Over a field, taking the `n`-th power multiplies the weight by `n`, for every integer `n`. -/
theorem HasWeight.zpow {F : Type*} [Field F] [SMul (VariableChange F) α] {s : α → F}
    (hs : HasWeight k s) (n : ℤ) : HasWeight (k * n) (s ^ n) :=
  fun C X ↦ by simp [hs.apply_smul, mul_zpow, ← neg_mul, zpow_mul]

end TauCeti.WeierstrassCurve
