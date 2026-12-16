/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic

/-!
# Weight of a rule on pointed elliptic curves

A function on elliptic Weierstrass models with a point of exact order `N` records
a rule evaluated at the model's invariant differential. A change of variables `C`
pulls the new differential back to `C.u` times the old one, so a rule homogeneous
of degree `-k` in the differential transforms by `C.u ^ (-k)`. This is the convention of
`WeierstrassCurve.IsWeaklyHolomorphicModularForm`, here with a marked point and
without any regularity condition.

Rules of a fixed weight are closed under addition and scalar multiplication.
Weights add under multiplication, so the `n`-th power of a rule of weight `k` has
weight `k * n`. The invariant `c₄` gives a rule of weight four at every level.
-/

public section

open WeierstrassCurve

namespace TauCeti.PointedWeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] {N : ℕ}

/-- The transformation law of a weight-`k` rule under changes of marked Weierstrass model. -/
def HasWeight (k : ℤ) (s : exactOrder F N → F) : Prop :=
  ∀ (C : VariableChange F) (X : exactOrder F N), s (C • X) = (C.u : F) ^ (-k) * s X

/-- A rule has weight `k` precisely when it scales by `u^(-k)` under every change of variables. -/
theorem hasWeight_iff {k : ℤ} {s : exactOrder F N → F} :
    HasWeight k s ↔
      ∀ (C : VariableChange F) (X : exactOrder F N), s (C • X) = (C.u : F) ^ (-k) * s X :=
  Iff.rfl

variable {k l : ℤ} {s t : exactOrder F N → F}

/-- Evaluate a rule of weight `k` after a change of variables. -/
theorem HasWeight.apply_smul (hs : HasWeight k s) (C : VariableChange F) (X : exactOrder F N) :
    s (C • X) = (C.u : F) ^ (-k) * s X :=
  hasWeight_iff.mp hs C X

/-- The zero rule has every weight. -/
@[simp]
theorem hasWeight_zero (k : ℤ) : HasWeight k (0 : exactOrder F N → F) :=
  fun C X ↦ by simp

/-- Constant rules have weight zero. -/
@[simp]
theorem hasWeight_const (a : F) : HasWeight 0 (fun _ : exactOrder F N ↦ a) :=
  fun C X ↦ by simp

/-- The unit rule has weight zero. -/
@[simp]
theorem hasWeight_one : HasWeight 0 (1 : exactOrder F N → F) := by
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
theorem HasWeight.smul (hs : HasWeight k s) (a : F) : HasWeight k (a • s) :=
  fun C X ↦ by simp only [Pi.smul_apply, hs.apply_smul, mul_smul_comm]

/-- The weight of a product is the sum of the weights. -/
theorem HasWeight.mul (hs : HasWeight k s) (ht : HasWeight l t) : HasWeight (k + l) (s * t) :=
  fun C X ↦ by
    simp only [Pi.mul_apply, hs.apply_smul, ht.apply_smul, neg_add, zpow_add₀ C.u.ne_zero]
    exact mul_mul_mul_comm _ _ _ _

/-- Taking the `n`-th power multiplies the weight by `n`. -/
theorem HasWeight.pow (hs : HasWeight k s) (n : ℕ) : HasWeight (k * n) (s ^ n) :=
  fun C X ↦ by simp [hs.apply_smul, mul_pow, ← neg_mul, zpow_mul]

/-- The invariant `c₄`, independent of the marked point, has weight four at every level. -/
theorem hasWeight_c₄ (F : Type*) [Field F] [DecidableEq F] (N : ℕ) :
    HasWeight 4 (fun X : exactOrder F N ↦ X.val.curve.c₄) := by
  intro C X
  simp [variableChange_c₄, zpow_neg, inv_pow]

end TauCeti.PointedWeierstrassCurve
