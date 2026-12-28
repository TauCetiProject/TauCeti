/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# A rank-one Gauss relation

Let the units of a commutative ring act by conjugation through a homomorphism `l` into a group.
Suppose the weights on two parametrized families `x` and `y` are `2` and `-2`, respectively,
and `x` takes addition to multiplication. Suppose `x(b) y(c) x(d)` inverts `l` and `abc = -1`.
For units `v` and `p = 1 + auv` with `p⁻¹` and `cp/v` squares, `TauCeti.gauss_of_inverts_of_sq`
gives `x(u) y(v) = y(v/p) l(p) x(-cad u/p)`. No additive law for `y` is required.
-/

public section

namespace TauCeti

variable {A G : Type*} [CommRing A] [Group G] {x y : A → G} {l : Aˣ →* G}

/-- The relation from an element that inverts `l`, for parameters given by one unit `s`. -/
private theorem mul_eq_mul_mul_of_inverts
    (hxm : ∀ a a', x (a + a') = x a * x a')
    (hx : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (x a) = x (↑(s ^ 2) * a))
    (hy : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (y a) = y (↑(s ^ 2)⁻¹ * a))
    {b c d : A} (hn : ∀ s, x b * y c * x d * l s = l s⁻¹ * (x b * y c * x d)) (s : Aˣ) :
    x ((↑(s ^ 2) - 1) * b) * y (↑(s ^ 2)⁻¹ * c) =
      y c * l (s ^ 2)⁻¹ * x ((↑(s ^ 2) * ↑(s ^ 2) - ↑(s ^ 2)) * d) := by
  -- Conjugation by `l s` multiplies the element by `l (s ^ 2)⁻¹` on the right.
  have h1 : MulAut.conj (l s) (x b * y c * x d) = x b * y c * x d * l (s ^ 2)⁻¹ := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mul_assoc _ _ (l s), ← map_mul,
      show (s ^ 2)⁻¹ * s = s⁻¹ by group, hn, inv_inv]
  have h2 : x d * l (s ^ 2)⁻¹ = l (s ^ 2)⁻¹ * x (↑(s ^ 2) * ↑(s ^ 2) * d) := by
    rw [← Units.val_mul, ← sq (s ^ 2), ← hx, MulAut.conj_apply, map_inv]
    group
  rw [map_mul, map_mul, hx, hy, hx, mul_assoc _ (x d), h2] at h1
  have e1 : x ((↑(s ^ 2) - 1) * b) = (x b)⁻¹ * x (↑(s ^ 2) * b) := by
    rw [eq_inv_mul_iff_mul_eq, ← hxm]
    congr 1
    ring
  have e2 : x ((↑(s ^ 2) * ↑(s ^ 2) - ↑(s ^ 2)) * d) =
      x (↑(s ^ 2) * ↑(s ^ 2) * d) * (x (↑(s ^ 2) * d))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hxm]
    congr 1
    ring
  rw [e1, e2]
  calc _ = (x b)⁻¹ * (x (↑(s ^ 2) * b) * y (↑(s ^ 2)⁻¹ * c) * x (↑(s ^ 2) * d)) *
        (x (↑(s ^ 2) * d))⁻¹ := by group
    _ = _ := by rw [h1]; group

/-- **Rank-one Gauss relation for square parameters.** Suppose `x` takes addition to
multiplication, conjugation by `l(s)` scales the parameters of `x, y` by `s², s⁻²`, and
`x(b) y(c) x(d)` inverts `l`. For `abc = -1`, units `c, v, p = 1 + auv` and square roots of
`p⁻¹` and `cp/v`, we have `x(u) y(v) = y(v/p) l(p) x(-cad u/p)`. -/
theorem gauss_of_inverts_of_sq
    (hxm : ∀ a a', x (a + a') = x a * x a')
    (hx : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (x a) = x (↑(s ^ 2) * a))
    (hy : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (y a) = y (↑(s ^ 2)⁻¹ * a))
    {a b d : A} {c : Aˣ} (hn : ∀ s, x b * y c * x d * l s = l s⁻¹ * (x b * y c * x d))
    (ha : a * (b * c) = -1) (u : A) (v p s w : Aˣ) (hp : (p : A) = 1 + a * (u * v))
    (hs : s ^ 2 = p⁻¹) (hw : w ^ 2 = c * p * v⁻¹) :
    x u * y (v : A) = y (↑p⁻¹ * v) * l p * x (-(c * a * d) * (↑p⁻¹ * u)) := by
  -- Conjugate the relation for `s` by `l w`.
  have key := congrArg (MulAut.conj (l w)) (mul_eq_mul_mul_of_inverts hxm hx hy hn s)
  have hl : MulAut.conj (l w) (l p) = l p := by
    rw [MulAut.conj_apply, ((Commute.all w p).map l).mul_inv_cancel]
  simp only [hs, inv_inv, map_mul (MulAut.conj (l w)), hx, hy, hl, hw] at key
  have hvi : (v : A) * ↑v⁻¹ = 1 := v.mul_inv
  have hpi : (p : A) * ↑p⁻¹ = 1 := p.mul_inv
  have hci : (c : A) * ↑c⁻¹ = 1 := c.mul_inv
  have e1 : (↑(c * p * v⁻¹) * ((↑p⁻¹ - 1) * b) : A) = u := by
    simp only [Units.val_mul]
    linear_combination (c * ↑v⁻¹ * b : A) * hpi - (c * ↑v⁻¹ * b : A) * hp -
      (u * v * ↑v⁻¹ : A) * ha + u * hvi
  have e2 : (↑(c * p * v⁻¹)⁻¹ * (p * c) : A) = v := by
    simp only [Units.val_mul, mul_inv, inv_inv]
    linear_combination (v * (c * ↑c⁻¹) : A) * hpi + (v : A) * hci
  have e3 : (↑(c * p * v⁻¹)⁻¹ * c : A) = ↑p⁻¹ * v := by
    simp only [Units.val_mul, mul_inv, inv_inv]
    linear_combination (↑p⁻¹ * v : A) * hci
  have e4 : (↑(c * p * v⁻¹) * ((↑p⁻¹ * ↑p⁻¹ - ↑p⁻¹) * d) : A) = -(c * a * d) * (↑p⁻¹ * u) := by
    simp only [Units.val_mul]
    linear_combination (c * d * ↑v⁻¹ * ↑p⁻¹ : A) * hpi - (c * d * ↑v⁻¹ * ↑p⁻¹ : A) * hp -
      (c * d * a * ↑p⁻¹ * u : A) * hvi
  rwa [e1, e2, e3, e4] at key

end TauCeti
