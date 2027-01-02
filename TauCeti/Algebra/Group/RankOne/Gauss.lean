/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# A rank-one Gauss relation

Let the units of a commutative ring act by conjugation through a homomorphism `l` into a group.
Suppose the weights on two parametrized families `x` and `y` are `2` and `-2`, respectively,
and `x` takes addition to multiplication. Suppose `x(b) y(c) x(d)` inverts `l` and `abc = -1`.
For units `v` and `p = 1 + auv` with `p⁻¹` and `cp/v` squares, `TauCeti.gauss_of_inverts_of_sq`
gives `x(u) y(v) = y(v/p) l(p) x(-cad u/p)`. No additive law for `y` is required.

Conversely, the relation restricts the weights. For parameters in an infinite field, let both `x`
and `y` take addition to multiplication, let `x` be injective, and suppose that
`x(u) y(v) = y(v/p) l(p) x(u/p)` for all nonzero `p = 1 + auv`, where `a ≠ 0`. If an element `t` of
the group acts on `x` and `y` by conjugation with weights `k` and `m`, then `k m = 1`
(`TauCeti.mul_eq_one_of_gauss`).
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

/-- Compare the relation for `(k u, m v)` with the conjugate by `t` of the relation for `(u, v)`. -/
private theorem mul_mul_eq_conj_of_gauss {F G : Type*} [Field F] [Group G] {x y : F → G}
    {l : Fˣ → G} (hxm : ∀ u v, x (u + v) = x u * x v) (hym : ∀ u v, y (u + v) = y u * y v) {a : F}
    (ha : a ≠ 0) (h : ∀ (u v : F) (p : Fˣ), (p : F) = 1 + a * (u * v) →
      x u * y v = y (↑p⁻¹ * v) * l p * x (↑p⁻¹ * u))
    {t : G} {k m p q : Fˣ} (hx : ∀ u, t * x u = x (k * u) * t) (hy : ∀ v, t * y v = y (m * v) * t)
    {w d e v : F} (hp : (p : F) = 1 + w) (hq : (q : F) = 1 + k * m * w) (hd : d = ↑q⁻¹ - ↑p⁻¹)
    (he : e = k * m * w * d / a) (hv : v ≠ 0) :
    y (v * d) * l q * x (e / v) = t * l p * t⁻¹ := by
  obtain ⟨u, hu⟩ : ∃ u, u = w / (a * v) := ⟨_, rfl⟩
  have h₁ := h (m * u) (↑m⁻¹ * v) p (by
    rw [hp, mul_mul_mul_comm, Units.mul_inv, hu]; field_simp)
  have h₂ := h (k * (m * u)) v q (by rw [hq, hu]; field_simp)
  have h₃ : y (↑p⁻¹ * v) * (t * l p * t⁻¹) * x (k * (↑p⁻¹ * (m * u))) =
      x (k * (m * u)) * y v := by
    have hx' (z : F) : x (k * z) = t * x z * t⁻¹ := eq_mul_inv_of_mul_eq (hx z).symm
    have hy' (z : F) : y (m * z) = t * y z * t⁻¹ := eq_mul_inv_of_mul_eq (hy z).symm
    have hyv : y v = t * y (↑m⁻¹ * v) * t⁻¹ := by rw [← hy', Units.mul_inv_cancel_left]
    have hyp : y (↑p⁻¹ * v) = t * y (↑p⁻¹ * (↑m⁻¹ * v)) * t⁻¹ := by
      rw [← hy', mul_left_comm, Units.mul_inv_cancel_left]
    calc _ = t * (y (↑p⁻¹ * (↑m⁻¹ * v)) * l p * x (↑p⁻¹ * (m * u))) * t⁻¹ := by
          rw [hyp, hx']; group
      _ = t * (x (m * u) * y (↑m⁻¹ * v)) * t⁻¹ := by rw [h₁]
      _ = _ := by rw [hx', hyv]; group
  have h₄ : y (↑q⁻¹ * v) = y (↑p⁻¹ * v) * y (v * d) := by rw [← hym, hd]; ring_nf
  have h₅ : x (↑q⁻¹ * (k * (m * u))) = x (e / v) * x (k * (↑p⁻¹ * (m * u))) := by
    rw [← hxm, he, hd, hu]
    congr 1
    field_simp
    ring
  -- The sides agree after multiplication by `y(v / p)` on the left and `x(k m u / p)` on the right.
  have key : y (↑p⁻¹ * v) * (y (v * d) * l q * x (e / v)) * x (k * (↑p⁻¹ * (m * u))) =
      y (↑p⁻¹ * v) * (t * l p * t⁻¹) * x (k * (↑p⁻¹ * (m * u))) := by
    rw [h₃, h₂, h₄, h₅]
    group
  exact mul_left_cancel (mul_right_cancel key)

/-- **The weights in a Gauss relation are inverse to each other.** Over an infinite field `F`, let
`x` and `y` take addition to multiplication, let `x` be injective, and suppose that
`x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + a u v` is nonzero, where `a ≠ 0` and `l` is
any function. If conjugation by an element `t` multiplies the parameter of `x` by `k` and that of
`y` by `m`, then `k m = 1`. -/
theorem mul_eq_one_of_gauss {F G : Type*} [Field F] [Infinite F] [Group G] {x y : F → G}
    {l : Fˣ → G} (hxi : Function.Injective x) (hxm : ∀ u v, x (u + v) = x u * x v)
    (hym : ∀ u v, y (u + v) = y u * y v) {a : F} (ha : a ≠ 0)
    (h : ∀ (u v : F) (p : Fˣ), (p : F) = 1 + a * (u * v) →
      x u * y v = y (↑p⁻¹ * v) * l p * x (↑p⁻¹ * u))
    {t : G} {k m : Fˣ} (hx : ∀ u, t * x u = x (k * u) * t) (hy : ∀ v, t * y v = y (m * v) * t) :
    k * m = 1 := by
  classical
  by_contra hne
  have hz : (k * m : F) ≠ 1 := fun h ↦ hne (Units.ext h)
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({0, -1, -(k * m : F)⁻¹} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  lift 1 + w to Fˣ using IsUnit.mk0 _ fun h ↦ hw.2.1 (by linear_combination h) with p hp
  lift 1 + k * m * w to Fˣ using IsUnit.mk0 _ fun h ↦ hw.2.2 (by field_simp; linear_combination h)
    with q hq
  obtain ⟨d, hd⟩ : ∃ d : F, d = ↑q⁻¹ - ↑p⁻¹ := ⟨_, rfl⟩
  have hqp : q ≠ p := fun h ↦ hz <| mul_right_cancel₀ hw.1 <| by
    linear_combination hp - hq + congrArg Units.val h
  have hd₀ : d ≠ 0 := hd ▸ sub_ne_zero.mpr (Units.val_injective.ne (inv_injective.ne hqp))
  obtain ⟨e, he⟩ : ∃ e, e = k * m * w * d / a := ⟨_, rfl⟩
  have he₀ : e ≠ 0 := by simp [he, hw.1, hd₀, ha]
  have hconst (v : F) (hv : v ≠ 0) : y (v * d) * l q * x (e / v) = t * l p * t⁻¹ :=
    mul_mul_eq_conj_of_gauss hxm hym ha h hx hy hp hq hd he hv
  have hconj (v : F) (hv : v ≠ 0) : l q * x (e - e / v) * (l q)⁻¹ = y ((v - 1) * d) := by
    have h₁ : y (1 * d) * y ((v - 1) * d) = y (v * d) := by rw [← hym]; ring_nf
    refine mul_left_cancel (a := y (1 * d)) (mul_right_cancel (b := l q * x (e / v)) ?_)
    calc _ = y (1 * d) * l q * (x (e - e / v) * x (e / v)) := by group
      _ = y (1 * d) * l q * x (e / 1) := by rw [← hxm, sub_add_cancel, div_one]
      _ = y (v * d) * l q * x (e / v) := (hconst 1 one_ne_zero).trans (hconst v hv).symm
      _ = _ := by rw [h₁, mul_assoc]
  -- The right side is additive in `v - 1`, and the left side is not.
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -b, 1 - b} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc
  have hbc : b + c - 1 ≠ 0 := fun h ↦ hc.2.2.2 (by linear_combination h)
  have key : l q * x (e - e / b + (e - e / c)) * (l q)⁻¹ =
      l q * x (e - e / (b + c - 1)) * (l q)⁻¹ := by
    calc _ = l q * x (e - e / b) * (l q)⁻¹ * (l q * x (e - e / c) * (l q)⁻¹) := by
          rw [hxm]; group
      _ = y ((b - 1) * d + (c - 1) * d) := by rw [hconj b hb.1, hconj c hc.1, hym]
      _ = y ((b + c - 1 - 1) * d) := congrArg y (by ring)
      _ = _ := (hconj _ hbc).symm
  have h₀ := hxi (mul_left_cancel (mul_right_cancel key))
  have h₁ : (b + c) * ((b - 1) * (c - 1)) = 0 := by
    have hb₀ := hb.1
    have hc₀ := hc.1
    field_simp at h₀
    linear_combination h₀
  simp only [mul_eq_zero, sub_eq_zero, hb.2, hc.2.1, or_false] at h₁
  exact hc.2.2.1 (by linear_combination h₁)

end TauCeti
