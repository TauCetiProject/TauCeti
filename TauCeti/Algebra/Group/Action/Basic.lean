/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Action.Basic
import TauCeti.Logic.Function.Iterate

/-!
# Basic identities for group actions

## Main results

* `IsScalarTower.of_commMagma`: for a commutative product, scalars that commute
  with left multiplication also commute with right multiplication.
* `TauCeti.smulCommClass_of_isScalarTower`: commuting actions remain compatible after
  restriction along a scalar tower.
* `TauCeti.smul_smul_eq_mul_mul_inv_smul_smul`: acting by `g` carries the action of `n` to the
  action of the conjugate `g * n * g⁻¹`.
* `TauCeti.smul_smul_eq_of_smul_eq`: the translate by `g` of a point that `e x` fixes is fixed by
  `e (g • x)`, for a family of scalars with `g • e x = e (g • x)`.
* `TauCeti.mul_mul_mul_eq_mul_smul_of_commute`: multiplicativity of two-sided compression by a
  product of commuting elements.
* `Function.Bijective.of_smul_iterate`: a self-map is bijective if a translate `g • f^[n]` of a
  positive iterate by a group action is.
-/

public section

/-- For a commutative product, scalar compatibility in the second variable implies
compatibility in the first. Unlike `IsScalarTower.of_commMonoid`, this applies to
nonassociative products. -/
theorem IsScalarTower.of_commMagma (R A : Type*) [CommMagma A] [SMul R A]
    [SMulCommClass R A A] : IsScalarTower R A A where
  smul_assoc r x y := by
    rw [smul_eq_mul, smul_eq_mul, mul_comm (r • x), mul_smul_comm, mul_comm y]

namespace TauCeti

/-- An action commuting with the action of `T` also commutes with scalars acting via `T`. -/
theorem smulCommClass_of_isScalarTower {R S : Type*} (T : Type*) {M : Type*}
    [SMul R M] [SMul S T] [SMul S M] [Monoid T] [MulAction T M]
    [IsScalarTower S T M] [SMulCommClass R T M] : SMulCommClass R S M where
  smul_comm r s m := by
    rw [← smul_one_smul T s m, smul_comm r, smul_one_smul]

/-- In any group action, acting by `g` carries the action of `n` to the action of the conjugate
`g * n * g⁻¹`: the point `g • n • a` is `(g * n * g⁻¹) • g • a`. -/
theorem smul_smul_eq_mul_mul_inv_smul_smul {G Ω : Type*} [Group G] [MulAction G Ω] (g n : G)
    (a : Ω) : g • n • a = (g * n * g⁻¹) • g • a := by
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

/-- Let `g • e x = e (g • x)`. If `e x` fixes `m`, then `e (g • x)` fixes the translate `g • m`. For
idempotents this says that `g` maps the component `e x • M` to the component `e (g • x) • M`. -/
theorem smul_smul_eq_of_smul_eq {G S M X : Type*} [SMul G X] [SMul G S] [SMul G M] [SMul S M]
    [SMulDistribClass G S M] {e : X → S} (hG : ∀ (g : G) x, g • e x = e (g • x)) {x : X} {m : M}
    (hm : e x • m = m) (g : G) : e (g • x) • g • m = g • m := by
  rw [← hG, ← smul_distrib_smul, hm]

/-- Multiplicativity of compression by a product of commuting elements: if `p = p₁ * p₂` with
`p₁` and `p₂` commuting and absorbed by `p`, `x` commutes with `p₂`, `y` commutes with `p₁`, and
`p * x * p = c₁ • p`, `p * y * p = c₂ • p`, then `p * (x * y) * p = (c₁ * c₂) • p`. -/
theorem mul_mul_mul_eq_mul_smul_of_commute
    {M α : Type*} [Mul M] [Semigroup α] [SMul M α]
    [IsScalarTower M M α] [IsScalarTower M α α]
    {p p₁ p₂ x y : α} {c₁ c₂ : M}
    (hp : p = p₁ * p₂) (hcomm : Commute p₁ p₂) (hp₁ : p * p₁ = p) (hp₂ : p * p₂ = p)
    (hx : Commute x p₂) (hy : Commute p₁ y)
    (hc₁ : p * x * p = c₁ • p) (hc₂ : p * y * p = c₂ • p) :
    p * (x * y) * p = (c₁ * c₂) • p := by
  have hp' : p₂ * p₁ = p := hcomm.symm.eq.trans hp.symm
  have h1 : p * x * p₁ = p * x * p := by
    calc p * x * p₁ = p * p₂ * x * p₁ := by rw [hp₂]
      _ = p * x * (p₂ * p₁) := by rw [mul_assoc p p₂ x, hx.symm.eq]; simp only [mul_assoc]
      _ = p * x * p := by rw [hp']
  have h2 : p * y * p₂ = p * y * p := by
    calc p * y * p₂ = p * p₁ * y * p₂ := by rw [hp₁]
      _ = p * y * (p₁ * p₂) := by rw [mul_assoc p p₁ y, hy.eq]; simp only [mul_assoc]
      _ = p * y * p := by rw [← hp]
  calc p * (x * y) * p
      = p * (x * y) * (p₁ * p₂) := by rw [← hp]
    _ = p * x * (y * p₁) * p₂ := by simp only [mul_assoc]
    _ = (p * x * p₁) * (y * p₂) := by rw [hy.symm.eq]; simp only [mul_assoc]
    _ = c₁ • (p * y * p₂) := by rw [h1, hc₁, smul_mul_assoc, mul_assoc]
    _ = (c₁ * c₂) • p := by rw [h2, hc₂, ← smul_assoc, smul_eq_mul]

end TauCeti

/-- A self-map `f` of a set with a group action is bijective if a translate `g • f^[n]` of a
positive iterate is. -/
theorem Function.Bijective.of_smul_iterate {G α : Type*} [Group G] [MulAction G α] {g : G}
    {f : α → α} {n : ℕ} (hn : n ≠ 0) (h : Bijective (g • f^[n])) : Bijective f := by
  have hcomp : g • f^[n] = (g • · : α → α) ∘ f^[n] := funext fun x ↦ by
    rw [Pi.smul_apply, comp_apply]
  rw [hcomp, (MulAction.bijective g).of_comp_iff'] at h
  exact h.of_iterate hn
