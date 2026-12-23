/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Group.Semiconj.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Group

/-!
# Semiconjugation lemmas

If `F * T ^ q = T * F` in a monoid (so `F` conjugates `T ^ q` to `T` when `F` is invertible), then
iterating gives `F ^ k * T ^ q ^ k = T * F ^ k`. In a group with `F = φ⁻¹` this is the familiar
consequence `φ ^ k τ φ⁻ᵏ = τ ^ q ^ k` of the relation `φ τ φ⁻¹ = τ ^ q` between a Frobenius
element and a tame inertia generator.

If `u * f x = f (φ x) * u` for every `x`, then iterating gives `u ^ n * f x = f (φ^[n] x) * u ^ n`.
This moves a power of `u` past the coefficients `f x` in a skew polynomial ring, a cyclic algebra
or a crossed product.

For endomorphism-like maps whose multiplication is composition (`IsMulApplyEqComp`), a
semiconjugation `g * A = B * g` acts pointwise as `g (A v) = B (g v)` (`SemiconjBy.apply_apply`,
with the `Commute` specialization `Commute.apply_apply`). When the maps also preserve `0`
(`ZeroHomClass`), `g` maps the kernel of `A` into the kernel of `B` (`SemiconjBy.apply_eq_zero`).

## Main results

* `Commute.of_mul_eq`: if `a * b = c` and `b * a = c` in a semigroup, then `Commute a c`.
* `SemiconjBy.pow_left_pow_pow`: if `F` semiconjugates `T ^ q` to `T`, then `F ^ k`
  semiconjugates `T ^ q ^ k` to `T`.
* `SemiconjBy.pow_left_iterate`: if `u` semiconjugates `f x` to `f (φ x)` for every `x`, then
  `u ^ n` semiconjugates `f x` to `f (φ^[n] x)`.
* `MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow`: if `u (φ τ φ⁻¹) = u τ ^ q` for a monoid
  hom `u` out of a group, then `u φ⁻¹` semiconjugates `u τ ^ q` to `u τ`.
* `SemiconjBy.apply_apply`, `Commute.apply_apply`: pointwise form `g (A v) = B (g v)` (resp.
  `f (g v) = g (f v)`) of a semiconjugation or commutation of endomorphism-like maps.
* `SemiconjBy.apply_eq_zero`: if `g * A = B * g` and `A v = 0`, then `B (g v) = 0`.
-/

public section

/-- If `a * b = c` and `b * a = c` in a semigroup, then `a` commutes with `c`. -/
theorem Commute.of_mul_eq {M : Type*} [Semigroup M] {a b c : M}
    (h : a * b = c) (h' : b * a = c) : Commute a c := by
  rw [Commute, SemiconjBy, ← h', ← mul_assoc, h, h']

/-- **Iterated semiconjugation onto a power.** If `F * T ^ q = T * F`, then
`F ^ k * T ^ q ^ k = T * F ^ k` for every `k`. -/
theorem SemiconjBy.pow_left_pow_pow {M : Type*} [Monoid M] {T F : M} {q : ℕ}
    (h : SemiconjBy F (T ^ q) T) (k : ℕ) : SemiconjBy (F ^ k) (T ^ q ^ k) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' F, Nat.pow_succ, pow_mul]
    exact h.mul_left (ih.pow_right q)

/-- **Iterated semiconjugation along a self-map.** If `u * f x = f (φ x) * u` for every `x`, then
`u ^ n * f x = f (φ^[n] x) * u ^ n` for every `n` and `x`. -/
theorem SemiconjBy.pow_left_iterate {M α : Type*} [Monoid M] {u : M} {f : α → M} {φ : α → α}
    (h : ∀ x, SemiconjBy u (f x) (f (φ x))) (n : ℕ) (x : α) :
    SemiconjBy (u ^ n) (f x) (f (φ^[n] x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact (ih (φ x)).mul_left (h x)

/-- If a monoid hom `u` out of a group satisfies `u (φ τ φ⁻¹) = u τ ^ q`, then `u φ⁻¹`
semiconjugates `u τ ^ q` to `u τ`, that is `u φ⁻¹ * u τ ^ q = u τ * u φ⁻¹`. Combined with
`SemiconjBy.pow_left_pow_pow` this gives `u φ⁻ᵏ * u τ ^ q ^ k = u τ * u φ⁻ᵏ`. -/
theorem MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow {G M : Type*} [Group G] [Monoid M]
    {u : G →* M} {τ φ : G} {q : ℕ} (h : u (φ * τ * φ⁻¹) = u τ ^ q) :
    SemiconjBy (u φ⁻¹) (u τ ^ q) (u τ) := by
  rw [SemiconjBy, ← h, ← map_mul, ← map_mul]
  congr 1
  group

/-- If `g * A = B * g` for endomorphism-like maps, then `g (A v) = B (g v)`. -/
theorem SemiconjBy.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {g A B : F} (h : SemiconjBy g A B) (v : M) : g (A v) = B (g v) := by
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

/-- If `f * g = g * f` for endomorphism-like maps, then `f (g v) = g (f v)`.

This specializes `SemiconjBy.apply_apply` to `Commute` so dot notation `h.apply_apply` is available
on `h : Commute f g`. -/
theorem Commute.apply_apply {F M : Type*} [Mul F] [FunLike F M M] [IsMulApplyEqComp F]
    {f g : F} (h : Commute f g) (v : M) : f (g v) = g (f v) :=
  SemiconjBy.apply_apply h v

/-- If `g * A = B * g` for endomorphism-like maps preserving `0` and `A v = 0`, then
`B (g v) = 0`. -/
theorem SemiconjBy.apply_eq_zero {F M : Type*} [Mul F] [Zero M] [FunLike F M M]
    [IsMulApplyEqComp F] [ZeroHomClass F M M] {g A B : F} (h : SemiconjBy g A B) {v : M}
    (hv : A v = 0) : B (g v) = 0 := by
  rw [← h.apply_apply, hv, map_zero]
