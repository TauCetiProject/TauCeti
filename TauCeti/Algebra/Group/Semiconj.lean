/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Group.Semiconj.Defs
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Conj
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
* `SemiconjBy.right_unique`: a right regular element, for instance a unit, semiconjugates `x` to at
  most one element.
* `SemiconjBy.pow_left_pow_pow`: if `F` semiconjugates `T ^ q` to `T`, then `F ^ k`
  semiconjugates `T ^ q ^ k` to `T`.
* `TauCeti.inv_pow_mul_mul_pow_pow_pow_of_mul_mul_inv_eq_pow`: if `s * t * s⁻¹ = t ^ q` in a group,
  then `s⁻⁽ⁱ⁺ʲ⁾ * t * sⁱ⁺ʲ` is a `q ^ j`-th root of `s⁻ⁱ * t * sⁱ`.
* `SemiconjBy.pow_left_iterate`: if `u` semiconjugates `f x` to `f (φ x)` for every `x`, then
  `u ^ n` semiconjugates `f x` to `f (φ^[n] x)`.
* `SemiconjBy.exists_iterate_pow_pow`: if `F * θ u = u ^ q * F` for an endomorphism `θ`, then some
  `F'` satisfies `F' * θ^[k] u = u ^ q ^ k * F'`.
* `SemiconjBy.conj_map_pow`: in a group, the relation `F * θ u = u ^ q * F` is preserved when
  `(u, F)` is replaced by `(g * u * g⁻¹, g * F * (θ g)⁻¹)`.
* `MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow`: if `u (φ τ φ⁻¹) = u τ ^ q` for a monoid
  hom `u` out of a group, then `u φ⁻¹` semiconjugates `u τ ^ q` to `u τ`.
* `TauCeti.pow_mul_mul_inv_pow_of_mul_mul_inv_eq_pow`: if `s * t * s⁻¹ = t ^ q` in a group, then
  `s ^ j * t * (s ^ j)⁻¹ = t ^ q ^ j`.
* `Set.pow_mul_mul_inv_mem_of_forall`, `Set.inv_pow_mul_mul_mem_of_forall`: a set stable under
  conjugation by `t`, or by `t⁻¹`, is stable under conjugation by its powers.
* `Set.pow_mul_mul_inv_mem_of_le`: if a set stable under conjugation by `t` contains the conjugate
  of `x` by `t ^ j`, it contains the conjugates of `x` by all higher powers of `t`;
  `Set.inv_pow_mul_mul_mem_of_le` is the same for `t⁻¹`.
* `SemiconjBy.apply_apply`, `Commute.apply_apply`: pointwise form `g (A v) = B (g v)` (resp.
  `f (g v) = g (f v)`) of a semiconjugation or commutation of endomorphism-like maps.
* `SemiconjBy.apply_eq_zero`: if `g * A = B * g` and `A v = 0`, then `B (g v) = 0`.
* `Commute.pow_mul_mul_pow_eq_pow_mul`: if `a` commutes with `c` and `a * b * c = c ^ k * b`, then
  `a ^ n * b * c ^ n = c ^ (k * n) * b`. This is the relation satisfied by a semilinear map `b`, the
  action of a scalar `c` and a multiplier `a` with `a σ(c) = cᵏ`.
-/

public section

/-- If `a` commutes with `c` and `a * b * c = c ^ k * b`, then
`a ^ (n + 1) * b * c = c ^ k * (a ^ n * b)`. -/
theorem Commute.pow_succ_mul_mul_eq_pow_mul_pow_mul {M : Type*} [Monoid M] {a b c : M} {k : ℕ}
    (hac : Commute a c) (h : a * b * c = c ^ k * b) (n : ℕ) :
    a ^ (n + 1) * b * c = c ^ k * (a ^ n * b) := by
  rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc a, h, ← mul_assoc, (hac.pow_pow n k).eq,
    mul_assoc]

/-- If `a` commutes with `c` and `a * b * c = c ^ k * b`, then
`a ^ n * b * c ^ n = c ^ (k * n) * b`. -/
theorem Commute.pow_mul_mul_pow_eq_pow_mul {M : Type*} [Monoid M] {a b c : M} {k : ℕ}
    (hac : Commute a c) (h : a * b * c = c ^ k * b) (n : ℕ) :
    a ^ n * b * c ^ n = c ^ (k * n) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' c, ← mul_assoc, hac.pow_succ_mul_mul_eq_pow_mul_pow_mul h, mul_assoc, ih,
      ← mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm]

/-- If `a * b = c` and `b * a = c` in a semigroup, then `a` commutes with `c`. -/
theorem Commute.of_mul_eq {M : Type*} [Semigroup M] {a b c : M}
    (h : a * b = c) (h' : b * a = c) : Commute a c := by
  rw [Commute, SemiconjBy, ← h', ← mul_assoc, h, h']

/-- A right regular element `a`, for instance a unit, semiconjugates `x` to at most one element: if
`a * x = y * a` and `a * x = z * a`, then `y = z`. -/
theorem SemiconjBy.right_unique {M : Type*} [Mul M] {a x y z : M} (hy : SemiconjBy a x y)
    (hz : SemiconjBy a x z) (ha : IsRightRegular a) : y = z :=
  ha (hy.eq.symm.trans hz.eq)

/-- **Iterated semiconjugation onto a power.** If `F * T ^ q = T * F`, then
`F ^ k * T ^ q ^ k = T * F ^ k` for every `k`. -/
theorem SemiconjBy.pow_left_pow_pow {M : Type*} [Monoid M] {T F : M} {q : ℕ}
    (h : SemiconjBy F (T ^ q) T) (k : ℕ) : SemiconjBy (F ^ k) (T ^ q ^ k) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' F, Nat.pow_succ, pow_mul]
    exact h.mul_left (ih.pow_right q)

/-- **Roots from iterated conjugation.** If `s * t * s⁻¹ = t ^ q` in a group, then
`s⁻⁽ⁱ⁺ʲ⁾ * t * sⁱ⁺ʲ` is a `q ^ j`-th root of `s⁻ⁱ * t * sⁱ`. -/
theorem TauCeti.inv_pow_mul_mul_pow_pow_pow_of_mul_mul_inv_eq_pow {G : Type*} [Group G] {s t : G}
    {q : ℕ} (h : s * t * s⁻¹ = t ^ q) (i j : ℕ) :
    ((s ^ (i + j))⁻¹ * t * s ^ (i + j)) ^ q ^ j = (s ^ i)⁻¹ * t * s ^ i := by
  have hs : SemiconjBy s⁻¹ (t ^ q) t := by simp [SemiconjBy, ← h, mul_assoc]
  have hj := (hs.pow_left_pow_pow j).eq
  have hc := conj_pow (i := q ^ j) (a := (s ^ (i + j))⁻¹) (b := t)
  rw [inv_inv] at hc
  rw [hc, add_comm, pow_add, mul_inv_rev, mul_assoc _ _ (t ^ q ^ j), ← inv_pow s j, hj]
  group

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

/-- **Iterating a twisted semiconjugation onto a power.** Let `θ` be an endomorphism of a monoid. If
`F * θ u = u ^ q * F`, then some `F'` satisfies `F' * θ^[k] u = u ^ q ^ k * F'`. -/
theorem SemiconjBy.exists_iterate_pow_pow {M : Type*} [Monoid M] {θ : M →* M} {u F : M} {q : ℕ}
    (h : SemiconjBy F (θ u) (u ^ q)) (k : ℕ) : ∃ F', SemiconjBy F' (θ^[k] u) (u ^ q ^ k) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨F', hF'⟩ := ih
    have hθ := hF'.map θ
    rw [map_pow, ← Function.iterate_succ_apply' θ] at hθ
    refine ⟨F * θ F', ?_⟩
    rw [Nat.pow_succ', pow_mul]
    exact (h.pow_right (q ^ k)).mul_left hθ

/-- **Twisted conjugation preserves a twisted semiconjugation onto a power.** Let `θ` be an
endomorphism of a group. If `F * θ u = u ^ q * F`, then the same relation holds for
`g * u * g⁻¹` and `g * F * (θ g)⁻¹`. -/
theorem SemiconjBy.conj_map_pow {G : Type*} [Group G] {θ : G →* G} {u F : G} {q : ℕ}
    (h : SemiconjBy F (θ u) (u ^ q)) (g : G) :
    SemiconjBy (g * F * (θ g)⁻¹) (θ (g * u * g⁻¹)) ((g * u * g⁻¹) ^ q) :=
  (((conj_mk g u).pow_right q).mul_left h).mul_left ((conj_mk g u).map θ).inv_symm_left

/-- If a monoid hom `u` out of a group satisfies `u (φ τ φ⁻¹) = u τ ^ q`, then `u φ⁻¹`
semiconjugates `u τ ^ q` to `u τ`, that is `u φ⁻¹ * u τ ^ q = u τ * u φ⁻¹`. Combined with
`SemiconjBy.pow_left_pow_pow` this gives `u φ⁻ᵏ * u τ ^ q ^ k = u τ * u φ⁻ᵏ`. -/
theorem MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow {G M : Type*} [Group G] [Monoid M]
    {u : G →* M} {τ φ : G} {q : ℕ} (h : u (φ * τ * φ⁻¹) = u τ ^ q) :
    SemiconjBy (u φ⁻¹) (u τ ^ q) (u τ) := by
  rw [SemiconjBy, ← h, ← map_mul, ← map_mul]
  congr 1
  group

namespace TauCeti

/-- If `s * t * s⁻¹ = t ^ q` in a group, then `s ^ j * t * (s ^ j)⁻¹ = t ^ q ^ j`. -/
theorem pow_mul_mul_inv_pow_of_mul_mul_inv_eq_pow {G : Type*} [Group G] {s t : G} {q : ℕ}
    (h : s * t * s⁻¹ = t ^ q) (j : ℕ) : s ^ j * t * (s ^ j)⁻¹ = t ^ q ^ j := by
  have h1 := (MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow (u := MonoidHom.id G) h)
    |>.pow_left_pow_pow j
  rw [MonoidHom.id_apply, MonoidHom.id_apply, inv_pow] at h1
  rw [mul_assoc, ← h1.eq, mul_inv_cancel_left]

end TauCeti

/-- A set stable under conjugation by `t` is stable under conjugation by the powers of `t`. -/
theorem Set.pow_mul_mul_inv_mem_of_forall {G : Type*} [Group G] {s : Set G} {t : G}
    (h : ∀ x ∈ s, t * x * t⁻¹ ∈ s) (k : ℕ) : ∀ x ∈ s, t ^ k * x * (t ^ k)⁻¹ ∈ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    simpa [pow_succ', mul_assoc] using h _ (ih x hx)

/-- A set stable under conjugation by `t⁻¹` is stable under conjugation by the powers of `t⁻¹`. -/
theorem Set.inv_pow_mul_mul_mem_of_forall {G : Type*} [Group G] {s : Set G} {t : G}
    (h : ∀ x ∈ s, t⁻¹ * x * t ∈ s) (k : ℕ) : ∀ x ∈ s, (t ^ k)⁻¹ * x * t ^ k ∈ s := by
  simpa using Set.pow_mul_mul_inv_mem_of_forall (t := t⁻¹) (by simpa using h) k

/-- If a set is stable under conjugation by `t` and contains the conjugate of `x` by `t ^ j`, it
contains the conjugates of `x` by all higher powers of `t`. -/
theorem Set.pow_mul_mul_inv_mem_of_le {G : Type*} [Group G] {s : Set G} {t x : G}
    (h : ∀ y ∈ s, t * y * t⁻¹ ∈ s) {j k : ℕ} (hjk : j ≤ k) (hj : t ^ j * x * (t ^ j)⁻¹ ∈ s) :
    t ^ k * x * (t ^ k)⁻¹ ∈ s := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hjk
  simpa only [pow_add, mul_inv_rev, mul_assoc] using Set.pow_mul_mul_inv_mem_of_forall h i _ hj

/-- If a set is stable under conjugation by `t⁻¹` and contains the conjugate of `x` by `(t ^ j)⁻¹`,
it contains the conjugates of `x` by all higher powers of `t⁻¹`. -/
theorem Set.inv_pow_mul_mul_mem_of_le {G : Type*} [Group G] {s : Set G} {t x : G}
    (h : ∀ y ∈ s, t⁻¹ * y * t ∈ s) {j k : ℕ} (hjk : j ≤ k) (hj : (t ^ j)⁻¹ * x * t ^ j ∈ s) :
    (t ^ k)⁻¹ * x * t ^ k ∈ s := by
  simpa using Set.pow_mul_mul_inv_mem_of_le (t := t⁻¹) (by simpa using h) hjk (by simpa using hj)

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
