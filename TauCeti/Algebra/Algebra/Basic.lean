/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Power commutation for scalar-commuting elements of an algebra

Let `A` be an `R`-algebra over a commutative semiring `R`. If two elements satisfy a
scalar-commutation law `x * u = c • (u * x)`, then `x` moves past `u ^ n` with factor `c ^ n`.
When `c = r ^ 2`, induction gives `(u * x) ^ n = r ^ (n * (n - 1)) • (u ^ n * x ^ n)`.

A monoid acting on `A` multiplicatively and commuting with the scalars of `R`, for instance by
`R`-algebra endomorphisms, fixes the image `Algebra.algebraMapSubmonoid A M` of every submonoid `M`
of `R`.

An `R`-linear map `f` between `R`-algebras sends a product `(r - x) * y` with a shifted scalar to
`r * f y - f (x * y)`.

## Main results

* `RingHom.toModule_algebraMap`: `algebraMap R A` induces the given `R`-module structure on `A`.
* `TauCeti.mul_pow_of_mul_eq_smul_mul`: `x * u = c • (u * x)` implies
  `x * u ^ n = c ^ n • (u ^ n * x)`.
* `TauCeti.pow_mul_of_mul_eq_smul_mul`: `x * u = c • (u * x)` implies
  `x ^ n * u = c ^ n • (u * x ^ n)`.
* `TauCeti.mul_pow_of_mul_eq_sq_smul_mul`: `x * u = r ^ 2 • (u * x)` implies
  `(u * x) ^ n = r ^ (n * (n - 1)) • (u ^ n * x ^ n)`.
* `TauCeti.exists_pow_eq_algebraMap_mul_pow_of_modEq`: if `x ^ m` is the image of a scalar
  unit, then powers of `x` with congruent exponents modulo `m` differ by a scalar unit.
* `TauCeti.Algebra.smul_eq_of_mem_algebraMapSubmonoid`: such an action fixes the elements of
  `Algebra.algebraMapSubmonoid A M`.
* `TauCeti.sub_algebraMap_mul_add_algebraMap_eq_zero_iff`: the factored and expanded forms
  of a quadratic relation with scalar roots `a` and `-b` are equivalent.
* `TauCeti.inv_smul_mul_self_of_mul_self`: if `x * x = (s ^ 2 - 1) • x + s ^ 2 • 1` for a scalar
  unit `s`, then `s⁻¹ • x` satisfies the Hecke quadratic relation `T * T = (s - s⁻¹) • T + 1`.
* `TauCeti.inv_algebraMap_eq_smul_inv_algebraMap_mul`: in a field `K` that is an `S`-algebra,
  `1/d = d' • 1/(d d')` when the image of `d'` is nonzero (refining a denominator).
* `LinearMap.map_algebraMap_sub_mul`: an `R`-linear map `f` sends `(r - x) * y` to
  `r * f y - f (x * y)`, extending Mathlib's `LinearMap.map_algebraMap_mul`.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If `x * u = c • (u * x)` in an `R`-algebra, then `x * u ^ n = c ^ n • (u ^ n * x)`. -/
theorem mul_pow_of_mul_eq_smul_mul {c : R} {u x : A} (h : x * u = c • (u * x)) (n : ℕ) :
    x * u ^ n = c ^ n • (u ^ n * x) := by
  have hxu : SemiconjBy x u (c • u) := by rw [SemiconjBy, smul_mul_assoc, h]
  simpa only [smul_pow, smul_mul_assoc] using (hxu.pow_right n).eq

/-- If `x * u = c • (u * x)` in an `R`-algebra, then `x ^ n * u = c ^ n • (u * x ^ n)`. -/
theorem pow_mul_of_mul_eq_smul_mul {c : R} {u x : A} (h : x * u = c • (u * x)) (n : ℕ) :
    x ^ n * u = c ^ n • (u * x ^ n) := by
  have hux : SemiconjBy u (c • x) x := by rw [SemiconjBy, mul_smul_comm, h]
  rw [← (hux.pow_right n).eq, smul_pow, mul_smul_comm]

/-- If `x * u = r ^ 2 • (u * x)` in an `R`-algebra, then
`(u * x) ^ n = r ^ (n * (n - 1)) • (u ^ n * x ^ n)`. -/
theorem mul_pow_of_mul_eq_sq_smul_mul {r : R} {u x : A} (h : x * u = r ^ 2 • (u * x))
    (n : ℕ) : (u * x) ^ n = r ^ (n * (n - 1)) • (u ^ n * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxnu := pow_mul_of_mul_eq_smul_mul h n
    have hexp : n * (n - 1) + 2 * n = (n + 1) * n := by cases n <;> grind
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (x ^ n), hxnu, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_mul, ← pow_add, hexp, mul_assoc u (x ^ n) x, ← pow_succ x,
      ← mul_assoc (u ^ n) u, ← pow_succ u, Nat.add_sub_cancel]

/-- If `x ^ m` is the image of a scalar unit, then powers of `x` with congruent exponents
modulo `m` differ by the image of a scalar unit. -/
theorem exists_pow_eq_algebraMap_mul_pow_of_modEq {x : A} {t : Rˣ} {m i j : ℕ}
    (ht : x ^ m = algebraMap R A t) (hij : i ≡ j [MOD m]) :
    ∃ c : Rˣ, x ^ i = algebraMap R A c * x ^ j := by
  have hpow (a : ℕ) : x ^ a = algebraMap R A (↑(t ^ (a / m)) : R) * x ^ (a % m) := by
    calc
      x ^ a = x ^ (m * (a / m) + a % m) := by rw [add_comm, Nat.mod_add_div]
      _ = _ := by simp [pow_add, pow_mul, ht]
  have hrem : i % m = j % m := hij
  refine ⟨t ^ (i / m) / t ^ (j / m), ?_⟩
  rw [hpow i, hpow j, hrem, ← mul_assoc, ← map_mul, ← Units.val_mul, div_mul_cancel]

/-- A quadratic relation with scalar roots `a` and `-b` in a possibly noncommutative algebra. -/
theorem sub_algebraMap_mul_add_algebraMap_eq_zero_iff {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (a b : R) (x : A) :
    (x - algebraMap R A a) * (x + algebraMap R A b) = 0 ↔
      x * x = (a - b) • x + algebraMap R A (a * b) := by
  rw [← sub_eq_zero (a := x * x), map_mul]
  simp only [sub_mul, mul_add, ← Algebra.commutes _ x, Algebra.smul_def, map_sub]
  abel_nf

/-- **The Hecke normalization.** If `x * x = (s ^ 2 - 1) • x + s ^ 2 • 1` for a unit `s` of a
commutative ring `R`, then `T = s⁻¹ • x` satisfies the Hecke quadratic relation
`T * T = (s - s⁻¹) • T + 1`. -/
theorem inv_smul_mul_self_of_mul_self {R : Type*} [CommRing R] [Algebra R A] (s : Rˣ) {x : A}
    (hx : x * x = ((s : R) ^ 2 - 1) • x + (s : R) ^ 2 • (1 : A)) :
    ((↑s⁻¹ : R) • x) * ((↑s⁻¹ : R) • x) = ((s : R) - ↑s⁻¹) • ((↑s⁻¹ : R) • x) + 1 := by
  have hs : (↑s⁻¹ : R) * s = 1 := s.inv_mul
  rw [smul_mul_smul_comm, hx]
  match_scalars
  · linear_combination ((↑s⁻¹ : R) * s) * hs
  · linear_combination ((↑s⁻¹ : R) * s + 1) * hs

/-- **Refining a denominator**: in a field `K` that is an `S`-algebra, `1/d = d' • 1/(d d')` when
the image of `d'` in `K` is nonzero. -/
theorem inv_algebraMap_eq_smul_inv_algebraMap_mul {S K : Type*} [CommSemiring S] [Field K]
    [Algebra S K] {d d' : S} (hd' : algebraMap S K d' ≠ 0) :
    (algebraMap S K d)⁻¹ = d' • (algebraMap S K (d * d'))⁻¹ := by
  rw [Algebra.smul_def, map_mul]
  field_simp

/-- A monoid `G` acting on the `R`-algebra `A` multiplicatively and commuting with the scalars of
`R`, for instance by `R`-algebra endomorphisms, fixes the image in `A` of a submonoid of `R`. -/
theorem Algebra.smul_eq_of_mem_algebraMapSubmonoid {G : Type*} [Monoid G]
    [MulDistribMulAction G A] [SMulCommClass G R A] {M : Submonoid R} (g : G) {a : A}
    (ha : a ∈ Algebra.algebraMapSubmonoid A M) : g • a = a := by
  obtain ⟨m, -, rfl⟩ := ha
  exact smul_algebraMap g m

/-- Suppose `X = a * s` commutes with `s` and `s * P = r • P`.
Then each power of `X` acts on `P` by the corresponding power of `a` scaled by `r ^ n`. -/
theorem pow_mul_eq_smul_pow_mul_of_commute {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] {P X a s : A} {r : R}
    (ha : X = a * s) (hc : Commute s X) (hs : s * P = r • P) (n : ℕ) :
    X ^ n * P = (r ^ n) • (a ^ n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' X, mul_assoc]
    calc
      _ = a * (s * (X ^ n * P)) := by rw [← mul_assoc a s, ← ha]
      _ = _ := by
        rw [(hc.pow_right n).left_comm, hs]
        simp only [mul_smul_comm, ih, smul_smul, pow_succ', mul_assoc]

/-- Multiplying the scalar quotient rule by the rescaled inverse separates the
logarithmic derivatives of the algebra element and the scalar. -/
theorem inv_smul_add_smul_mul_smul_ringInverse {K 𝔸 : Type*} [Field K] [Ring 𝔸] [Algebra K 𝔸]
    (p dp : K) (P dP : 𝔸) (hp : p ≠ 0) (hP : IsUnit P) :
    (p⁻¹ • dP + (-(p ^ 2)⁻¹ * dp) • P) * (p • Ring.inverse P) =
      dP * Ring.inverse P - (dp / p) • 1 := by
  have h : p * (-(p ^ 2)⁻¹ * dp) = -(dp / p) := by field_simp
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ hp,
    one_smul, Ring.mul_inverse_cancel _ hP, h, neg_smul, sub_eq_add_neg]

end TauCeti

/-- The module structure that `algebraMap R A` induces on an `R`-algebra `A` is the given one. -/
theorem RingHom.toModule_algebraMap (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    (algebraMap R A).toModule = Algebra.toModule :=
  Module.ext' _ _ fun r x ↦ (Algebra.smul_def r x).symm

/-- An `R`-linear map between `R`-algebras sends `(r - x) * y` to `r * f y - f (x * y)`, for a
scalar `r` acting through `algebraMap`; compare `LinearMap.map_algebraMap_mul`. -/
theorem LinearMap.map_algebraMap_sub_mul {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₗ[R] B) (r : R) (x y : A) :
    f ((algebraMap R A r - x) * y) = algebraMap R B r * f y - f (x * y) := by
  rw [sub_mul, map_sub, map_algebraMap_mul]
