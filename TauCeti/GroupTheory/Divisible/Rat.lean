/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Rat.Defs
public import TauCeti.GroupTheory.Divisible.FactorialRoots

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Rat.NumDenDvd

/-!
# Homomorphisms from `ℚ` and compatible systems of roots

A homomorphism `r` from `(ℚ, +)` to a group `G` is determined by its values `y n = r (1 / n!)`,
which form a *compatible system of factorial roots*: `y (n + 1) ^ (n + 1) = y n` for every `n`.
Conversely every such sequence comes from a unique homomorphism, which sends `a / n!` to
`y n ^ a`. No commutativity is assumed: the terms of a compatible system are powers of one another,
so they commute.

Consequently, in an `ℕ`-rootable group every element `x` is `r (ofAdd 1)` for a homomorphism
`r : Multiplicative ℚ →* G`: choose the roots one after the other, starting from `x`
(`TauCeti.factorialRoots`).

## Main definitions

* `TauCeti.ofFactorialRoots y hy`: the homomorphism `Multiplicative ℚ →* G` sending `a / n!` to
  `y n ^ a`, for a compatible system `y` of factorial roots.
* `TauCeti.factorialRootsEquiv G`: compatible systems of factorial roots in `G` correspond to
  homomorphisms `Multiplicative ℚ →* G`.

## Main results

* `TauCeti.ofFactorialRoots_apply_inv_factorial`: `ofFactorialRoots y hy` sends `1 / n!` to
  `y n`; `MonoidHom.ext_rat_inv_factorial`: a homomorphism from `Multiplicative ℚ` is determined
  by its values at the `1 / n!`; `MonoidHom.comp_ofFactorialRoots`: naturality in the target.
* `TauCeti.exists_monoidHom_rat_apply_ofAdd_one`: in an `ℕ`-rootable group every element is the
  value at `ofAdd 1` of a homomorphism from `Multiplicative ℚ`.
* `TauCeti.forall_exists_monoidHom_rat_apply_ofAdd_one_iff`: this property characterises the
  groups in which every element has an `n`-th root for every `n ≠ 0`.
* `MonoidHom.apply_ofAdd_pow`, `MonoidHom.apply_inv_natCast_pow`,
  `TauCeti.pow_apply_inv_natCast_eq_one`, `TauCeti.exists_pow_eq_iff_apply_inv_natCast_eq_one`:
  powers of `χ (ofAdd q)` via rational scaling, `n`-th roots of unity from `χ (ofAdd 1) = 1`, and
  characterization of `n`-th powers of compatible systems in a commutative monoid.
* `MonoidHom.apply_inv_natCast_pow_div`: for `m ≠ 0` and `n ∣ m`,
  `χ (ofAdd (m : ℚ)⁻¹) ^ (m / n) = χ (ofAdd (n : ℚ)⁻¹)`.
* `TauCeti.nsmul_apply_inv_natCast_eq_zero`, `TauCeti.nsmul_apply_inv_pow_succ`: for
  `χ : ℚ →+ A` with `χ 1 = 0`, `n • χ (1 / n) = 0` and `ℓ • χ (1 / ℓ ^ (k + 1)) = χ (1 / ℓ ^ k)`.
-/

public section

open Multiplicative Nat

variable {M : Type*} [Monoid M] {G : Type*} [Group G]

namespace MonoidHom

/-- A homomorphism from `Multiplicative ℚ` to a monoid is determined by its values at the
`1 / n!`. -/
theorem ext_rat_inv_factorial {f g : Multiplicative ℚ →* M}
    (h : ∀ n : ℕ, f (ofAdd (n ! : ℚ)⁻¹) = g (ofAdd (n ! : ℚ)⁻¹)) : f = g := by
  -- The values are units, and in `Mˣ` integer powers are available.
  suffices f.toHomUnits = g.toHomUnits from
    DFunLike.ext _ _ fun x ↦ congrArg Units.val (DFunLike.congr_fun this x)
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨a, ha⟩ := Rat.exists_mul_factorial_eq_intCast x.toAdd le_rfl
  -- Write `x` as the `a`-th power of `1 / n!`, with `n` the denominator of `x`.
  have hx : x = ofAdd ((x.toAdd.den ! : ℚ)⁻¹) ^ a := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, ← ha,
      mul_inv_cancel_right₀ (by exact_mod_cast factorial_ne_zero _), ofAdd_toAdd]
  rw [hx, map_zpow, map_zpow]
  exact congrArg (· ^ a) (Units.ext (by simpa using h _))

/-- The terms `r (1 / n!)` of a homomorphism `r : Multiplicative ℚ →* M` form a compatible system
of factorial roots. -/
@[simp]
theorem apply_inv_factorial_succ_pow (f : Multiplicative ℚ →* M) (n : ℕ) :
    f (ofAdd ((n + 1)! : ℚ)⁻¹) ^ (n + 1) = f (ofAdd (n ! : ℚ)⁻¹) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  -- It remains to see `(n + 1) / (n + 1)! = 1 / n!` in `ℚ`.
  congr 2
  push_cast [factorial_succ]
  field_simp

/-- Raising the value of `f : Multiplicative ℚ →* M` at `ofAdd q` to the `n`-th power multiplies
the rational argument by `n`. -/
theorem apply_ofAdd_pow (f : Multiplicative ℚ →* M) (q : ℚ) (n : ℕ) :
    f (ofAdd q) ^ n = f (ofAdd ((n : ℚ) * q)) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

/-- For `n ≠ 0`, the `n`-th power of `f (ofAdd (n : ℚ)⁻¹)` is `f (ofAdd 1)`. -/
theorem apply_inv_natCast_pow (f : Multiplicative ℚ →* M) {n : ℕ} (hn : n ≠ 0) :
    f (ofAdd (n : ℚ)⁻¹) ^ n = f (ofAdd 1) := by
  rw [apply_ofAdd_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]

/-- The values `f (ofAdd (n : ℚ)⁻¹)` are compatible along the power maps: for `m ≠ 0` and
`n ∣ m`, `f (ofAdd (m : ℚ)⁻¹) ^ (m / n) = f (ofAdd (n : ℚ)⁻¹)`. -/
theorem apply_inv_natCast_pow_div (f : Multiplicative ℚ →* M) {m n : ℕ} (hm : m ≠ 0)
    (h : n ∣ m) : f (ofAdd (m : ℚ)⁻¹) ^ (m / n) = f (ofAdd (n : ℚ)⁻¹) := by
  rw [apply_ofAdd_pow, ← div_eq_mul_inv, Nat.cast_div_charZero h,
    div_div_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]

end MonoidHom

namespace TauCeti

open MonoidHom

section FactorialRoots

variable (y : ℕ → G) (hy : ∀ n, y (n + 1) ^ (n + 1) = y n)

include hy in
/-- Two descriptions `q = a / n! = b / m!` of the same rational number give the same power. -/
private theorem zpow_eq_zpow_of_mul_factorial_eq {q : ℚ} {n m : ℕ} {a b : ℤ}
    (ha : q * n ! = a) (hb : q * m ! = b) : y n ^ a = y m ^ b := by
  wlog hnm : n ≤ m generalizing n m a b
  · exact (this hb ha (le_of_not_ge hnm)).symm
  have hab : ((m ! / n ! : ℕ) : ℤ) * a = b := by
    have h0 : (n ! : ℚ) ≠ 0 := by exact_mod_cast factorial_ne_zero n
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (factorial_dvd_factorial hnm) h0, ← ha,
      ← hb]
    field_simp
  rw [← pow_factorial_div_factorial_eq hy hnm, ← zpow_natCast, ← zpow_mul, hab]

/-- The homomorphism `Multiplicative ℚ →* G` attached to a compatible system `y` of factorial
roots, `y (n + 1) ^ (n + 1) = y n`: it sends `a / n!` to `y n ^ a`
(`TauCeti.ofFactorialRoots_apply_of_mul_factorial_eq`). -/
noncomputable def ofFactorialRoots : Multiplicative ℚ →* G where
  toFun x := y x.toAdd.den ^ (Rat.exists_mul_factorial_eq_intCast x.toAdd le_rfl).choose
  map_one' := by
    rw [zpow_eq_zpow_of_mul_factorial_eq y hy
      (Rat.exists_mul_factorial_eq_intCast _ le_rfl).choose_spec (m := 0) (b := 0) (by simp),
      zpow_zero]
  map_mul' x z := by
    obtain ⟨a, ha⟩ := Rat.exists_mul_factorial_eq_intCast x.toAdd (le_add_right le_rfl :
      x.toAdd.den ≤ x.toAdd.den + z.toAdd.den)
    obtain ⟨b, hb⟩ := Rat.exists_mul_factorial_eq_intCast z.toAdd (le_add_left le_rfl :
      z.toAdd.den ≤ x.toAdd.den + z.toAdd.den)
    have hab : (x * z).toAdd * (x.toAdd.den + z.toAdd.den)! = ((a + b : ℤ) : ℚ) := by
      rw [toAdd_mul, add_mul, ha, hb, Int.cast_add]
    have key {q : ℚ} {n : ℕ} {c : ℤ} (h : q * n ! = c) :=
      zpow_eq_zpow_of_mul_factorial_eq y hy
        (Rat.exists_mul_factorial_eq_intCast q le_rfl).choose_spec h
    rw [key hab, key ha, key hb, zpow_add]

/-- `ofFactorialRoots y hy` sends `q = a / n!` to `y n ^ a`. -/
theorem ofFactorialRoots_apply_of_mul_factorial_eq {q : ℚ} {n : ℕ} {a : ℤ} (h : q * n ! = a) :
    ofFactorialRoots y hy (ofAdd q) = y n ^ a :=
  zpow_eq_zpow_of_mul_factorial_eq y hy
    (Rat.exists_mul_factorial_eq_intCast q le_rfl).choose_spec h

/-- `ofFactorialRoots y hy` sends `1 / n!` to `y n`. -/
@[simp]
theorem ofFactorialRoots_apply_inv_factorial (n : ℕ) :
    ofFactorialRoots y hy (ofAdd (n ! : ℚ)⁻¹) = y n := by
  rw [ofFactorialRoots_apply_of_mul_factorial_eq y hy (n := n) (a := 1)
    (by rw [Int.cast_one, inv_mul_cancel₀ (by exact_mod_cast factorial_ne_zero n)]), zpow_one]

/-- `ofFactorialRoots y hy` sends `ofAdd 1` to `y 0`. -/
@[simp]
theorem ofFactorialRoots_apply_ofAdd_one : ofFactorialRoots y hy (ofAdd 1) = y 0 := by
  simpa using ofFactorialRoots_apply_inv_factorial y hy 0

end FactorialRoots

/-- In a commutative group, `ofFactorialRoots` sends the pointwise product of two compatible
systems to the product of their homomorphisms. -/
@[simp]
theorem ofFactorialRoots_mul {A : Type*} [CommGroup A] (y z : ℕ → A)
    (hy : ∀ n, y (n + 1) ^ (n + 1) = y n) (hz : ∀ n, z (n + 1) ^ (n + 1) = z n) :
    ofFactorialRoots (y * z) (fun n ↦ by rw [Pi.mul_apply, Pi.mul_apply, mul_pow, hy, hz]) =
      ofFactorialRoots y hy * ofFactorialRoots z hz :=
  ext_rat_inv_factorial fun n ↦ by simp

end TauCeti

namespace MonoidHom

open TauCeti

/-- Postcomposing `ofFactorialRoots y hy` with a homomorphism `k` gives the homomorphism of the
compatible system `n ↦ k (y n)`. -/
@[simp]
theorem comp_ofFactorialRoots {H : Type*} [Group H] (k : G →* H) (y : ℕ → G)
    (hy : ∀ n, y (n + 1) ^ (n + 1) = y n) :
    k.comp (ofFactorialRoots y hy) =
      ofFactorialRoots (fun n ↦ k (y n)) (fun n ↦ by rw [← map_pow, hy]) :=
  ext_rat_inv_factorial fun n ↦ by simp

end MonoidHom

namespace TauCeti

open MonoidHom

variable (G) in
/-- Compatible systems of factorial roots `y (n + 1) ^ (n + 1) = y n` in a group `G` correspond to
homomorphisms `Multiplicative ℚ →* G`: the system `y` gives `ofFactorialRoots y`, and a
homomorphism `r` gives `n ↦ r (1 / n!)`. -/
noncomputable def factorialRootsEquiv :
    {y : ℕ → G // ∀ n, y (n + 1) ^ (n + 1) = y n} ≃ (Multiplicative ℚ →* G) where
  toFun y := ofFactorialRoots y.val y.property
  invFun f := ⟨fun n ↦ f (ofAdd (n ! : ℚ)⁻¹), apply_inv_factorial_succ_pow f⟩
  left_inv y := Subtype.ext <| funext <| ofFactorialRoots_apply_inv_factorial y.val y.property
  right_inv _ := ext_rat_inv_factorial fun n ↦ ofFactorialRoots_apply_inv_factorial _ _ n

@[simp]
theorem factorialRootsEquiv_apply (y : {y : ℕ → G // ∀ n, y (n + 1) ^ (n + 1) = y n}) :
    factorialRootsEquiv G y = ofFactorialRoots y.val y.property :=
  (rfl)

@[simp]
theorem factorialRootsEquiv_symm_apply_val (f : Multiplicative ℚ →* G) (n : ℕ) :
    ((factorialRootsEquiv G).symm f).val n = f (ofAdd (n ! : ℚ)⁻¹) :=
  (rfl)

/-- In an `ℕ`-rootable group every element `x` is the value at `ofAdd 1` of a homomorphism
`Multiplicative ℚ →* G`, namely `TauCeti.ofFactorialRoots` of `factorialRoots x`. -/
theorem exists_monoidHom_rat_apply_ofAdd_one [IsRootableBy G ℕ] (x : G) :
    ∃ r : Multiplicative ℚ →* G, r (ofAdd 1) = x :=
  ⟨ofFactorialRoots (factorialRoots x) (factorialRoots_succ_pow x), by simp⟩

/-- Every element of a group `G` is the value at `ofAdd 1` of a homomorphism
`Multiplicative ℚ →* G` if and only if every element of `G` has an `n`-th root for every
`n ≠ 0`. -/
theorem forall_exists_monoidHom_rat_apply_ofAdd_one_iff :
    (∀ x : G, ∃ r : Multiplicative ℚ →* G, r (ofAdd 1) = x) ↔
      ∀ n : ℕ, n ≠ 0 → Function.Surjective fun z : G ↦ z ^ n := by
  refine ⟨fun h n hn x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := h x
    refine ⟨r (ofAdd (n : ℚ)⁻¹), ?_⟩
    dsimp only
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hn)]
  · have := (isRootableBy_iff_pow_surjective G ℕ).2 fun hn ↦ h _ hn
    exact exists_monoidHom_rat_apply_ofAdd_one

/-- If `χ (ofAdd 1) = 1`, then `χ (ofAdd (n : ℚ)⁻¹)` is an `n`-th root of unity. -/
theorem pow_apply_inv_natCast_eq_one {χ : Multiplicative ℚ →* M}
    (h1 : χ (ofAdd 1) = 1) (n : ℕ) : χ (ofAdd (n : ℚ)⁻¹) ^ n = 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [χ.apply_inv_natCast_pow hn, h1]

/-- If `χ 1 = 0` for `χ : ℚ →+ A`, then `χ (n : ℚ)⁻¹` is `n`-torsion: the additive form of
`TauCeti.pow_apply_inv_natCast_eq_one`. -/
theorem nsmul_apply_inv_natCast_eq_zero {A : Type*} [AddMonoid A] {χ : ℚ →+ A}
    (h1 : χ 1 = 0) (n : ℕ) : n • χ (n : ℚ)⁻¹ = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), h1]

/-- If `χ 1 = 0` for `χ : ℚ →+ A`, then `ℓ • χ (1 / ℓ ^ (k + 1)) = χ (1 / ℓ ^ k)` for every
`ℓ k : ℕ`. -/
theorem nsmul_apply_inv_pow_succ {A : Type*} [AddMonoid A] {χ : ℚ →+ A} (h1 : χ 1 = 0)
    (ℓ k : ℕ) : ℓ • χ ((ℓ : ℚ) ^ (k + 1))⁻¹ = χ ((ℓ : ℚ) ^ k)⁻¹ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · -- For `ℓ = 0` the left side is `0`, and the right side is `χ 1` or `χ 0`.
    rcases k with _ | k
    · simpa using h1.symm
    · simp
  · rw [← map_nsmul, nsmul_eq_mul, pow_succ, mul_inv, mul_left_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ), mul_one]

/-- In a commutative monoid `M`, `χ : Multiplicative ℚ →* M` is an `n`-th power of a compatible
system (`τ (ofAdd 1) = 1`, `n ≠ 0`) iff `χ (ofAdd (n : ℚ)⁻¹) = 1`. -/
theorem exists_pow_eq_iff_apply_inv_natCast_eq_one {M : Type*} [CommMonoid M]
    {χ : Multiplicative ℚ →* M} {n : ℕ} (hn : n ≠ 0) :
    (∃ τ : Multiplicative ℚ →* M, τ (ofAdd 1) = 1 ∧ τ ^ n = χ) ↔
      χ (ofAdd (n : ℚ)⁻¹) = 1 := by
  refine ⟨fun ⟨τ, hτ1, hτ⟩ ↦ ?_, fun hinv ↦
    ⟨χ.comp (AddMonoidHom.mulRight (n : ℚ)⁻¹).toMultiplicative, ?_, MonoidHom.ext fun q ↦ ?_⟩⟩
  · simpa [← hτ, MonoidHom.pow_apply] using pow_apply_inv_natCast_eq_one hτ1 n
  · simpa using hinv
  · have hq : (n : ℚ) * (q.toAdd * (n : ℚ)⁻¹) = q.toAdd := by
      rw [mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), mul_one]
    simp [MonoidHom.pow_apply, χ.apply_ofAdd_pow, hq]

end TauCeti
