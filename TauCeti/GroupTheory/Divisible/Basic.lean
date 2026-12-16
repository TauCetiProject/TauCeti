/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Divisible

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.GroupTheory.Divisible.FactorialRoots

/-!
# Divisible subgroups and compatible root families

`AddSubgroup.IsDivisible` expresses divisibility of a subgroup without choosing division
operations.

An `ℕ`-rootable monoid `G` becomes an `ℕ`-divisible additive monoid under `Additive G`:
`Additive.instDivisibleByNat` transfers `RootableBy G ℕ` to `DivisibleBy (Additive G) ℕ`.
Conversely, `Multiplicative.instRootableByNat` makes `Multiplicative A` `ℕ`-rootable for an
`ℕ`-divisible additive monoid `A`.

In an `ℕ`-rootable monoid `G`, the successive roots `TauCeti.factorialRoots` of `x` yield a
compatible family `y : ℕ+ → G` with `y 1 = x` and `y (n * d) ^ d = y n` for all `n d : ℕ+`.
Passing to `Multiplicative` gives the additive counterpart for `ℕ`-divisible additive monoids, and
handling zero separately extends this to groups with zero `M₀` whose unit group `M₀ˣ`
is `ℕ`-rootable. For a `ℤ`-divisible additive commutative group `A` and an element
`d` of an additive commutative group `L` with no nonzero integer multiple in an additive subgroup
`S`, Baer's criterion extends `1 ↦ c` along `ℤ ↪ L ⧸ S` to an additive homomorphism `L →+ A`
vanishing on `S` and sending `d` to `c`.

## Main definitions

* `AddSubgroup.IsDivisible`: a subgroup in which multiplication by every `n ≠ 0` is surjective.
* `Additive.instDivisibleByNat`: transfers `RootableBy G ℕ` on a monoid `G` to
  `DivisibleBy (Additive G) ℕ`.
* `Multiplicative.instRootableByNat`: transfers `DivisibleBy A ℕ` on an additive monoid `A` to
  `RootableBy (Multiplicative A) ℕ`.

## Main results

* `AddSubgroup.exists_addMonoidHom_eq_zero_and_apply_eq`,
  `TauCeti.exists_addMonoidHom_apply_eq_zero_and_apply_eq`: additive homomorphisms `L →+ A` into a
  `ℤ`-divisible group vanishing on a subgroup `S` (or on `a`) and taking a prescribed value at an
  element `d` with no nonzero integer multiple in `S` (or in `ℤ • a`).
* `TauCeti.exists_apply_one_eq_and_forall_nsmul_eq`: compatible `ℕ+`-indexed multiples in an
  `ℕ`-divisible additive monoid.
* `TauCeti.exists_apply_one_eq_and_forall_pow_eq`: compatible `ℕ+`-indexed roots in an `ℕ`-rootable
  monoid.
* `TauCeti.exists_apply_one_eq_and_forall_pow_eq_of_rootableBy_units`: compatible `ℕ+`-indexed roots
  in a group with zero whose unit group is `ℕ`-rootable.
* `TauCeti.exists_mem_pow_eq_of_forall_prime`: in a monoid, if every element of a set has an
  `r`-th root in the set for every prime `r`, then it has an `m`-th root in the set for every
  `m > 0`.
-/

public section

open Function

namespace AddSubgroup

section AddGroup

variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- An additive subgroup `D` is **divisible** if every element of `D` is an `n`-fold multiple of
an element of `D` for every `n ≠ 0`. -/
def IsDivisible (D : AddSubgroup A) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x ∈ D, ∃ y ∈ D, n • y = x

theorem isDivisible_def {D : AddSubgroup A} :
    D.IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → ∀ x ∈ D, ∃ y ∈ D, n • y = x :=
  Iff.rfl

/-- A subgroup is divisible exactly when multiplication by every `n ≠ 0` is surjective on it. -/
theorem isDivisible_iff_surjective_nsmul {D : AddSubgroup A} :
    D.IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun y : D ↦ n • y := by
  refine ⟨fun hD n hn x ↦ ?_, fun hD n hn x hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hD n hn x x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · obtain ⟨y, hy⟩ := hD n hn ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- A subgroup is divisible exactly when it carries a Mathlib `DivisibleBy _ ℕ` structure. -/
theorem isDivisible_iff_nonempty_divisibleBy {D : AddSubgroup A} :
    D.IsDivisible ↔ Nonempty (DivisibleBy D ℕ) := by
  rw [isDivisible_iff_surjective_nsmul]
  exact ⟨fun h ↦ ⟨divisibleByOfSMulRightSurj D ℕ fun hn ↦ h _ hn⟩,
    fun ⟨_⟩ _ hn ↦ DivisibleBy.surjective_smul D ℕ hn⟩

/-- The whole group is divisible exactly when multiplication by every `n ≠ 0` is surjective. -/
theorem isDivisible_top_iff :
    (⊤ : AddSubgroup A).IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun x : A ↦ n • x :=
  ⟨fun h n hn x ↦ (h n hn x trivial).imp fun _ hy ↦ hy.2,
    fun h n hn x _ ↦ (h n hn x).imp fun _ hy ↦ ⟨trivial, hy⟩⟩

@[simp]
theorem isDivisible_bot : (⊥ : AddSubgroup A).IsDivisible := fun _ _ x hx ↦
  ⟨0, zero_mem _, by rw [(mem_bot).1 hx, smul_zero]⟩

namespace IsDivisible

/-- The image of a divisible subgroup under an additive homomorphism is divisible. -/
theorem map {D : AddSubgroup A} (hD : D.IsDivisible) (f : A →+ B) : (D.map f).IsDivisible := by
  rintro n hn _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hD n hn x hx
  exact ⟨f y, mem_map_of_mem f hy, (map_nsmul f n y).symm⟩

end IsDivisible

end AddGroup

end AddSubgroup

namespace Additive

/-- An `ℕ`-rootable monoid becomes `ℕ`-divisible when viewed additively via `Additive`. -/
instance instDivisibleByNat {G : Type*} [Monoid G] [RootableBy G ℕ] :
    DivisibleBy (Additive G) ℕ where
  div a n := Additive.ofMul (RootableBy.root a.toMul n)
  div_zero a := congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
  div_cancel a hn := congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn)

end Additive

namespace Multiplicative

/-- An `ℕ`-divisible additive monoid becomes `ℕ`-rootable when viewed multiplicatively via
`Multiplicative`: the `n`-th root of `ofAdd a` is `ofAdd (a / n)`. -/
instance instRootableByNat {A : Type*} [AddMonoid A] [DivisibleBy A ℕ] :
    RootableBy (Multiplicative A) ℕ where
  root a n := ofAdd (DivisibleBy.div a.toAdd n)
  root_zero a := congrArg ofAdd (DivisibleBy.div_zero a.toAdd)
  root_cancel a hn := congrArg ofAdd (DivisibleBy.div_cancel a.toAdd hn)

end Multiplicative

namespace AddSubgroup

/-- If no nonzero integer multiple of `d` lies in the additive subgroup `S`, then any element `c`
of a `ℤ`-divisible additive commutative group `A` is the value at `d` of an additive homomorphism
`L →+ A` vanishing on `S` (constructed via Baer's criterion on `L ⧸ S`). -/
theorem exists_addMonoidHom_eq_zero_and_apply_eq {L A : Type*} [AddCommGroup L] [AddCommGroup A]
    [DivisibleBy A ℤ] (S : AddSubgroup L) {d : L} (hd : ∀ n : ℤ, n ≠ 0 → n • d ∉ S) (c : A) :
    ∃ w : L →+ A, (∀ s ∈ S, w s = 0) ∧ w d = c := by
  let π : L →+ L ⧸ S := QuotientAddGroup.mk' S
  let f : ℤ →+ L ⧸ S := zmultiplesHom (L ⧸ S) (π d)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun n hn ↦
    by_contra fun hn0 ↦ hd n hn0 <| (QuotientAddGroup.eq_zero_iff (n • d)).mp <| by
      simpa [f, π, map_zsmul] using hn
  obtain ⟨φ, hφ⟩ :=
    (Module.Baer.of_divisible A).extension_property_addMonoidHom f hf (zmultiplesHom A c)
  refine ⟨φ.comp π, fun s hs ↦ ?_, ?_⟩
  · simp [π, (QuotientAddGroup.eq_zero_iff s).mpr hs]
  · simpa [f, π] using DFunLike.congr_fun hφ 1

end AddSubgroup

namespace TauCeti

/-- If every element of a set `S` in a monoid has an `r`-th root in `S` for every prime `r`, then
every element of `S` has an `m`-th root in `S` for every `m > 0`. -/
@[to_additive /-- If every element of a set `S` in an additive monoid is `r` times an element of
`S` for every prime `r`, then every element of `S` is `m` times an element of `S` for every
`m > 0`. -/]
theorem exists_mem_pow_eq_of_forall_prime {G : Type*} [Monoid G] {S : Set G}
    (hS : ∀ r : ℕ, r.Prime → ∀ x ∈ S, ∃ y ∈ S, y ^ r = x) {m : ℕ} (hm : 0 < m) :
    ∀ x ∈ S, ∃ y ∈ S, y ^ m = x := by
  induction m using Nat.recOnMul with
  | zero => exact absurd hm (lt_irrefl 0)
  | one => exact fun x hx ↦ ⟨x, hx, pow_one x⟩
  | prime r hr => exact hS r hr
  | mul a b ha hb =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hb (Nat.pos_of_mul_pos_left hm) x hx
    obtain ⟨z, hz, rfl⟩ := ha (Nat.pos_of_mul_pos_right hm) y hy
    exact ⟨z, hz, pow_mul z a b⟩

/-- If no nonzero integer multiple of `d` lies in `ℤ • a`, then any element `c` of a `ℤ`-divisible
additive commutative group `A` is the value at `d` of an additive homomorphism `L →+ A` sending `a`
to `0`. -/
theorem exists_addMonoidHom_apply_eq_zero_and_apply_eq {L A : Type*} [AddCommGroup L]
    [AddCommGroup A] [DivisibleBy A ℤ] {a d : L}
    (hd : ∀ (n k : ℤ), n ≠ 0 → n • d ≠ k • a) (c : A) :
    ∃ w : L →+ A, w a = 0 ∧ w d = c := by
  obtain ⟨w, hwS, hwd⟩ := (AddSubgroup.zmultiples a).exists_addMonoidHom_eq_zero_and_apply_eq
    (fun n hn hmem ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      exact hd n k hn hk.symm) c
  exact ⟨w, hwS a (AddSubgroup.mem_zmultiples a), hwd⟩

/-- Every element of an `ℕ`-rootable monoid admits a compatible `ℕ+`-indexed family of
roots: `y 1 = x` and `y (n * d) ^ (d : ℕ) = y n` for all `n d : ℕ+`. -/
theorem exists_apply_one_eq_and_forall_pow_eq {G : Type*} [Monoid G] [RootableBy G ℕ] (x : G) :
    ∃ y : ℕ+ → G, y 1 = x ∧ ∀ n d : ℕ+, y (n * d) ^ (d : ℕ) = y n := by
  -- `y n = z n ^ (n! / n)` for the factorial roots `z` of `x`: an `n`-th root of `z 0 = x`.
  refine ⟨fun n ↦ factorialRoots x n ^ (Nat.factorial n / n),
    by simpa using factorialRoots_succ_pow x 0, fun n d ↦ ?_⟩
  have hle : (n : ℕ) ≤ n * d := Nat.le_mul_of_pos_right _ d.pos
  have hN : (n : ℕ) * d ∣ Nat.factorial (n * d) :=
    Nat.dvd_factorial (Nat.mul_pos n.pos d.pos) le_rfl
  -- Both sides are `z (n * d) ^ ((n * d)! / n)`: the two exponents agree.
  have hexp : Nat.factorial ((n : ℕ) * d) / ((n : ℕ) * d) * d =
      Nat.factorial ((n : ℕ) * d) / Nat.factorial n * (Nat.factorial n / n) := by
    rw [Nat.div_mul_div (Nat.factorial_dvd_factorial hle) (Nat.dvd_factorial n.pos le_rfl),
      ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd hN)]
  -- Unfold the `fun n ↦ …` applications of the family.
  beta_reduce
  rw [PNat.mul_coe, ← pow_factorial_div_factorial_eq (factorialRoots_succ_pow x) hle, ← pow_mul,
    ← pow_mul, hexp]

/-- Every element of an `ℕ`-divisible additive monoid admits a compatible `ℕ+`-indexed
family of divisions: `y 1 = x` and `d • y (n * d) = y n` for all `n d : ℕ+`. -/
theorem exists_apply_one_eq_and_forall_nsmul_eq {A : Type*} [AddMonoid A] [DivisibleBy A ℕ]
    (x : A) :
    ∃ y : ℕ+ → A, y 1 = x ∧ ∀ n d : ℕ+, (d : ℕ) • y (n * d) = y n := by
  -- `Multiplicative A` is `ℕ`-rootable; apply `exists_apply_one_eq_and_forall_pow_eq` there.
  obtain ⟨y, hy1, hyd⟩ := exists_apply_one_eq_and_forall_pow_eq (Multiplicative.ofAdd x)
  exact ⟨fun n ↦ (y n).toAdd, congrArg Multiplicative.toAdd hy1,
    fun n d ↦ by simpa only [toAdd_pow] using congrArg Multiplicative.toAdd (hyd n d)⟩

/-- Every element of a group with zero whose unit group is `ℕ`-rootable admits a compatible
`ℕ+`-indexed family of roots: `y 1 = x` and `y (n * d) ^ (d : ℕ) = y n` for all `n d : ℕ+`. -/
theorem exists_apply_one_eq_and_forall_pow_eq_of_rootableBy_units {M₀ : Type*}
    [GroupWithZero M₀] [RootableBy M₀ˣ ℕ] (x : M₀) :
    ∃ y : ℕ+ → M₀, y 1 = x ∧ ∀ n d : ℕ+, y (n * d) ^ (d : ℕ) = y n := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, rfl, fun _ d ↦ zero_pow d.ne_zero⟩
  obtain ⟨y, hy1, hyd⟩ := exists_apply_one_eq_and_forall_pow_eq (Units.mk0 x hx)
  exact ⟨fun n ↦ (y n : M₀), by simpa using congrArg Units.val hy1,
    fun n d ↦ by simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val (hyd n d)⟩

end TauCeti
