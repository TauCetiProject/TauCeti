/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Changing the exponent of power classes

For a commutative group `G` and `m ∣ n`, every `n`th power is an `m`th power, so the class of an
element modulo `n`th powers determines its class modulo `m`th powers. This file constructs the
resulting reduction `G ⧸ Gⁿ → G ⧸ Gᵐ` and describes how far the reductions to several exponents
determine a class. An element which is both an `m`th and an `n`th power is an `lcm(m, n)`th power,
so a class modulo `lcm(m, n)`th powers is determined by its reductions to `m` and `n`. If `m` and
`n` are coprime, the two reductions are also independent: this is the Chinese remainder theorem for
power classes.

## Main definitions

* `TauCeti.powerClassReduce`: the reduction `G ⧸ Gⁿ → G ⧸ Gᵐ` for `m ∣ n`. It is surjective,
  functorial in the exponent (`TauCeti.powerClassReduce_self`,
  `TauCeti.powerClassReduce_powerClassReduce`) and natural in `G`
  (`TauCeti.powerClassMap_powerClassReduce`), so it maps the kernel of a map of power classes
  into the kernel at the smaller exponent (`TauCeti.powerClassReduce_mem_ker_powerClassMap`).
* `TauCeti.powerClassMulEquivProd`: for coprime `m` and `n`, the isomorphism
  `G ⧸ Gᵐⁿ ≃ (G ⧸ Gᵐ) × (G ⧸ Gⁿ)` given by the two reductions.

## Main results

* `TauCeti.powerSubgroup_lcm`: `G ^ lcm(m, n) = Gᵐ ∩ Gⁿ`.
* `TauCeti.ker_powerClassReduce`, `TauCeti.powerClassReduce_eq_one_iff_exists_pow`: the kernel of
  the reduction consists of the `m`th powers in `G ⧸ Gⁿ`.
* `TauCeti.powerClassReduce_eq_and_powerClassReduce_eq_iff`: a class modulo `k`th powers, for
  `k = lcm(m, n)`, is determined by its reductions to `m` and `n`.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] {k m n : ℕ}

/-- If `m ∣ n`, every `n`th power is an `m`th power. -/
theorem powerSubgroup_le_powerSubgroup_of_dvd (h : m ∣ n) :
    powerSubgroup G n ≤ powerSubgroup G m := by
  simpa only [powerSubgroup_eq_range_powMonoidHom] using range_powMonoidHom_le_of_dvd h

/-- **An element is an `lcm(m, n)`th power exactly when it is an `m`th and an `n`th power**, in a
commutative group. -/
theorem powerSubgroup_lcm (m n : ℕ) :
    powerSubgroup G (m.lcm n) = powerSubgroup G m ⊓ powerSubgroup G n := by
  simp only [powerSubgroup_eq_range_powMonoidHom, range_powMonoidHom_inf_range_powMonoidHom]

variable {G}

/-- **Reduction of power classes** from the exponent `n` to a divisor `m`: the homomorphism
`G ⧸ Gⁿ → G ⧸ Gᵐ` sending the class of `g` to the class of `g`. -/
def powerClassReduce (h : m ∣ n) : powerClassQuotient G n →* powerClassQuotient G m :=
  QuotientGroup.mapOfLE (powerSubgroup_le_powerSubgroup_of_dvd G h)

/-- The reduction sends the class of `g` to the class of `g`. -/
@[simp]
theorem powerClassReduce_mk (h : m ∣ n) (g : G) :
    powerClassReduce h (QuotientGroup.mk g : powerClassQuotient G n) = QuotientGroup.mk g := by
  rw [powerClassReduce, QuotientGroup.mapOfLE_mk]

/-- The reduction is compatible with the quotient maps from `G`. -/
@[simp]
theorem powerClassReduce_comp_powerClassHom (h : m ∣ n) :
    (powerClassReduce h).comp (powerClassHom G n) = powerClassHom G m :=
  MonoidHom.ext fun g ↦ by simp

/-- Every class modulo `m`th powers is the reduction of a class modulo `n`th powers. -/
theorem powerClassReduce_surjective (h : m ∣ n) :
    Function.Surjective (powerClassReduce h : powerClassQuotient G n →* powerClassQuotient G m) :=
  QuotientGroup.mapOfLE_surjective _

/-- The kernel of the reduction from `n` to `m` is the subgroup of `m`th powers in `G ⧸ Gⁿ`. -/
@[simp]
theorem ker_powerClassReduce (h : m ∣ n) :
    (powerClassReduce h : powerClassQuotient G n →* powerClassQuotient G m).ker =
      powerSubgroup (powerClassQuotient G n) m := by
  rw [powerClassReduce, QuotientGroup.ker_mapOfLE, powerSubgroup_eq_range_powMonoidHom G m,
    powerSubgroup_eq_range_powMonoidHom _ m, MonoidHom.map_range,
    ← MonoidHom.range_comp_of_surjective _ _ (QuotientGroup.mk'_surjective (powerSubgroup G n))]
  exact congrArg _ (MonoidHom.ext fun g ↦ by simp)

/-- A class modulo `n`th powers reduces to the trivial class modulo `m`th powers exactly when it is
an `m`th power in `G ⧸ Gⁿ`. -/
theorem powerClassReduce_eq_one_iff_exists_pow (h : m ∣ n) {x : powerClassQuotient G n} :
    powerClassReduce h x = 1 ↔ ∃ y, y ^ m = x := by
  rw [← MonoidHom.mem_ker, ker_powerClassReduce, mem_powerSubgroup_iff]

/-- The reduction from `n` to `n` is the identity. -/
@[simp]
theorem powerClassReduce_self (h : n ∣ n) (x : powerClassQuotient G n) :
    powerClassReduce h x = x := by
  rw [powerClassReduce, QuotientGroup.mapOfLE_refl, MonoidHom.id_apply]

/-- Reducing from `n` to `m` and then to `k` is reducing from `n` to `k`. -/
@[simp]
theorem powerClassReduce_powerClassReduce (hkm : k ∣ m) (hmn : m ∣ n)
    (x : powerClassQuotient G n) :
    powerClassReduce hkm (powerClassReduce hmn x) = powerClassReduce (hkm.trans hmn) x := by
  simp only [powerClassReduce, ← MonoidHom.comp_apply, QuotientGroup.mapOfLE_comp]

/-- **Naturality of the reduction** in the group: it commutes with the maps of power classes induced
by a homomorphism. -/
@[simp]
theorem powerClassMap_powerClassReduce {H : Type*} [CommGroup H] (h : m ∣ n) (f : G →* H)
    (x : powerClassQuotient G n) :
    powerClassMap m f (powerClassReduce h x) = powerClassReduce h (powerClassMap n f x) := by
  induction x using QuotientGroup.induction_on with
  | H g => simp only [powerClassReduce_mk, powerClassMap_mk]

/-- The reduction maps the kernel of `powerClassMap n f` into the kernel of `powerClassMap m f`: a
class that becomes trivial modulo `n`th powers of `H` also does modulo `m`th powers. -/
theorem powerClassReduce_mem_ker_powerClassMap {H : Type*} [CommGroup H] (h : m ∣ n)
    {f : G →* H} {x : powerClassQuotient G n} (hx : x ∈ (powerClassMap n f).ker) :
    powerClassReduce h x ∈ (powerClassMap m f).ker := by
  rw [MonoidHom.mem_ker, powerClassMap_powerClassReduce, MonoidHom.mem_ker.1 hx, map_one]

/-- **Power classes modulo a least common multiple.** If `k` is the least common multiple of `m` and
`n`, two classes modulo `k`th powers are equal exactly when their reductions to `m` and to `n` are
equal. -/
theorem powerClassReduce_eq_and_powerClassReduce_eq_iff (hk : m.lcm n = k) (hm : m ∣ k)
    (hn : n ∣ k) {x y : powerClassQuotient G k} :
    powerClassReduce hm x = powerClassReduce hm y ∧ powerClassReduce hn x = powerClassReduce hn y ↔
      x = y := by
  subst hk
  refine ⟨?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      simp only [powerClassReduce_mk, QuotientGroup.eq, powerSubgroup_lcm, Subgroup.mem_inf]
      exact id

/-- For `m * u + n * v = 1`, the class of `a ^ (n * v) * b ^ (m * u)` modulo `m`th powers is the
class of `a`. -/
private theorem mk_zpow_mul_zpow_eq {u v : ℤ} (huv : m * u + n * v = 1) (a b : G) :
    (QuotientGroup.mk (a ^ (n * v) * b ^ (m * u)) : powerClassQuotient G m) =
      QuotientGroup.mk a := by
  have h (x : powerClassQuotient G m) : x ^ (m * u) = 1 := by
    rw [zpow_mul, zpow_natCast, powerClassQuotient_pow_eq_one, one_zpow]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, h, mul_one,
    ← mul_one (_ ^ _), ← h, mul_comm, ← zpow_add, huv, zpow_one]

/-- **The Chinese remainder theorem for power classes.** For coprime `m` and `n`, the reductions to
`m` and to `n` identify `G ⧸ Gᵐⁿ` with `(G ⧸ Gᵐ) × (G ⧸ Gⁿ)`. -/
noncomputable def powerClassMulEquivProd (h : m.Coprime n) :
    powerClassQuotient G (m * n) ≃* powerClassQuotient G m × powerClassQuotient G n :=
  .ofBijective ((powerClassReduce (Nat.dvd_mul_right m n)).prod
    (powerClassReduce (Nat.dvd_mul_left n m))) <| by
    refine ⟨fun x y hxy ↦ (powerClassReduce_eq_and_powerClassReduce_eq_iff h.lcm_eq_mul _ _).1
      (by simpa only [MonoidHom.prod_apply, Prod.mk.injEq] using hxy), fun ⟨x, y⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := powerClassHom_surjective G m x
    obtain ⟨b, rfl⟩ := powerClassHom_surjective G n y
    have huv : (m : ℤ) * m.gcdA n + n * m.gcdB n = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one]
    refine ⟨QuotientGroup.mk (a ^ (n * m.gcdB n) * b ^ (m * m.gcdA n)), Prod.ext ?_ ?_⟩
    · simpa using mk_zpow_mul_zpow_eq huv a b
    · rw [mul_comm (a ^ _)]
      simpa using mk_zpow_mul_zpow_eq (by rwa [add_comm]) b a

/-- The components of a class under the Chinese remainder theorem are its two reductions. -/
@[simp]
theorem powerClassMulEquivProd_apply (h : m.Coprime n) (x : powerClassQuotient G (m * n)) :
    powerClassMulEquivProd h x =
      (powerClassReduce (Nat.dvd_mul_right m n) x, powerClassReduce (Nat.dvd_mul_left n m) x) :=
  (rfl)

/-- The inverse of the Chinese remainder isomorphism, in terms of any `u` and `v` with
`m * u + n * v = 1`. -/
theorem powerClassMulEquivProd_symm_mk (h : m.Coprime n) {u v : ℤ} (huv : m * u + n * v = 1)
    (a b : G) :
    (powerClassMulEquivProd h).symm (QuotientGroup.mk a, QuotientGroup.mk b) =
      QuotientGroup.mk (a ^ (n * v) * b ^ (m * u)) := by
  rw [MulEquiv.symm_apply_eq, powerClassMulEquivProd_apply, powerClassReduce_mk,
    powerClassReduce_mk, mk_zpow_mul_zpow_eq huv, mul_comm,
    mk_zpow_mul_zpow_eq (by rwa [add_comm]) b a]

end TauCeti
