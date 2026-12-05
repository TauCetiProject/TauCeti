/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

/-!
# Products of moduli

The product of two moduli of a number field multiplies their finite parts and takes the union of
their infinite parts. Unlike the least common multiple `Modulus.lcm`, it raises the exponent of a
prime dividing both finite parts to the sum of the two exponents. This is the operation behind
moduli such as `pⁿ 𝔣`, whose ray class fields form the towers `K(p^∞ 𝔣) = ⋃ₙ K(pⁿ 𝔣)` of
Iwasawa theory.

## Main definitions

* The `Mul (Modulus K)` instance: the product of two moduli.

## Main results

* `Modulus.mul_finitePart`, `Modulus.mul_infinitePart`: the components of a product.
* `Modulus.dvd_mul_right`, `Modulus.dvd_mul_left`, `Modulus.mul_dvd_mul`: a product is divisible
  by its factors, and is monotone in both of them.
* `Modulus.one_mul`, `Modulus.mul_one`, `Modulus.mul_comm`, `Modulus.mul_assoc`: the trivial
  modulus is a unit for the product, which is commutative and associative.
-/

public section

open NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

-- Real places carry no decidable equality, so the `Finset` unions below are formed classically.
attribute [local instance] Classical.decEq

namespace Modulus

/-- The **product of two moduli**: its finite part is the product of the two finite ideals and its
infinite part contains every real place occurring in either modulus. -/
noncomputable instance : Mul (Modulus K) where
  mul m n :=
    { finitePart := m.finitePart * n.finitePart
      finitePart_ne_bot := by
        simpa only [← Ideal.zero_eq_bot] using mul_ne_zero m.finitePart_ne_zero n.finitePart_ne_zero
      infinitePart := m.infinitePart ∪ n.infinitePart }

@[simp] theorem mul_finitePart (m n : Modulus K) :
    (m * n).finitePart = m.finitePart * n.finitePart :=
  (rfl)

@[simp] theorem mul_infinitePart (m n : Modulus K) :
    (m * n).infinitePart = m.infinitePart ∪ n.infinitePart :=
  (rfl)

/-- A product of moduli is divisible by its left factor. -/
theorem dvd_mul_right (m n : Modulus K) : m ∣ m * n :=
  dvd_iff.mpr ⟨by simp, by simp⟩

/-- A product of moduli is divisible by its right factor. -/
theorem dvd_mul_left (m n : Modulus K) : m ∣ n * m :=
  dvd_iff.mpr ⟨by simp, by simp⟩

/-- The product of moduli is monotone for divisibility in both factors. -/
theorem mul_dvd_mul {m m' n n' : Modulus K} (hm : m ∣ m') (hn : n ∣ n') : m * n ∣ m' * n' :=
  dvd_iff.mpr ⟨by simpa using _root_.mul_dvd_mul (dvd_iff.mp hm).1 (dvd_iff.mp hn).1,
    by simpa using Finset.union_subset_union (dvd_iff.mp hm).2 (dvd_iff.mp hn).2⟩

/-- The trivial modulus is a left unit for the product. -/
@[simp] theorem one_mul (m : Modulus K) : one K * m = m := by
  ext <;> simp

/-- The trivial modulus is a right unit for the product. -/
@[simp] theorem mul_one (m : Modulus K) : m * one K = m := by
  ext <;> simp

/-- The product of moduli is commutative. -/
theorem mul_comm (m n : Modulus K) : m * n = n * m := by
  ext <;> simp [_root_.mul_comm, Finset.union_comm]

/-- The product of moduli is associative. -/
theorem mul_assoc (m n p : Modulus K) : m * n * p = m * (n * p) := by
  ext <;> simp [_root_.mul_assoc, Finset.union_assoc]

end Modulus

end TauCeti.GlobalNumberFields
