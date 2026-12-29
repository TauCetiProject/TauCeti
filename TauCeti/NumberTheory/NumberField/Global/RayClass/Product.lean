/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import TauCeti.RingTheory.Ideal.Quotient.Coprime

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
* `Modulus.mul_infinitePart_subset_iff`: a set of real places contains those of a product exactly
  when it contains those of both factors.
* `Modulus.dvd_mul_right`, `Modulus.dvd_mul_left`, `Modulus.mul_dvd_mul`: a product is divisible
  by its factors, and is monotone in both of them.
* `Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right` cancels a common factor
  in divisibility of finite parts.
* `Modulus.one_mul`, `Modulus.mul_one`, `Modulus.mul_comm`, `Modulus.mul_assoc`: the trivial
  modulus is a unit for the product, which is commutative and associative.
* `Modulus.support_mul`, `Modulus.exponent_mul`: a product has the union of the supports and the
  sum of the exponents.
* `Modulus.ofIdeal_mul_ofIdeal`, `Modulus.spanNat_mul`: the product of purely finite moduli is
  the modulus of the product ideal.
* `span_singleton_mem_integralIdealsPrimeTo_mul_iff` tests a nonzero generator
  for coprimality with the product by checking that both residues are units.
* `Modulus.exists_forall_dvd`: finitely many moduli have a common multiple.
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

/-- A set of real places contains those of a product of moduli exactly when it contains those of
both factors. -/
theorem mul_infinitePart_subset_iff {m n : Modulus K}
    {s : Finset {w : InfinitePlace K // w.IsReal}} :
    (m * n).infinitePart ⊆ s ↔ m.infinitePart ⊆ s ∧ n.infinitePart ⊆ s := by
  rw [mul_infinitePart, Finset.union_subset_iff]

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

/-- A common nonzero factor cancels from divisibility of finite parts. -/
theorem finitePart_dvd_of_finitePart_mul_dvd_mul_right {m n f : Modulus K}
    (h : (m * f).finitePart ∣ (n * f).finitePart) : m.finitePart ∣ n.finitePart := by
  simpa only [mul_finitePart, mul_dvd_mul_iff_right f.finitePart_ne_zero] using h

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

/-- The finite support of a product of moduli is the union of the supports. -/
@[simp] theorem support_mul (m n : Modulus K) : (m * n).support = m.support ∪ n.support := by
  ext v
  rw [mem_support_iff, mul_finitePart, Finset.mem_union, mem_support_iff, mem_support_iff]
  exact v.prime.dvd_mul

/-- At every finite place, the exponent in a product of moduli is the sum of the two exponents. -/
@[simp] theorem exponent_mul (m n : Modulus K) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (m * n).exponent v = m.exponent v + n.exponent v := by
  rw [exponent_def, exponent_def, exponent_def, mul_finitePart, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr m.finitePart_ne_bot)
      (Associates.mk_ne_zero.mpr n.finitePart_ne_bot) v.associates_irreducible]

/-- The product of purely finite moduli is the purely finite modulus of the product ideal. -/
theorem ofIdeal_mul_ofIdeal {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ofIdeal I hI * ofIdeal J hJ =
      ofIdeal (I * J) (Ideal.mul_eq_bot.not.mpr (by simp [hI, hJ])) := by
  ext <;> simp

/-- **Finitely many moduli have a common multiple**, for instance their product. -/
theorem exists_forall_dvd {ι : Type*} [Finite ι] (𝔮 : ι → Modulus K) :
    ∃ 𝔫 : Modulus K, ∀ i, 𝔮 i ∣ 𝔫 := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ 𝔫 : Modulus K, ∀ i ∈ s, 𝔮 i ∣ 𝔫 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨one K, by simp⟩
  | insert a s _ ih =>
    obtain ⟨𝔫, h𝔫⟩ := ih
    refine ⟨𝔮 a * 𝔫, Finset.forall_mem_insert _ _ _ |>.mpr
      ⟨dvd_mul_right _ _, fun i hi ↦ dvd_trans (h𝔫 i hi) (dvd_mul_left _ _)⟩⟩

/-- The modulus `(a b)` is the product of the moduli `(a)` and `(b)`. -/
theorem spanNat_mul (a b : ℕ) [NeZero a] [NeZero b] :
    spanNat K (a * b) = spanNat K a * spanNat K b := by
  ext <;> simp [Ideal.span_singleton_mul_span_singleton]

end Modulus

/-- A nonzero principal ideal is prime to a product exactly when both residues are units. -/
theorem span_singleton_mem_integralIdealsPrimeTo_mul_iff {𝔮 𝔣 : Modulus K} {a : 𝓞 K} (ha : a ≠ 0) :
    Ideal.span {a} ∈ integralIdealsPrimeTo (𝔮 * 𝔣) ↔
      IsUnit (Ideal.Quotient.mk 𝔮.finitePart a) ∧ IsUnit (Ideal.Quotient.mk 𝔣.finitePart a) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
    ne_eq, Ideal.span_singleton_eq_bot, and_iff_right ha]
  simp only [Modulus.mul_finitePart, Ideal.Quotient.isUnit_mk_iff,
    ← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]

end TauCeti.GlobalNumberFields
