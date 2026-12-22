/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara

/-!
# Kashiwara's generators and the raising and lowering strings

The automorphism `Φ = kashiwaraEquiv D q` of the quantized enveloping algebra takes `Eᵢ`, `Fᵢ`,
`K_y` to `Kᵢ⁻¹ Eᵢ`, `Fᵢ Kᵢ`, `K_y`. It multiplies a product of generators `Eᵢ` by a power of `q` and
a torus element, and both depend only on the degree of the product. So it does the same to the
raising string `adStringE D q i j r`, all of whose terms have degree `αⱼ + r αᵢ`:

`Φ(xᵣ) = qᵢ^(r(aᵢⱼ + r - 1)) K_(-(dⱼhⱼ + r dᵢhᵢ)) xᵣ`.

For the lowering string `yᵣ` the torus element is on the right and the exponent has the opposite
sign. There is no hypothesis on `q`, on `i` and `j`, or on `r`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_mul_eq_smul_k_neg_mul`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_mul_eq_smul_mul_k`: products of homogeneous
  elements that `Φ` multiplies by a scalar and a torus element.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_adStringE`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_adStringF`: the strings.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation:max "E^(" n ")" i:max =>
  quantumDividedPower (q ^ CartanDatum.symmetrizer D i) (e D q i) n
local notation:max "F^(" n ")" i:max =>
  quantumDividedPower (q ^ CartanDatum.symmetrizer D i) (f D q i) n

/-! ### Products -/

/-- Let `Φ = kashiwaraEquiv D q`. If `Φ x = s K_(-y) x` and `Φ x' = s' K_(-y') x'`, and `x` has
degree `c`, then `Φ (x x') = s s' q^⟨c, y'⟩ K_(-(y + y')) x x'`. -/
theorem kashiwaraEquiv_mul_eq_smul_k_neg_mul {c : ι →₀ ℤ} {x x' : QuantizedEnvelopingAlgebra D q}
    {y y' : Y} {s s' : K} (hx : x ∈ gradedPiece D q c)
    (h : kashiwaraEquiv D q x = s • (k D q (-y) * x))
    (h' : kashiwaraEquiv D q x' = s' • (k D q (-y') * x')) :
    kashiwaraEquiv D q (x * x') =
      (s * s' * q ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y') •
        (k D q (-(y + y')) * (x * x')) := by
  have hc : k D q (-y) * x * (k D q (-y') * x') = k D q (-y) * (x * k D q (-y')) * x' := by
    simp only [mul_assoc]
  rw [map_mul, h, h', smul_mul_smul_comm, hc, mul_k_of_mem_gradedPiece (-y') hx, map_neg, neg_neg,
    neg_add, ← k_mul_k]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]

/-- Let `Φ = kashiwaraEquiv D q`. If `Φ x = s x K_y` and `Φ x' = s' x' K_(y')`, and `x'` has
degree `c`, then `Φ (x x') = s s' q^⟨c, y⟩ x x' K_(y + y')`. -/
theorem kashiwaraEquiv_mul_eq_smul_mul_k {c : ι →₀ ℤ} {x x' : QuantizedEnvelopingAlgebra D q}
    {y y' : Y} {s s' : K} (hx' : x' ∈ gradedPiece D q c)
    (h : kashiwaraEquiv D q x = s • (x * k D q y))
    (h' : kashiwaraEquiv D q x' = s' • (x' * k D q y')) :
    kashiwaraEquiv D q (x * x') =
      (s * s' * q ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y) •
        (x * x' * k D q (y + y')) := by
  have hc : x * k D q y * (x' * k D q y') = x * (k D q y * x') * k D q y' := by
    simp only [mul_assoc]
  rw [map_mul, h, h', smul_mul_smul_comm, hc, k_mul_of_mem_gradedPiece y hx', ← k_mul_k]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]

/-! ### Divided powers and strings -/

private theorem natCast_mul_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = n * (n - 1) := by
  cases n <;> simp

/-- For `Φ = kashiwaraEquiv D q`, `Φ(Eᵢ^(n)) = qᵢ^(n(n - 1)) K_(-n dᵢhᵢ) Eᵢ^(n)`. -/
theorem kashiwaraEquiv_quantumDividedPower_e (i : ι) (n : ℕ) :
    kashiwaraEquiv D q (E^(n) i) = (q ^ D.symmetrizer i) ^ ((n : ℤ) * (n - 1)) •
      (k D q (-(n • D.simpleTorus i)) * E^(n) i) := by
  rw [map_quantumDividedPower, kashiwaraEquiv_e, quantumDividedPower_normalizedE, simpleKInv_pow,
    ← natCast_mul_pred, zpow_natCast]

/-- For `Φ = kashiwaraEquiv D q`, `Φ(Fᵢ^(n)) = qᵢ^(-n(n - 1)) Fᵢ^(n) K_(n dᵢhᵢ)`. -/
theorem kashiwaraEquiv_quantumDividedPower_f (i : ι) (n : ℕ) :
    kashiwaraEquiv D q (F^(n) i) = (q ^ D.symmetrizer i) ^ (-((n : ℤ) * (n - 1))) •
      ((F^(n) i) * k D q (n • D.simpleTorus i)) := by
  rw [map_quantumDividedPower, kashiwaraEquiv_f, quantumDividedPower_normalizedF, simpleK_pow,
    ← natCast_mul_pred, zpow_neg, zpow_natCast, inv_pow]

private theorem kashiwaraEquiv_term_e (hq : q ≠ 0) (i j : ι) (m n : ℕ) :
    kashiwaraEquiv D q ((E^(m) i) * e D q j * E^(n) i) =
      (q ^ D.symmetrizer i) ^ (((m + n : ℕ) : ℤ) * (D.cartan i j + (m + n : ℕ) - 1)) •
        (k D q (-(D.simpleTorus j + (m + n) • D.simpleTorus i)) *
          ((E^(m) i) * e D q j * E^(n) i)) := by
  have hj : kashiwaraEquiv D q (e D q j) = (1 : K) • (k D q (-D.simpleTorus j) * e D q j) := by
    simp [normalizedE_def, simpleKInv_def]
  have h₁ := kashiwaraEquiv_mul_eq_smul_k_neg_mul (e_mem_gradedPiece j) hj
    (kashiwaraEquiv_quantumDividedPower_e i n)
  have h₂ := kashiwaraEquiv_mul_eq_smul_k_neg_mul (quantumDividedPower_e_mem_gradedPiece i m)
    (kashiwaraEquiv_quantumDividedPower_e i m) h₁
  have s₁ : q ^ D.pairing (Finsupp.linearCombination ℤ D.root (Finsupp.single j 1))
      (n • D.simpleTorus i) = (q ^ D.symmetrizer i) ^ (D.cartan i j * n) := by
    rw [zpow_mul, ← zpow_pairing_simpleTorus, ← zpow_mul]
    congr 1
    simp [mul_comm]
  have s₂ : q ^ D.pairing (Finsupp.linearCombination ℤ D.root (m • Finsupp.single i 1))
      (D.simpleTorus j + n • D.simpleTorus i) =
        (q ^ D.symmetrizer i) ^ ((D.cartan i j + 2 * n) * m) := by
    rw [zpow_mul, ← zpow_pairing_simpleTorus_add_zsmul, ← zpow_mul]
    congr 1
    simp [mul_comm]
  rw [mul_assoc, h₂, s₁, s₂, one_mul]
  simp only [← zpow_add₀ (pow_ne_zero (D.symmetrizer i) hq)]
  congr 2
  · push_cast; ring
  · congr 1; module

private theorem kashiwaraEquiv_term_f (hq : q ≠ 0) (i j : ι) (m n : ℕ) :
    kashiwaraEquiv D q ((F^(m) i) * f D q j * F^(n) i) =
      (q ^ D.symmetrizer i) ^ (-(((m + n : ℕ) : ℤ) * (D.cartan i j + (m + n : ℕ) - 1))) •
        ((F^(m) i) * f D q j * (F^(n) i) *
          k D q (D.simpleTorus j + (m + n) • D.simpleTorus i)) := by
  have hj : kashiwaraEquiv D q (f D q j) = (1 : K) • (f D q j * k D q (D.simpleTorus j)) := by
    simp [normalizedF_def, simpleK_def]
  have h₁ := kashiwaraEquiv_mul_eq_smul_mul_k (f_mem_gradedPiece j)
    (kashiwaraEquiv_quantumDividedPower_f i m) hj
  have h₂ := kashiwaraEquiv_mul_eq_smul_mul_k (quantumDividedPower_f_mem_gradedPiece i n) h₁
    (kashiwaraEquiv_quantumDividedPower_f i n)
  have s₁ : q ^ D.pairing (Finsupp.linearCombination ℤ D.root (-Finsupp.single j 1))
      (m • D.simpleTorus i) = (q ^ D.symmetrizer i) ^ (-D.cartan i j * m) := by
    rw [zpow_mul, ← zpow_neg_pairing_simpleTorus, ← zpow_mul]
    congr 1
    simp [mul_comm]
  have s₂ : q ^ D.pairing (Finsupp.linearCombination ℤ D.root (-(n • Finsupp.single i 1)))
      (m • D.simpleTorus i + D.simpleTorus j) =
        (q ^ D.symmetrizer i) ^ ((D.cartan i j + 2 * m) * -n) := by
    rw [zpow_mul, ← zpow_pairing_simpleTorus_add_zsmul, ← zpow_mul]
    congr 1
    simp [mul_comm, add_comm]
  rw [h₂, s₁, s₂, mul_one]
  simp only [← zpow_add₀ (pow_ne_zero (D.symmetrizer i) hq)]
  congr 2
  · push_cast; ring
  · congr 1; module

/-- **The raising strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `xᵣ` of `Eᵢ` and `Eⱼ` by
`qᵢ^(r(aᵢⱼ + r - 1)) K_(-(dⱼhⱼ + r dᵢhᵢ))` on the left. -/
theorem kashiwaraEquiv_adStringE (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringE D q i j r) =
      (q ^ D.symmetrizer i) ^ (r * (D.cartan i j + r - 1)) •
        (k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [adStringE_def, qCommString_def]
  · simp only [adStringE_def, qCommString_def, map_sum, map_smul, mul_sum, smul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have h := kashiwaraEquiv_term_e (D := D) hq i j (r - t) t
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 ht))] at h
    rw [h, mul_smul_comm, smul_comm]

/-- **The lowering strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `yᵣ` of `Fᵢ` and `Fⱼ` by
`qᵢ^(-r(aᵢⱼ + r - 1)) K_(dⱼhⱼ + r dᵢhᵢ)` on the right. -/
theorem kashiwaraEquiv_adStringF (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringF D q i j r) =
      (q ^ D.symmetrizer i) ^ (-(r * (D.cartan i j + r - 1))) •
        (adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [adStringF_def, qCommString_def]
  · simp only [adStringF_def, qCommString_def, map_sum, map_smul, sum_mul, smul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have h := kashiwaraEquiv_term_f (D := D) hq i j (r - t) t
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 ht))] at h
    rw [h, smul_mul_assoc, smul_comm]

end TauCeti.QuantizedEnvelopingAlgebra
