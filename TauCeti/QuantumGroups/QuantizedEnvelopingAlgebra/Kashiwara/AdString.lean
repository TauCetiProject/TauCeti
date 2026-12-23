/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic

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

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_mul_eq_smul_k_neg_mul`: products of homogeneous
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

/-! ### Strings -/

private theorem kashiwaraEquiv_term_e (i j : ι) (m n : ℕ) :
    kashiwaraEquiv D q ((E^(m) i) * e D q j * E^(n) i) =
      (q ^ D.symmetrizer i) ^ (((m + n : ℕ) : ℤ) * (D.cartan i j + (m + n : ℕ) - 1)) •
        (k D q (-(D.simpleTorus j + (m + n) • D.simpleTorus i)) *
          ((E^(m) i) * e D q j * E^(n) i)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hj : kashiwaraEquiv D q (e D q j) = (1 : K) • (k D q (-D.simpleTorus j) * e D q j) := by
    simp [normalizedE_def, simpleKInv_def]
  have h₁ := kashiwaraEquiv_mul_eq_smul_k_neg_mul (e_mem_gradedPiece j) hj
    (kashiwaraEquiv_quantumDividedPower_e D q i n)
  have h₂ := kashiwaraEquiv_mul_eq_smul_k_neg_mul (quantumDividedPower_e_mem_gradedPiece i m)
    (kashiwaraEquiv_quantumDividedPower_e D q i m) h₁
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

/-- This is `kashiwaraEquiv_term_e` for the exponents `n`, `m`, carried over by the
anti-automorphism that exchanges `Eᵢ` and `Fᵢ` and fixes `K_y`. -/
private theorem kashiwaraEquiv_term_f (i j : ι) (m n : ℕ) :
    kashiwaraEquiv D q ((F^(m) i) * f D q j * F^(n) i) =
      (q ^ D.symmetrizer i) ^ (-(((m + n : ℕ) : ℤ) * (D.cartan i j + (m + n : ℕ) - 1))) •
        ((F^(m) i) * f D q j * (F^(n) i) *
          k D q (D.simpleTorus j + (m + n) • D.simpleTorus i)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  -- The anti-automorphism `τ = reverse ∘ chevalleyInvolution` takes the raising term to the
  -- lowering one.
  have hτ : reverse D q (chevalleyInvolution D q ((E^(n) i) * e D q j * E^(m) i)) =
      (F^(m) i) * f D q j * F^(n) i := by
    simp [reverse_apply, mul_assoc]
  have h := kashiwaraEquiv_reverse_chevalleyInvolution_kashiwaraEquiv D q
    ((E^(n) i) * e D q j * E^(m) i)
  have hk (y : Y) : reverse D q (chevalleyInvolution D q
      (k D q (-y) * ((E^(n) i) * e D q j * E^(m) i))) =
        (F^(m) i) * f D q j * (F^(n) i) * k D q (-y) := by
    rw [map_mul, chevalleyInvolution_k, reverse_mul, hτ, reverse_k, neg_neg]
  rw [kashiwaraEquiv_term_e, map_smul, map_smul, map_smul, hk, hτ, map_mul, kashiwaraEquiv_k,
    add_comm n m] at h
  -- Now `h` reads `s • (Φ(x) * K_(-y)) = x` for the lowering term `x`.
  rw [zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (pow_ne_zero _ hq))]
  conv_rhs => rw [← h, smul_mul_assoc, mul_assoc, k_neg_mul_k, mul_one]

/-- **The raising strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `xᵣ` of `Eᵢ` and `Eⱼ` by
`qᵢ^(r(aᵢⱼ + r - 1)) K_(-(dⱼhⱼ + r dᵢhᵢ))` on the left. -/
theorem kashiwaraEquiv_adStringE (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringE D q i j r) =
      (q ^ D.symmetrizer i) ^ (r * (D.cartan i j + r - 1)) •
        (k D q (-(D.simpleTorus j + r • D.simpleTorus i)) * adStringE D q i j r) := by
  simp only [adStringE_def, qCommString_def, map_sum, map_smul, mul_sum, smul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have h := kashiwaraEquiv_term_e (D := D) (q := q) i j (r - t) t
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 ht))] at h
  rw [h, mul_smul_comm, smul_comm]

/-- **The lowering strings in Kashiwara's generators**: the automorphism `Eᵢ ↦ Kᵢ⁻¹ Eᵢ`,
`Fᵢ ↦ Fᵢ Kᵢ`, `K_y ↦ K_y` multiplies the string `yᵣ` of `Fᵢ` and `Fⱼ` by
`qᵢ^(-r(aᵢⱼ + r - 1)) K_(dⱼhⱼ + r dᵢhᵢ)` on the right. -/
theorem kashiwaraEquiv_adStringF (i j : ι) (r : ℕ) :
    kashiwaraEquiv D q (adStringF D q i j r) =
      (q ^ D.symmetrizer i) ^ (-(r * (D.cartan i j + r - 1))) •
        (adStringF D q i j r * k D q (D.simpleTorus j + r • D.simpleTorus i)) := by
  simp only [adStringF_def, qCommString_def, map_sum, map_smul, sum_mul, smul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have h := kashiwaraEquiv_term_f (D := D) (q := q) i j (r - t) t
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 ht))] at h
  rw [h, smul_mul_assoc, smul_comm]

end TauCeti.QuantizedEnvelopingAlgebra
