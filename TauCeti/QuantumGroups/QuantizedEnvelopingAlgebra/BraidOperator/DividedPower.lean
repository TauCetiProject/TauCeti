/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

/-!
# Lusztig's braid operators on divided powers and toral binomials

For a symmetrizable Cartan datum `D`, when every `qⱼ` is generic, this file computes Lusztig's braid
operator `Tᵢ` and its inverse on the divided powers of the generators `Eⱼ`, `Fⱼ` of
`QuantizedEnvelopingAlgebra D q` for `j ≠ i`, and on toral binomials.
For `j ≠ i`, `n = -aᵢⱼ` and every `m`,

    Tᵢ(Eⱼ^(m)) = ∑_(r=0)^(nm) (-1)^r qᵢ^(-r) Eᵢ^(nm-r) Eⱼ^(m) Eᵢ^(r),
    Tᵢ(Fⱼ^(m)) = ∑_(r=0)^(nm) (-1)^r qᵢ^r Fᵢ^(r) Fⱼ^(m) Fᵢ^(nm-r),

and `Tᵢ⁻¹` is given by the same sums with the outer factors exchanged. The divided powers of `Eᵢ`
and `Fᵢ` are taken in `qᵢ`; those of `Eⱼ` and `Fⱼ` may be taken in any parameter.

`Tᵢ(Eⱼ)` is the last nonzero term of the string of `q`-commutators of `Eᵢ` with `Eⱼ`, so the
formulas follow from the twisted Leibniz rule for such strings
(`TauCeti.qCommString_quantumDividedPower`). The Chevalley involution carries the formula for `Eⱼ`
to the one for `Fⱼ`. On toral binomials,
`Tᵢ([K_y; c choose m]) = [K_(sᵢy); c choose m]`.

## Main results

* `braidOperator_quantumDividedPower_e_of_ne`, `braidOperator_quantumDividedPower_f_of_ne`.
* `braidOperator_symm_quantumDividedPower_e_of_ne`,
  `braidOperator_symm_quantumDividedPower_f_of_ne`.
* `braidOperator_toralBinomial`, `braidOperator_symm_toralBinomial`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

open Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- `Tᵢ(Eⱼ^(m)) = ∑_(r ≤ nm) (-1)^r qᵢ^(-r) Eᵢ^(nm-r) Eⱼ^(m) Eᵢ^(r)` for `j ≠ i`, `n = -aᵢⱼ`. The
divided powers of `Eⱼ` may be taken in any parameter `p`. -/
theorem braidOperator_quantumDividedPower_e_of_ne {i j : ι} (hij : i ≠ j) (p : K) (m : ℕ) :
    braidOperator hgen i (quantumDividedPower p (e D q j) m) =
      ∑ r ∈ range ((-D.cartan i j).toNat * m + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) ((-D.cartan i j).toNat * m - r) *
            quantumDividedPower p (e D q j) m *
              quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r) := by
  have hn : D.cartan i j = -((-D.cartan i j).toNat : ℤ) := by
    rw [D.natCast_toNat_neg_cartan hij, neg_neg]
  have h0 := adStringE_serreLength_eq_zero (q := q) hij (quantumFactorial_ne_zero (hgen i) _)
  rw [map_quantumDividedPower, braidOperator_e_of_ne hgen hij]
  rw [D.serreLength_eq_toNat_add_one hij] at h0
  rw [adStringE_def] at h0 ⊢
  generalize (-D.cartan i j).toNat = n at *
  rw [hn] at h0 ⊢
  rw [← qCommString_quantumDividedPower p (quantumFactorial_ne_zero (hgen i) _) h0,
    qCommString_def]
  simp

/-- `Tᵢ(Fⱼ^(m)) = ∑_(r ≤ nm) (-1)^r qᵢ^r Fᵢ^(r) Fⱼ^(m) Fᵢ^(nm-r)` for `j ≠ i`, `n = -aᵢⱼ`. The
divided powers of `Fⱼ` may be taken in any parameter `p`. -/
theorem braidOperator_quantumDividedPower_f_of_ne {i j : ι} (hij : i ≠ j) (p : K) (m : ℕ) :
    braidOperator hgen i (quantumDividedPower p (f D q j) m) =
      ∑ r ∈ range ((-D.cartan i j).toNat * m + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ r) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) r *
            quantumDividedPower p (f D q j) m *
              quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
                ((-D.cartan i j).toNat * m - r)) := by
  have h : braidOperator hgen i (quantumDividedPower p (f D q j) m) =
      (-q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat * m) •
        chevalleyInvolution D q (braidOperator hgen i (quantumDividedPower p (e D q j) m)) := by
    simp only [map_quantumDividedPower, braidOperator_f_of_ne hgen hij,
      braidOperator_e_of_ne hgen hij, chevalleyInvolution_adStringE, quantumDividedPower_smul,
      pow_mul]
  -- the Chevalley involution reverses the order of summation
  rw [h, braidOperator_quantumDividedPower_e_of_ne hgen hij, map_sum, smul_sum,
    ← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
  have hq : (q ^ D.symmetrizer i) ^ s * ((q ^ D.symmetrizer i) ^ s)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero s (hgen i).ne_zero)
  have hsq : (-1 : K) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; simp
  simp only [hs, map_smul, map_mul, map_quantumDividedPower, chevalleyInvolution_e, smul_smul,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left, zpow_neg, zpow_natCast]
  congr 1
  rw [neg_pow, pow_add, pow_add]
  linear_combination (-1) ^ r * (q ^ D.symmetrizer i) ^ r * ((q ^ D.symmetrizer i) ^ s *
    ((q ^ D.symmetrizer i) ^ s)⁻¹) * hsq + (-1) ^ r * (q ^ D.symmetrizer i) ^ r * hq

/-- `Tᵢ⁻¹(Eⱼ^(m)) = ∑_(r ≤ nm) (-1)^r qᵢ^(-r) Eᵢ^(r) Eⱼ^(m) Eᵢ^(nm-r)` for `j ≠ i`, `n = -aᵢⱼ`.
The divided powers of `Eⱼ` may be taken in any parameter `p`. -/
theorem braidOperator_symm_quantumDividedPower_e_of_ne {i j : ι} (hij : i ≠ j) (p : K) (m : ℕ) :
    (braidOperator hgen i).symm (quantumDividedPower p (e D q j) m) =
      ∑ r ∈ range ((-D.cartan i j).toNat * m + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r *
            quantumDividedPower p (e D q j) m *
              quantumDividedPower (q ^ D.symmetrizer i) (e D q i)
                ((-D.cartan i j).toNat * m - r)) := by
  rw [braidOperator_symm_apply, reverse_quantumDividedPower, reverse_e,
    braidOperator_quantumDividedPower_e_of_ne hgen hij]
  simp [mul_assoc]

/-- `Tᵢ⁻¹(Fⱼ^(m)) = ∑_(r ≤ nm) (-1)^r qᵢ^r Fᵢ^(nm-r) Fⱼ^(m) Fᵢ^(r)` for `j ≠ i`, `n = -aᵢⱼ`. The
divided powers of `Fⱼ` may be taken in any parameter `p`. -/
theorem braidOperator_symm_quantumDividedPower_f_of_ne {i j : ι} (hij : i ≠ j) (p : K) (m : ℕ) :
    (braidOperator hgen i).symm (quantumDividedPower p (f D q j) m) =
      ∑ r ∈ range ((-D.cartan i j).toNat * m + 1),
        ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ r) •
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) ((-D.cartan i j).toNat * m - r) *
            quantumDividedPower p (f D q j) m *
              quantumDividedPower (q ^ D.symmetrizer i) (f D q i) r) := by
  rw [braidOperator_symm_apply, reverse_quantumDividedPower, reverse_f,
    braidOperator_quantumDividedPower_f_of_ne hgen hij]
  simp [mul_assoc]

/-- `Tᵢ([K_y; c choose m]_u) = [K_(sᵢy); c choose m]_u`. -/
@[simp] theorem braidOperator_toralBinomial (i : ι) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    braidOperator hgen i (toralBinomial D q u y c m) =
      toralBinomial D q u (D.coreflection i y) c m :=
  map_toralBinomial_of_map_k (braidOperator hgen i).toAlgHom (by simp) u c m

/-- `Tᵢ⁻¹([K_y; c choose m]_u) = [K_(sᵢy); c choose m]_u`. -/
@[simp] theorem braidOperator_symm_toralBinomial (i : ι) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    (braidOperator hgen i).symm (toralBinomial D q u y c m) =
      toralBinomial D q u (D.coreflection i y) c m := by
  simp [braidOperator_symm_apply]

end QuantizedEnvelopingAlgebra

end TauCeti
