/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre
public import TauCeti.QuantumGroups.QuantumInteger.Straightening

import Mathlib.Tactic.Abel

/-!
# Divided powers in the half quantum algebra for a pair of roots of type `A₂`

Let `D` be a Cartan datum and `i`, `j` indices with `aᵢⱼ = aⱼᵢ = -1`. Then `dᵢ = dⱼ`, and the
quantum Serre relations say that `t = θⱼ θᵢ - qᵢ θᵢ θⱼ` satisfies `t θᵢ = qᵢ⁻¹ θᵢ t` and
`θⱼ t = qᵢ⁻¹ t θⱼ`. The straightening formula of
`TauCeti.QuantumGroups.QuantumInteger.Straightening` therefore holds for the divided powers of `θᵢ`
and `θⱼ`, and

`θᵢ^(l) θⱼ^(l + n) θᵢ^(n) = θⱼ^(n) θᵢ^(l + n) θⱼ^(l)`

if `[l + n]_(qᵢ)! ≠ 0`. The other indices of `D` are arbitrary.

## Main results

* `TauCeti.CartanDatum.ne_of_cartan_eq_neg_one`: `i ≠ j`.
* `TauCeti.CartanDatum.symmetrizer_eq_of_cartan_eq_neg_one`: `dᵢ = dⱼ`.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSum_eq_zero_iff_of_cartan_eq_neg_one`: the quantum Serre
  relation for `aᵢⱼ = -1`.
* `TauCeti.halfGenerator_sub_smul_mul`, `TauCeti.halfGenerator_mul_sub_smul`: the relations of `t`.
* `TauCeti.quantumDividedPower_halfGenerator_mul_mul`: the equality of the two products.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Example 12.2.
-/

public section

namespace TauCeti

open Finset QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] {D : CartanDatum I X Y}
  {q : K} {i j : I}

/-- If `aᵢⱼ = aⱼᵢ = -1`, then `dᵢ = dⱼ`. -/
theorem CartanDatum.symmetrizer_eq_of_cartan_eq_neg_one (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) : D.symmetrizer i = D.symmetrizer j := by
  have h := D.symmetrizer_mul_cartan i j
  rw [hij, hji] at h
  omega

/-- If `aᵢⱼ = -1` and `[2]_(qᵢ)! ≠ 0`, then the quantum Serre relation for `xᵢ` and `xⱼ` is
`xᵢ² xⱼ - (qᵢ + qᵢ⁻¹) xᵢ xⱼ xᵢ + xⱼ xᵢ² = 0`. -/
theorem QuantizedEnvelopingAlgebra.serreSum_eq_zero_iff_of_cartan_eq_neg_one {A : Type*} [Ring A]
    [Algebra K A] {x : I → A}
    (hij : D.cartan i j = -1) (hfac : quantumFactorial (q ^ D.symmetrizer i) 2 ≠ 0) :
    serreSum D q x i j = 0 ↔
      x i ^ 2 * x j - (q ^ D.symmetrizer i + (q ^ D.symmetrizer i)⁻¹) • (x i * x j * x i) +
        x j * x i ^ 2 = 0 := by
  have hu := sub_inv_ne_zero_of_quantumFactorial_ne_zero two_ne_zero hfac
  have h2 : quantumFactorial (q ^ D.symmetrizer i) 2 =
      q ^ D.symmetrizer i + (q ^ D.symmetrizer i)⁻¹ := by
    have h1 : quantumInteger (q ^ D.symmetrizer i) 1 = 1 := by
      simp [quantumInteger_def, div_self hu]
    have h := quantumInteger_add (q ^ D.symmetrizer i) 1 1
    rw [h1, mul_one, mul_one, zpow_one, zpow_neg_one] at h
    rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero, one_mul, ← h]
    simp [h1]
  have h : quantumFactorial (q ^ D.symmetrizer i) 2 • serreSum D q x i j =
      x i ^ 2 * x j - (q ^ D.symmetrizer i + (q ^ D.symmetrizer i)⁻¹) • (x i * x j * x i) +
        x j * x i ^ 2 := by
    rw [serreSum_def, D.serreLength_def, hij, show (1 - (-1 : ℤ)).toNat = 2 by rfl,
      sum_range_succ, sum_range_succ, sum_range_one, smul_add, smul_add]
    simp only [quantumDividedPower_one hu, quantumDividedPower_zero, pow_zero, pow_one, one_smul,
      neg_one_sq, one_mul, mul_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, neg_smul]
    rw [← mul_smul_comm, ← smul_mul_assoc (quantumFactorial (q ^ D.symmetrizer i) 2)
      (quantumDividedPower _ _ 2), quantumFactorial_smul_quantumDividedPower hfac, h2, smul_neg]
    abel
  rw [← h, smul_eq_zero_iff_right hfac]

/-- If `aᵢⱼ = -1`, then `i ≠ j`. -/
theorem CartanDatum.ne_of_cartan_eq_neg_one (D : CartanDatum I X Y)
    (hij : D.cartan i j = -1) : i ≠ j := by
  rintro rfl
  rw [D.cartan_apply_self] at hij
  omega

section Half

variable [DecidableEq I]

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "qᵢ" => q ^ D.symmetrizer i

/-- Suppose `aᵢⱼ = -1` and `[2]_(qᵢ)! ≠ 0`, and let `u` be `qᵢ` or `qᵢ⁻¹`, or any `u ≠ 0` with
`u + u⁻¹ = qᵢ + qᵢ⁻¹`. Then `t = θⱼ θᵢ - u θᵢ θⱼ` satisfies `t θᵢ = u⁻¹ θᵢ t`. -/
theorem halfGenerator_sub_smul_mul (hij : D.cartan i j = -1)
    (h2 : quantumFactorial qᵢ 2 ≠ 0) {u : K} (hu : u ≠ 0) (hu' : u + u⁻¹ = qᵢ + qᵢ⁻¹) :
    (θ j * θ i - u • (θ i * θ j)) * θ i = u⁻¹ • (θ i * (θ j * θ i - u • (θ i * θ j))) := by
  rw [sub_smul_mul_eq_iff hu, hu']
  exact (serreSum_eq_zero_iff_of_cartan_eq_neg_one hij h2).1 (serreSum_halfGenerator_eq_zero
    D q (D.ne_of_cartan_eq_neg_one hij) (by rwa [D.serreLength_def, hij]))

/-- Suppose `aᵢⱼ = aⱼᵢ = -1` and `[2]_(qᵢ)! ≠ 0`, and let `u` be `qᵢ` or `qᵢ⁻¹`, or any `u ≠ 0` with
`u + u⁻¹ = qᵢ + qᵢ⁻¹`. Then `t = θⱼ θᵢ - u θᵢ θⱼ` satisfies `θⱼ t = u⁻¹ t θⱼ`. -/
theorem halfGenerator_mul_sub_smul (hij : D.cartan i j = -1) (hji : D.cartan j i = -1)
    (h2 : quantumFactorial qᵢ 2 ≠ 0) {u : K} (hu : u ≠ 0) (hu' : u + u⁻¹ = qᵢ + qᵢ⁻¹) :
    θ j * (θ j * θ i - u • (θ i * θ j)) = u⁻¹ • ((θ j * θ i - u • (θ i * θ j)) * θ j) := by
  have hd := CartanDatum.symmetrizer_eq_of_cartan_eq_neg_one hij hji
  rw [mul_sub_smul_eq_iff hu, hu', hd]
  rw [hd] at h2
  exact (serreSum_eq_zero_iff_of_cartan_eq_neg_one hji h2).1 (serreSum_halfGenerator_eq_zero
    D q (D.ne_of_cartan_eq_neg_one hji) (by rwa [D.serreLength_def, hji]))

/-- **The two families of monomials in type `A₂` agree on their boundary.** If `aᵢⱼ = aⱼᵢ = -1` and
`[l + n]_(qᵢ)! ≠ 0`, then `θᵢ^(l) θⱼ^(l + n) θᵢ^(n) = θⱼ^(n) θᵢ^(l + n) θⱼ^(l)`. -/
theorem quantumDividedPower_halfGenerator_mul_mul (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) {l n : ℕ} (h : quantumFactorial qᵢ (l + n) ≠ 0) :
    quantumDividedPower qᵢ (θ i) l * quantumDividedPower qᵢ (θ j) (l + n) *
        quantumDividedPower qᵢ (θ i) n =
      quantumDividedPower qᵢ (θ j) n * quantumDividedPower qᵢ (θ i) (l + n) *
        quantumDividedPower qᵢ (θ j) l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : quantumFactorial qᵢ 2 ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
  have hu : qᵢ ≠ 0 := ne_zero_of_sub_inv_ne_zero
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero two_ne_zero h2)
  exact quantumDividedPower_mul_mul_quantumDividedPower (t := θ j * θ i - qᵢ • (θ i * θ j))
    (by abel) (halfGenerator_sub_smul_mul hij h2 hu rfl)
    (halfGenerator_mul_sub_smul hij hji h2 hu rfl) h

end Half

end TauCeti
