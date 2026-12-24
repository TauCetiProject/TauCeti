/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.LinearAlgebra.LinearIndependent.Recurrence
import TauCeti.QuantumGroups.QuantumInteger.Absorption

/-!
# Extremal vectors in the tensor product of two strings

Let `p a b` be a family of vectors in a vector space over a field `K`, and let `Q` be a nonzero
element of `K`. An operator `g` acts on the family as the raising generator of quantum `sl₂` on the
products of the vectors of two strings of lengths `l` and `m` if
`g (p a b) = [l - a + 1] p (a - 1) b + Q^(l - 2a) [m - b + 1] p a (b - 1)`,
where the first term is omitted if `a = 0` and the second if `b = 0`.
For `k ≤ l` and `k ≤ m` this file studies the extremal vector `∑_(b ≤ k) c_b p (k - b) b`, with
`c_0 = 1`, and shows that `g` kills it when the quantum factorial `[m]!` is not zero. If the vectors
`p (k - 1 - b) b` with `b < k` are linearly independent, then every combination of the
`p (k - b) b` with `b ≤ k` killed by `g` is a multiple of it, for the same `Q`.

If `Q` is a generic parameter, that is, nonzero and not a root of unity, then for the products
`F^(a) x ⊗ F^(b) y` the extremal vectors with `k ≤ l` and `k ≤ m` are the highest weight vectors of
the quantum Clebsch-Gordan decomposition of `V(l) ⊗ V(m)`.

## Main definitions

* `TauCeti.tensorHighestCoeff`, `TauCeti.extremalVector`: the coefficients and the extremal vector.
* `TauCeti.IsTensorStringLowering`: the action of the raising generator on the family. It lowers
  the indices, hence the name.

## Main results

* `TauCeti.IsTensorStringLowering.apply_extremalVector`: the extremal vector is killed.
* `TauCeti.IsTensorStringLowering.eq_smul_extremalVector`: it is unique up to scalars.
* `LinearIndepOn.extremalVector_ne_zero`: it is nonzero if the `p (k - b) b` with `b ≤ k` and
  `b ≤ m` are independent.
* `LinearMap.extremalVector_map`: a linear map sends the extremal vectors of a family to those of
  the image family.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
-/

public section

open Finset

namespace TauCeti

variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P] {Q : K} {l m k : ℕ}
  {p : ℕ → ℕ → P} {g : P →ₗ[K] P}

/-! ### The coefficients -/

/-- For `b ≤ k`, `k ≤ l`, `k ≤ m` and a generic parameter `Q`, the coefficient of
`F^(k-b) x ⊗ F^(b) y` in the highest-weight vector of `V(l) ⊗ V(m)` of weight `l + m - 2k`,
normalized by `c_0 = 1`. -/
noncomputable def tensorHighestCoeff (Q : K) (l m k b : ℕ) : K :=
  (-1) ^ b * Q ^ (-((b : ℤ) * (l - 2 * k + b + 1))) *
    (quantumBinomial Q (l - k + b) b / quantumBinomial Q m b)

theorem tensorHighestCoeff_def (Q : K) (l m k b : ℕ) :
    tensorHighestCoeff Q l m k b = (-1) ^ b * Q ^ (-((b : ℤ) * (l - 2 * k + b + 1))) *
      (quantumBinomial Q (l - k + b) b / quantumBinomial Q m b) := by
  rw [tensorHighestCoeff]

/-- The coefficients are normalized by `c_0 = 1`. -/
@[simp]
theorem tensorHighestCoeff_zero (Q : K) (l m k : ℕ) : tensorHighestCoeff Q l m k 0 = 1 := by
  simp [tensorHighestCoeff]

/-- If `[m]! ≠ 0`, `k ≤ l` and `b < m`, the coefficients satisfy the recurrence for the
coefficients of a vector killed by the raising generator. -/
theorem tensorHighestCoeff_succ {Q : K} {l m k b : ℕ} (hm : quantumFactorial Q m ≠ 0)
    (hkl : k ≤ l) (hb : b < m) :
    tensorHighestCoeff Q l m k b * quantumInteger Q ((l : ℤ) - (k - b - 1)) +
      tensorHighestCoeff Q l m k (b + 1) * (Q ^ ((l : ℤ) - 2 * (k - b - 1)) *
        quantumInteger Q ((m : ℤ) - b)) = 0 := by
  have hQ0 : Q ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (by omega) hm
  have hi : quantumInteger Q ((b : ℤ) + 1) ≠ 0 :=
    quantumInteger_ne_zero_of_quantumFactorial_ne_zero hm (by omega) (by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨d, rfl⟩ : ∃ d, m = b + 1 + d := Nat.exists_eq_add_of_le (by omega)
  have hz : Q ^ (-(((b + 1 : ℕ) : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + (b + 1 : ℕ) + 1))) *
      Q ^ (((k + c : ℕ) : ℤ) - 2 * (k - b - 1)) =
        Q ^ (-((b : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + b + 1))) := by
    rw [← zpow_add₀ hQ0]
    congr 1
    push_cast
    ring
  have e1 : quantumBinomial Q (c + (b + 1)) (b + 1) * _ = _ :=
    quantumBinomial_succ_succ_mul Q (c + b) b
  have e2 := quantumBinomial_succ_right_eq Q (b + 1 + d) b
  have hn (j : ℕ) (hj : j ≤ b + 1 + d) : quantumBinomial Q (b + 1 + d) j ≠ 0 := by
    rw [quantumBinomial_eq_div hm hj]
    exact div_ne_zero hm (mul_ne_zero (quantumFactorial_ne_zero_of_le hj hm)
      (quantumFactorial_ne_zero_of_le (Nat.sub_le _ _) hm))
  have key : quantumBinomial Q (c + (b + 1)) (b + 1) / quantumBinomial Q (b + 1 + d) (b + 1) *
      quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b) =
        quantumBinomial Q (c + b) b / quantumBinomial Q (b + 1 + d) b *
          quantumInteger Q ((c + b : ℕ) + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hn _ (by omega)) (hn _ (by omega))]
    apply mul_right_cancel₀ hi
    linear_combination (quantumBinomial Q (b + 1 + d) b *
        quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b)) * e1 -
      (quantumBinomial Q (c + b) b * quantumInteger Q ((c + b : ℕ) + 1)) * e2
  rw [tensorHighestCoeff, tensorHighestCoeff, Nat.add_sub_cancel_left, pow_succ,
    show ((k + c : ℕ) : ℤ) - (k - b - 1) = ((c + b : ℕ) : ℤ) + 1 by push_cast; ring]
  linear_combination (-(-1) ^ b * (quantumBinomial Q (c + (b + 1)) (b + 1) /
    quantumBinomial Q (b + 1 + d) (b + 1)) * quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b)) * hz -
      ((-1) ^ b * Q ^ (-((b : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + b + 1)))) * key

/-! ### Extremal vectors -/

/-- The extremal vector `Σ_(b ≤ k) c_b p (k - b) b`, where `c_b` is
`TauCeti.tensorHighestCoeff Q l m k b`. -/
noncomputable def extremalVector (Q : K) (l m k : ℕ) (p : ℕ → ℕ → P) : P :=
  ∑ b ∈ range (k + 1), tensorHighestCoeff Q l m k b • p (k - b) b

theorem extremalVector_def (Q : K) (l m k : ℕ) (p : ℕ → ℕ → P) :
    extremalVector Q l m k p =
      ∑ b ∈ range (k + 1), tensorHighestCoeff Q l m k b • p (k - b) b := by
  rw [extremalVector]

/-- For `k = 0` the extremal vector is `p 0 0`. -/
@[simp]
theorem extremalVector_zero (Q : K) (l m : ℕ) (p : ℕ → ℕ → P) :
    extremalVector Q l m 0 p = p 0 0 := by
  simp [extremalVector]

/-- The extremal vectors of the family `f (p a b)` are the images of those of `p a b`. -/
@[simp]
theorem _root_.LinearMap.extremalVector_map {P' : Type*} [AddCommGroup P'] [Module K P']
    (f : P →ₗ[K] P') :
    extremalVector Q l m k (fun a b => f (p a b)) = f (extremalVector Q l m k p) := by
  simp [extremalVector]

/-- The extremal vector is nonzero if the vectors `p (k - b) b` with `b ≤ k` and `b ≤ m` are
linearly independent. -/
theorem _root_.LinearIndepOn.extremalVector_ne_zero
    (hli : LinearIndepOn K (fun b => p (k - b) b) (range (min k m + 1) : Set ℕ)) :
    extremalVector Q l m k p ≠ 0 := by
  intro h0
  have hsum : ∑ b ∈ range (min k m + 1), tensorHighestCoeff Q l m k b • p (k - b) b = 0 := by
    rw [← h0, extremalVector_def]
    refine sum_subset (range_subset_range.2 (by omega)) fun b hb hb' => ?_
    rw [mem_range] at hb hb'
    -- The coefficient has the denominator `[m, b] = 0`, hence is zero by convention.
    rw [tensorHighestCoeff, quantumBinomial_eq_zero_of_lt Q (by omega : m < b), div_zero, mul_zero,
      zero_smul]
  have h1 := linearIndepOn_finset_iff.1 hli _ hsum 0 (by simp)
  rw [tensorHighestCoeff_zero] at h1
  exact one_ne_zero h1

/-- The extremal vector is nonzero if `k ≤ l` and the vectors `p a b` with `a ≤ l` and `b ≤ m` are
linearly independent. -/
theorem _root_.LinearIndepOn.extremalVector_ne_zero_of_le
    (hli : LinearIndepOn K (fun r : ℕ × ℕ => p r.1 r.2) (Set.Iic l ×ˢ Set.Iic m)) (hkl : k ≤ l) :
    extremalVector Q l m k p ≠ 0 := by
  refine LinearIndepOn.extremalVector_ne_zero
    ((hli.mono ?_).comp_of_image (f := fun b => (k - b, b)) ?_)
  · rintro _ ⟨b, hb, rfl⟩
    have := mem_range.1 (mem_coe.1 hb)
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  · exact fun b _ c _ hbc => congrArg Prod.snd hbc

/-- The action of the raising generator on a tensor product of two strings of lengths `l`, `m`. It
raises the weight and lowers one of the indices `a`, `b`; the name refers to the indices. -/
def IsTensorStringLowering (Q : K) (l m : ℕ) (p : ℕ → ℕ → P) (g : P →ₗ[K] P) : Prop :=
  ∀ a b, g (p a b) =
    (if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) b) +
      if b = 0 then 0 else (Q ^ ((l : ℤ) - 2 * a) * quantumInteger Q ((m : ℤ) - b + 1)) •
        p a (b - 1)

theorem isTensorStringLowering_iff : IsTensorStringLowering Q l m p g ↔ ∀ a b, g (p a b) =
    (if a = 0 then 0 else quantumInteger Q ((l : ℤ) - a + 1) • p (a - 1) b) +
      if b = 0 then 0 else (Q ^ ((l : ℤ) - 2 * a) * quantumInteger Q ((m : ℤ) - b + 1)) •
        p a (b - 1) := by
  rw [IsTensorStringLowering]

/-- The raising generator on a vector of the antidiagonal `a + b = k`. -/
theorem IsTensorStringLowering.apply_sum (h : IsTensorStringLowering Q l m p g) (d : ℕ → K) :
    g (∑ b ∈ range (k + 1), d b • p (k - b) b) =
      ∑ b ∈ range k, (d b * quantumInteger Q ((l : ℤ) - (k - b - 1)) +
        d (b + 1) * (Q ^ ((l : ℤ) - 2 * (k - b - 1)) * quantumInteger Q ((m : ℤ) - b))) •
          p (k - b - 1) b := by
  simp only [map_sum, map_smul, h _ _, smul_add, sum_add_distrib]
  rw [sum_range_succ, sum_range_succ' (fun b => d b • if b = 0 then (0 : P) else _)]
  simp only [Nat.sub_self, ite_true, smul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ite_false, Nat.add_sub_cancel]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hb' := mem_range.mp hb
  rw [ite_eq_right (by omega), smul_smul, smul_smul, show k - (b + 1) = k - b - 1 by omega,
    ← add_smul]
  congr 3
  · congr 1
    omega
  · congr 2 <;> · push_cast; omega

/-- If `[m]! ≠ 0`, `k ≤ l` and `k ≤ m`, the raising generator kills the extremal vector. -/
theorem IsTensorStringLowering.apply_extremalVector (h : IsTensorStringLowering Q l m p g)
    (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m) :
    g (extremalVector Q l m k p) = 0 := by
  rw [extremalVector, h.apply_sum]
  exact sum_eq_zero fun b hb => by
    rw [tensorHighestCoeff_succ hm hkl ((mem_range.mp hb).trans_le hkm), zero_smul]

/-- **Uniqueness.** Let `[m]! ≠ 0`, `k ≤ l` and `k ≤ m`, and let the vectors `p (k - b - 1) b`
with `b < k` be linearly independent. Then every combination of the `p (k - b) b` with `b ≤ k` that
the raising generator kills is a multiple of the extremal vector. -/
theorem IsTensorStringLowering.eq_smul_extremalVector (h : IsTensorStringLowering Q l m p g)
    (hm : quantumFactorial Q m ≠ 0) (hkl : k ≤ l) (hkm : k ≤ m)
    (hp : LinearIndepOn K (fun b => p (k - b - 1) b) (range k : Set ℕ)) (d : ℕ → K)
    (hd : g (∑ b ∈ range (k + 1), d b • p (k - b) b) = 0) :
    ∑ b ∈ range (k + 1), d b • p (k - b) b = d 0 • extremalVector Q l m k p := by
  let d' (b : ℕ) := d b - d 0 * tensorHighestCoeff Q l m k b
  have hsub : ∑ b ∈ range (k + 1), d' b • p (k - b) b =
      ∑ b ∈ range (k + 1), d b • p (k - b) b - d 0 • extremalVector Q l m k p := by
    simp only [d', extremalVector, sub_smul, sum_sub_distrib, smul_sum, smul_smul]
  have h0 := h.apply_sum (k := k) d'
  rw [hsub, map_sub, map_smul, hd, h.apply_extremalVector hm hkl hkm, smul_zero, sub_zero] at h0
  have hz (b : ℕ) (hb : b ≤ k) : d' b = 0 :=
    hp.eq_zero_of_sum_range_smul_eq_zero h0.symm (by simp [d'])
      (fun b hb => mul_ne_zero
        (zpow_ne_zero _ (ne_zero_of_quantumFactorial_ne_zero (by omega) hm))
        (quantumInteger_ne_zero_of_quantumFactorial_ne_zero hm (by omega) (by omega))) hb
  rw [← sub_eq_zero, ← hsub]
  exact sum_eq_zero fun b hb => by rw [hz b (by simpa [Nat.lt_succ_iff] using hb), zero_smul]

end TauCeti
