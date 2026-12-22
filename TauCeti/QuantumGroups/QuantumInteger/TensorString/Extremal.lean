/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Extremal vectors in the tensor product of two strings

Let `p a b` be a family of vectors in a vector space over a field `K`, and let `Q` be a nonzero
element of `K`. An operator `g` acts on the family as the raising generator of quantum `sl₂` on the
products of the vectors of two strings of lengths `l` and `m` if
`g (p a b) = [l - a + 1] p (a - 1) b + Q^(l - 2a) [m - b + 1] p a (b - 1)`.
For `k ≤ l` and `k ≤ m` this file studies the extremal vector `∑_(b ≤ k) c_b p (k - b) b`, with
`c_0 = 1`, and shows that `g` kills it when no power `Qⁿ` with `n ≠ 0` is `1`. If the vectors
`p (k - 1 - b) b` with `b < k` are linearly independent, then every combination of the
`p (k - b) b` killed by `g` is a multiple of it.

For the products `F^(a) x ⊗ F^(b) y` the extremal vectors are the highest weight vectors of the
quantum Clebsch-Gordan decomposition of `V(l) ⊗ V(m)`.

## Main definitions

* `TauCeti.tensorHighestCoeff`, `TauCeti.extremalVector`: the coefficients and the extremal vector.
* `TauCeti.IsTensorStringLowering`: the action of the raising generator on the family. It lowers
  the indices, hence the name.

## Main results

* `TauCeti.IsTensorStringLowering.apply_extremalVector`: the extremal vector is killed.
* `TauCeti.IsTensorStringLowering.eq_smul_extremalVector`: it is unique up to scalars.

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

/-- The coefficient of `F^(k-b) x ⊗ F^(b) y` in the highest-weight vector of `V(l) ⊗ V(m)` of
weight `l + m - 2k`. -/
noncomputable def tensorHighestCoeff (Q : K) (l m k b : ℕ) : K :=
  (-1) ^ b * Q ^ (-((b : ℤ) * (l - 2 * k + b + 1))) *
    (quantumBinomial Q (l - k + b) b / quantumBinomial Q m b)

theorem tensorHighestCoeff_def (Q : K) (l m k b : ℕ) :
    tensorHighestCoeff Q l m k b = (-1) ^ b * Q ^ (-((b : ℤ) * (l - 2 * k + b + 1))) *
      (quantumBinomial Q (l - k + b) b / quantumBinomial Q m b) := by
  rw [tensorHighestCoeff]

/-- `[a + s + 1, s + 1] [s + 1] = [a + s, s] [a + s + 1]` for quantum binomial coefficients. -/
theorem quantumBinomial_add_succ_mul {Q : K} (hQ : IsGenericQuantumParameter Q) (a s : ℕ) :
    quantumBinomial Q (a + (s + 1)) (s + 1) * quantumInteger Q ((s : ℤ) + 1) =
      quantumBinomial Q (a + s) s * quantumInteger Q ((a : ℤ) + s + 1) := by
  have hf := quantumFactorial_ne_zero hQ
  have hi : quantumInteger Q ((s : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero hQ (by omega)
  rw [quantumBinomial_eq_div (hf _) (by omega), quantumBinomial_eq_div (hf _) (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel, ← add_assoc, quantumFactorial_succ,
    quantumFactorial_succ Q s]
  push_cast
  field_simp [hf, hi]

/-- The recurrence for the coefficients of a vector killed by the raising generator. -/
theorem tensorHighestCoeff_succ {Q : K} (hQ : IsGenericQuantumParameter Q) {l m k b : ℕ}
    (hkl : k ≤ l) (hb : b < m) :
    tensorHighestCoeff Q l m k b * quantumInteger Q ((l : ℤ) - (k - b - 1)) +
      tensorHighestCoeff Q l m k (b + 1) * (Q ^ ((l : ℤ) - 2 * (k - b - 1)) *
        quantumInteger Q ((m : ℤ) - b)) = 0 := by
  have hf := quantumFactorial_ne_zero hQ
  have hi (n : ℕ) : quantumInteger Q (n + 1) ≠ 0 := quantumInteger_ne_zero hQ (by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨d, rfl⟩ : ∃ d, m = b + 1 + d := Nat.exists_eq_add_of_le (by omega)
  have hz : Q ^ (-(((b + 1 : ℕ) : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + (b + 1 : ℕ) + 1))) *
      Q ^ (((k + c : ℕ) : ℤ) - 2 * (k - b - 1)) =
        Q ^ (-((b : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + b + 1))) := by
    rw [← zpow_add₀ hQ.ne_zero]
    congr 1
    push_cast
    ring
  have e1 := quantumBinomial_add_succ_mul hQ c b
  rw [← Nat.cast_add] at e1
  have e2 := quantumBinomial_succ_right_eq Q (b + 1 + d) b
  have n1 : quantumBinomial Q (b + 1 + d) b ≠ 0 := by
    rw [quantumBinomial_eq_div (hf _) (by omega)]
    exact div_ne_zero (hf _) (mul_ne_zero (hf _) (hf _))
  have n2 : quantumBinomial Q (b + 1 + d) (b + 1) ≠ 0 := by
    rw [quantumBinomial_eq_div (hf _) (by omega)]
    exact div_ne_zero (hf _) (mul_ne_zero (hf _) (hf _))
  have key : quantumBinomial Q (c + (b + 1)) (b + 1) / quantumBinomial Q (b + 1 + d) (b + 1) *
      quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b) =
        quantumBinomial Q (c + b) b / quantumBinomial Q (b + 1 + d) b *
          quantumInteger Q ((c + b : ℕ) + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff n2 n1]
    apply mul_right_cancel₀ (hi b)
    linear_combination (quantumBinomial Q (b + 1 + d) b *
        quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b)) * e1 -
      (quantumBinomial Q (c + b) b * quantumInteger Q ((c + b : ℕ) + 1)) * e2
  rw [tensorHighestCoeff, tensorHighestCoeff, Nat.add_sub_cancel_left, pow_succ,
    show ((k + c : ℕ) : ℤ) - (k - b - 1) = ((c + b : ℕ) : ℤ) + 1 by push_cast; ring]
  linear_combination (-(-1) ^ b * (quantumBinomial Q (c + (b + 1)) (b + 1) /
    quantumBinomial Q (b + 1 + d) (b + 1)) * quantumInteger Q (((b + 1 + d : ℕ) : ℤ) - b)) * hz -
      ((-1) ^ b * Q ^ (-((b : ℤ) * (((k + c : ℕ) : ℤ) - 2 * k + b + 1)))) * key

/-! ### Extremal vectors -/

/-- The extremal vector `Σ_b c_b p (k - b) b`. -/
noncomputable def extremalVector (Q : K) (l m k : ℕ) (p : ℕ → ℕ → P) : P :=
  ∑ b ∈ range (k + 1), tensorHighestCoeff Q l m k b • p (k - b) b

theorem extremalVector_def (Q : K) (l m k : ℕ) (p : ℕ → ℕ → P) :
    extremalVector Q l m k p =
      ∑ b ∈ range (k + 1), tensorHighestCoeff Q l m k b • p (k - b) b := by
  rw [extremalVector]

/-- If `Σ_(b < k) (d_b α_b + d_(b+1) β_(b+1)) r_b = 0` with the `r_b`
independent, `d_0 = 0` and all `β_(b+1) ≠ 0`, then every `d_b` with `b ≤ k` is zero. So a vector
`Σ d_b p (k - b) b` killed by the raising generator is determined by `d_0`. -/
private theorem coeff_eq_zero_of_sum_smul_eq_zero {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {k : ℕ} {r : ℕ → P} (hr : LinearIndepOn K r (range k : Set ℕ)) {d α β : ℕ → K}
    (h : ∑ b ∈ range k, (d b * α b + d (b + 1) * β (b + 1)) • r b = 0) (h0 : d 0 = 0)
    (hβ : ∀ b < k, β (b + 1) ≠ 0) {b : ℕ} (hb : b ≤ k) : d b = 0 := by
  have hc := linearIndepOn_finset_iff.mp hr _ h
  induction b with
  | zero => exact h0
  | succ b ih =>
    have := hc b (mem_range.mpr (by omega))
    rw [ih (by omega), zero_mul, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right (hβ b (by omega))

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

/-- The raising generator kills the extremal vector. -/
theorem IsTensorStringLowering.apply_extremalVector (h : IsTensorStringLowering Q l m p g)
    (hQ : IsGenericQuantumParameter Q) (hkl : k ≤ l) (hkm : k ≤ m) :
    g (extremalVector Q l m k p) = 0 := by
  rw [extremalVector, h.apply_sum]
  exact sum_eq_zero fun b hb => by
    rw [tensorHighestCoeff_succ hQ hkl ((mem_range.mp hb).trans_le hkm), zero_smul]

/-- **Uniqueness.** A vector of the antidiagonal `a + b = k` killed by the raising generator is a
multiple of the extremal vector. -/
theorem IsTensorStringLowering.eq_smul_extremalVector (h : IsTensorStringLowering Q l m p g)
    (hQ : IsGenericQuantumParameter Q) (hkl : k ≤ l) (hkm : k ≤ m)
    (hp : LinearIndepOn K (fun b => p (k - b - 1) b) (range k : Set ℕ)) (d : ℕ → K)
    (hd : g (∑ b ∈ range (k + 1), d b • p (k - b) b) = 0) :
    ∑ b ∈ range (k + 1), d b • p (k - b) b = d 0 • extremalVector Q l m k p := by
  have hc0 : tensorHighestCoeff Q l m k 0 = 1 := by simp [tensorHighestCoeff]
  let d' (b : ℕ) := d b - d 0 * tensorHighestCoeff Q l m k b
  have hsub : ∑ b ∈ range (k + 1), d' b • p (k - b) b =
      ∑ b ∈ range (k + 1), d b • p (k - b) b - d 0 • extremalVector Q l m k p := by
    simp only [d', extremalVector, sub_smul, sum_sub_distrib, smul_sum, smul_smul]
  have h0 := h.apply_sum (k := k) d'
  rw [hsub, map_sub, map_smul, hd, h.apply_extremalVector hQ hkl hkm, smul_zero, sub_zero] at h0
  have hz (b : ℕ) (hb : b ≤ k) : d' b = 0 :=
    coeff_eq_zero_of_sum_smul_eq_zero (α := fun b => quantumInteger Q ((l : ℤ) - (k - b - 1)))
      (β := fun b => Q ^ ((l : ℤ) - 2 * (k - b)) * quantumInteger Q ((m : ℤ) - b + 1)) hp
      (by
        rw [h0]
        refine sum_congr rfl fun b _ => ?_
        congr 3
        push_cast
        ring_nf)
      (by simp [d', hc0])
      (fun b hb => mul_ne_zero (zpow_ne_zero _ hQ.ne_zero)
        (quantumInteger_ne_zero hQ (by push_cast; omega))) hb
  rw [← sub_eq_zero, ← hsub]
  exact sum_eq_zero fun b hb => by rw [hz b (by simpa [Nat.lt_succ_iff] using hb), zero_smul]

end TauCeti
