/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

/-!
# Lusztig's commutation formula for divided powers of `Eᵢ` and `Fᵢ`

In `U = QuantizedEnvelopingAlgebra D q` write `qᵢ = q^(dᵢ)`, `Eᵢ^(a)` and `Fᵢ^(b)` for the
quantum divided powers in `qᵢ`, and `[Kᵢ; c choose t]` for the toral binomial in `qᵢ` at
`Kᵢ = K_(dᵢhᵢ)`. This file proves Lusztig's commutation formula

`Eᵢ^(a) Fᵢ^(b) = ∑_{t ≤ min a b} Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`

when `[max a b]_(qᵢ)! ≠ 0`; its coefficients are integral. The proof is an induction on `b`: the
step multiplies by `Fᵢ` on the right, moves it past each summand
(`quantumDividedPower_e_succ_mul_f` and the shift of toral binomials past `Fᵢ`), and recombines
the two resulting families with the toral binomial identity
`[b+1] [K; c choose s+1] = [b-s] [K; c-1 choose s+1] + [K; c-1 choose s] [K; c+b-s choose 1]`
(`quantumInteger_smul_toralBinomial_succ`, valid when `qᵢ^(s+1) ≠ qᵢ^(-(s+1))`).

## Main results

* `quantumDividedPower_e_succ_mul_f`: `Eᵢ^(n+1) Fᵢ = Fᵢ Eᵢ^(n+1) + [Kᵢ; -n choose 1] Eᵢ^(n)`, when
  `[n+1]_(qᵢ)! ≠ 0`.
* `quantumDividedPower_e_mul_quantumDividedPower_f`: Lusztig's formula, when
  `[max a b]_(qᵢ)! ≠ 0`.
* `quantumDividedPower_cases`: if this condition fails, then `Eᵢ^(a) = 0` or `Fᵢ^(b) = 0`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.5.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Corollary 3.1.9.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (i : ι)

local notation "qᵢ" => q ^ D.symmetrizer i

/-- `Eᵢ^(n+1) Fᵢ = Fᵢ Eᵢ^(n+1) + [Kᵢ; -n choose 1] Eᵢ^(n)`, in the parameter `qᵢ`, when
`[n+1]_(qᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_succ_mul_f (n : ℕ) (hn : quantumFactorial qᵢ (n + 1) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) (n + 1) * f D q i =
      f D q i * quantumDividedPower qᵢ (e D q i) (n + 1) +
        toralBinomial D q qᵢ (D.simpleTorus i) (-n) 1 * quantumDividedPower qᵢ (e D q i) n := by
  have h2 :=
    quantumDividedPower_e_mul_toralBinomial_simpleTorus (D := D) (q := q) (i := i) qᵢ n 1 i n
  rw [D.cartan_apply_self, show (n : ℤ) - n * 2 = -n by ring, toralBinomial_one,
    mul_smul_comm, ← simpleK_def, ← simpleKInv_def] at h2
  rw [← h2, ← sub_eq_iff_eq_add', quantumDividedPower_e_succ_mul_f_sub i n hn]

/-! ### The induction step -/

variable (D q)

/-- The summand `Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)` of Lusztig's formula, set to zero for
`t > a`. -/
private noncomputable def term (a b t : ℕ) : QuantizedEnvelopingAlgebra D q :=
  if t ≤ a then quantumDividedPower qᵢ (f D q i) (b - t) *
    toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
      quantumDividedPower qᵢ (e D q i) (a - t) else 0

/-- The first family in `term a b t * Fᵢ`: `[b-t+1] Fᵢ^(b+1-t) [Kᵢ; 2t-a-b-2 choose t] Eᵢ^(a-t)`. -/
private noncomputable def term₁ (a b t : ℕ) : QuantizedEnvelopingAlgebra D q :=
  if t ≤ a then quantumInteger qᵢ ((b : ℤ) - t + 1) •
    (quantumDividedPower qᵢ (f D q i) (b + 1 - t) *
      toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b - 2) t *
        quantumDividedPower qᵢ (e D q i) (a - t)) else 0

/-- The second family in `term a b t * Fᵢ`:
`Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] [Kᵢ; t+1-a choose 1] Eᵢ^(a-t-1)`. -/
private noncomputable def term₂ (a b t : ℕ) : QuantizedEnvelopingAlgebra D q :=
  if t + 1 ≤ a then quantumDividedPower qᵢ (f D q i) (b - t) *
    toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
      toralBinomial D q qᵢ (D.simpleTorus i) (t + 1 - a) 1 *
        quantumDividedPower qᵢ (e D q i) (a - (t + 1)) else 0

variable {D q}

private theorem toralBinomial_simpleTorus_mul_f (c : ℤ) (t : ℕ) :
    toralBinomial D q qᵢ (D.simpleTorus i) c t * f D q i =
      f D q i * toralBinomial D q qᵢ (D.simpleTorus i) (c - 2) t := by
  rw [sub_eq_add_neg]
  refine toralBinomial_mul_of_k_mul ?_ c t
  rw [← simpleK_def, simpleK_mul_f, D.cartan_apply_self]

/-- Multiplying a summand by `Fᵢ` on the right splits it into the two families. -/
private theorem term_mul_f {a b t : ℕ} (h : quantumFactorial qᵢ (max a (b + 1)) ≠ 0)
    (ht : t ≤ b) : term D q i a b t * f D q i = term₁ D q i a b t + term₂ D q i a b t := by
  have hfac : quantumFactorial qᵢ (b - t + 1) ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
  by_cases hta : t ≤ a
  · rcases hta.eq_or_lt with rfl | hlt
    · simp only [term, term₁, term₂, le_refl, ite_true, show ¬t + 1 ≤ t by omega, ite_false,
        add_zero, Nat.sub_self, quantumDividedPower_zero, mul_one]
      rw [mul_assoc, toralBinomial_simpleTorus_mul_f, ← mul_assoc,
        quantumDividedPower_mul_self (f D q i) hfac, smul_mul_assoc,
        show b - t + 1 = b + 1 - t by omega, Nat.cast_sub ht]
    · obtain ⟨n, hn⟩ : ∃ n, a - t = n + 1 := ⟨a - t - 1, by omega⟩
      simp only [term, term₁, term₂, hta, show t + 1 ≤ a by omega, ite_true]
      rw [hn, show a - (t + 1) = n by omega, mul_assoc,
        quantumDividedPower_e_succ_mul_f i n (quantumFactorial_ne_zero_of_le (by omega) h),
        mul_add, ← mul_assoc, mul_assoc _ _ (f D q i), toralBinomial_simpleTorus_mul_f,
        ← mul_assoc, quantumDividedPower_mul_self (f D q i) hfac, smul_mul_assoc, smul_mul_assoc,
        show b - t + 1 = b + 1 - t by omega, Nat.cast_sub ht, ← mul_assoc,
        show (-(n : ℤ)) = t + 1 - a by omega]
  · simp [term, term₁, term₂, hta, show ¬t < a by omega]

/-- `[b+1]` times a summand for `b + 1` recombines a term of the first family and a shifted term
of the second, by the toral binomial identity. -/
private theorem smul_term_succ {a b t : ℕ} (h : quantumFactorial qᵢ (max a (b + 1)) ≠ 0)
    (ht : t ≤ b + 1) :
    quantumInteger qᵢ ((b : ℤ) + 1) • term D q i a (b + 1) t =
      (if t ≤ b then term₁ D q i a b t else 0) +
        (if t = 0 then 0 else term₂ D q i a b (t - 1)) := by
  rcases t with _ | s
  · simp [term, term₁]
  by_cases hsa : s + 1 ≤ a
  · have hs : qᵢ ^ ((s : ℤ) + 1) - qᵢ ^ (-((s : ℤ) + 1)) ≠ 0 := fun h0 =>
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero
        (quantumFactorial_ne_zero_of_le (m := s + 1) (by omega) h)
        (by rw [quantumInteger_def, h0, zero_div])
    simp only [term, term₁, term₂, hsa, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [← smul_mul_assoc, ← mul_smul_comm, quantumInteger_smul_toralBinomial_succ hs,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      show b + 1 - (s + 1) = b - s by omega,
      show 2 * ((s + 1 : ℕ) : ℤ) - a - ((b + 1 : ℕ) : ℤ) - 1 = 2 * s - a - b by push_cast; ring,
      show 2 * ((s + 1 : ℕ) : ℤ) - a - ((b + 1 : ℕ) : ℤ) + (b : ℤ) - s = (s : ℤ) + 1 - a by
        push_cast; ring]
    by_cases hsb : s + 1 ≤ b
    · simp only [hsb, ite_true]
      rw [show (b : ℤ) - ((s + 1 : ℕ) : ℤ) + 1 = b - s by push_cast; ring,
        show 2 * ((s + 1 : ℕ) : ℤ) - a - b - 2 = 2 * s - a - b by push_cast; ring]
    · simp only [hsb, ite_false]
      rw [show s = b by omega, sub_self, quantumInteger_zero, zero_smul, zero_add]
  · simp [term, term₁, term₂, hsa]

private theorem quantumDividedPower_e_mul_quantumDividedPower_f_aux (a b : ℕ)
    (h : quantumFactorial qᵢ (max a b) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) a * quantumDividedPower qᵢ (f D q i) b =
      ∑ t ∈ range (b + 1), term D q i a b t := by
  induction b with
  | zero => simp [term]
  | succ b ih =>
    have hb : quantumFactorial qᵢ (b + 1) ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
    refine smul_right_injective _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hb) ?_
    simp only
    rw [← mul_smul_comm, ← quantumDividedPower_mul_self (f D q i) hb, ← mul_assoc,
      ih (quantumFactorial_ne_zero_of_le (by omega) h), sum_mul,
      sum_congr rfl fun t ht => term_mul_f i h (Nat.lt_succ_iff.mp (mem_range.mp ht)), smul_sum,
      sum_congr rfl fun t ht => smul_term_succ i h (Nat.lt_succ_iff.mp (mem_range.mp ht)),
      sum_add_distrib, sum_add_distrib,
      sum_range_succ (fun t => if t ≤ b then term₁ D q i a b t else 0),
      sum_range_succ' (fun t => if t = 0 then 0 else term₂ D q i a b (t - 1))]
    simp only [show ¬b + 1 ≤ b by omega, ite_false, add_zero, Nat.succ_ne_zero, ite_true,
      Nat.add_sub_cancel]
    congr 1
    exact sum_congr rfl fun t ht => by simp [Nat.lt_succ_iff.mp (mem_range.mp ht)]

/-- **Lusztig's commutation formula**:
`Eᵢ^(a) Fᵢ^(b) = ∑_{t ≤ min a b} Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`, with divided powers
and toral binomials in `qᵢ = q^(dᵢ)`, whenever `[max a b]_(qᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_mul_quantumDividedPower_f (a b : ℕ)
    (h : quantumFactorial qᵢ (max a b) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) a * quantumDividedPower qᵢ (f D q i) b =
      ∑ t ∈ range (min a b + 1), quantumDividedPower qᵢ (f D q i) (b - t) *
        toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
          quantumDividedPower qᵢ (e D q i) (a - t) := by
  rw [quantumDividedPower_e_mul_quantumDividedPower_f_aux i a b h]
  simp only [term]
  rw [← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  omega

variable (D q) in
/-- Either one of `Eᵢ^(a)` and `Fᵢ^(b)` is `0`, or `[max a b]_(qᵢ)! ≠ 0` and Lusztig's commutation
formula applies to them. -/
theorem quantumDividedPower_cases (a b : ℕ) :
    quantumDividedPower qᵢ (e D q i) a = 0 ∨ quantumDividedPower qᵢ (f D q i) b = 0 ∨
      quantumFactorial qᵢ (max a b) ≠ 0 := by
  by_cases ha : quantumFactorial qᵢ a = 0
  · exact .inl (quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero ha _)
  by_cases hb : quantumFactorial qᵢ b = 0
  · exact .inr (.inl (quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hb _))
  · exact .inr (.inr (by rcases max_choice a b with h | h <;> rwa [h]))

end QuantizedEnvelopingAlgebra

end TauCeti
