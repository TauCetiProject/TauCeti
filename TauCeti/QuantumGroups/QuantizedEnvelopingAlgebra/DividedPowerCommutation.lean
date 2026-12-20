/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

/-!
# Commuting divided powers of `Eᵢ` past divided powers of `Fⱼ`

In `U = QuantizedEnvelopingAlgebra D q` write `qᵢ = q^(dᵢ)`, `Eᵢ^(a)` and `Fᵢ^(b)` for the
quantum divided powers in `qᵢ`, and `[Kᵢ; c choose t]` for the toral binomial in `qᵢ` at
`Kᵢ = K_(dᵢhᵢ)`. This file proves Lusztig's commutation formula

`Eᵢ^(a) Fᵢ^(b) = ∑_{t ≤ min a b} Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`,

whose coefficients are integral, and `Eᵢ^(a) Fⱼ^(b) = Fⱼ^(b) Eᵢ^(a)` for `i ≠ j`. Toral
binomials move past divided powers by shifting their integer parameter.

## Main results

* `toralBinomial_mul_of_k_mul`: if `K_y x = u^N x K_y`, then
  `[K_y; c choose m]_u x = x [K_y; c + N choose m]_u`.
* `toralBinomial_mul_quantumDividedPower_f`, `quantumDividedPower_e_mul_toralBinomial` and their
  simple-coroot versions: the shifts past `Fⱼ^(n)` and `Eⱼ^(n)`.
* `quantumInteger_smul_toralBinomialPolynomial_succ`: the identity
  `[b+1] [K; c choose s+1] = [b-s] [K; c-1 choose s+1] + [K; c-1 choose s] [K; c+b-s choose 1]`.
* `quantumDividedPower_e_mul_quantumDividedPower_f`: Lusztig's formula, when `[a+b]_(qᵢ)! ≠ 0`.
* `quantumDividedPower_e_mul_quantumDividedPower_f_of_ne`: the divided powers of `Eᵢ` and `Fⱼ`
  commute for `i ≠ j`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §6.5.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Corollary 3.1.9.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-! ### An identity of toral binomial polynomials -/

section Polynomial

variable {K : Type*} [Field K]

/-- Peeling the first factor off `[K; c choose s+1]`:
`[K; c choose s+1] = [K; c-1 choose s] (u^c T - u^(-c) T⁻¹) / (u^(s+1) - u^(-(s+1)))`. -/
theorem toralBinomialPolynomial_succ' (u : K) (c : ℤ) (s : ℕ) :
    toralBinomialPolynomial u c (s + 1) = toralBinomialPolynomial u (c - 1) s *
      (C (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (C (u ^ c) * T 1 - C (u ^ (-c)) * T (-1))) := by
  induction s generalizing c with
  | zero => simp [toralBinomialPolynomial_succ]
  | succ s ih =>
    rw [toralBinomialPolynomial_succ, ih, toralBinomialPolynomial_succ (m := s)]
    have h1 : c - 1 - (s : ℤ) = c - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (s : ℤ) - (c - 1) = ((s + 1 : ℕ) : ℤ) - c := by push_cast; ring
    rw [h1, h2]
    push_cast
    ring

/-- The toral binomial identity behind Lusztig's commutation formula:
`[b+1] [K; c choose s+1] = [b-s] [K; c-1 choose s+1] + [K; c-1 choose s] [K; c+b-s choose 1]`,
provided `u^(s+1) ≠ u^(-(s+1))`. -/
theorem quantumInteger_smul_toralBinomialPolynomial_succ {u : K} {s : ℕ}
    (hs : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (b : ℕ) (c : ℤ) :
    C (quantumInteger u ((b : ℤ) + 1)) * toralBinomialPolynomial u c (s + 1) =
      C (quantumInteger u ((b : ℤ) - s)) * toralBinomialPolynomial u (c - 1) (s + 1) +
        toralBinomialPolynomial u (c - 1) s * toralBinomialPolynomial u (c + b - s) 1 := by
  have hu : u ≠ 0 := by
    rintro rfl
    apply hs
    rw [zero_zpow _ (by omega), zero_zpow _ (by omega), sub_zero]
  have hu1 : u - u⁻¹ ≠ 0 := by
    intro h
    have h' : u = u⁻¹ := sub_eq_zero.mp h
    refine hs (sub_eq_zero.mpr ?_)
    rw [zpow_neg, ← inv_zpow, ← h']
  -- `u^(s+1) - u^(-(s+1)) = (u - u⁻¹) [s+1]`
  have hd : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) =
      (u - u⁻¹) * quantumInteger u ((s : ℤ) + 1) := by
    rw [quantumInteger_def, mul_div_cancel₀ _ hu1]
  -- The two scalar identities, for the coefficients of `T` and `T⁻¹`.
  have e1 : quantumInteger u ((b : ℤ) + 1) * u ^ c =
      quantumInteger u ((b : ℤ) - s) * u ^ (c - 1 - s) +
        quantumInteger u ((s : ℤ) + 1) * u ^ (c + b - s) := by
    rw [show (b : ℤ) + 1 = ((b : ℤ) - s) + ((s : ℤ) + 1) by ring, quantumInteger_add]
    rw [show c - 1 - (s : ℤ) = -((s : ℤ) + 1) + c by ring,
      show c + b - (s : ℤ) = ((b : ℤ) - s) + c by ring, zpow_add₀ hu (-((s : ℤ) + 1)) c,
      zpow_add₀ hu ((b : ℤ) - s) c]
    ring
  have e2 : quantumInteger u ((b : ℤ) + 1) * u ^ (-c) =
      quantumInteger u ((b : ℤ) - s) * u ^ ((s : ℤ) - (c - 1)) +
        quantumInteger u ((s : ℤ) + 1) * u ^ (-(c + b - s)) := by
    rw [show (b : ℤ) + 1 = ((s : ℤ) + 1) + ((b : ℤ) - s) by ring, quantumInteger_add]
    rw [show (s : ℤ) - (c - 1) = ((s : ℤ) + 1) + -c by ring,
      show -(c + b - (s : ℤ)) = -((b : ℤ) - s) + -c by ring, zpow_add₀ hu ((s : ℤ) + 1) (-c),
      zpow_add₀ hu (-((b : ℤ) - s)) (-c)]
    ring
  have hinv : (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ * quantumInteger u ((s : ℤ) + 1) =
      (u - u⁻¹)⁻¹ := by
    rw [hd, mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul (hd ▸ hs)), mul_one]
  rw [toralBinomialPolynomial_succ', toralBinomialPolynomial_succ (m := s),
    show (1 : ℕ) = 0 + 1 from rfl, toralBinomialPolynomial_succ, toralBinomialPolynomial_zero]
  simp only [Nat.cast_zero, zero_add, sub_zero, zero_sub, one_mul, zpow_one, zpow_neg_one]
  set d := (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹
  have e1' := congrArg (fun x => C (d * x)) e1
  have e2' := congrArg (fun x => C (d * x)) e2
  simp only [mul_add, ← mul_assoc, hinv] at e1' e2'
  simp only [map_add, map_mul] at e1' e2'
  linear_combination (toralBinomialPolynomial u (c - 1) s * T 1) * e1' -
    (toralBinomialPolynomial u (c - 1) s * T (-1)) * e2'

end Polynomial

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}

/-! ### Moving toral binomials past eigenvectors of `K_y` -/

/-- If `K_y x = u^N x K_y`, then `[K_y; c choose m]_u x = x [K_y; c + N choose m]_u`. -/
theorem toralBinomial_mul_of_k_mul {u : K} {y : Y} {N : ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (h : k D q y * x = u ^ N • (x * k D q y)) (c : ℤ)
    (m : ℕ) : toralBinomial D q u y c m * x = x * toralBinomial D q u y (c + N) m := by
  rcases eq_or_ne u 0 with rfl | hu
  · cases m with
    | zero => simp
    | succ m =>
      rw [toralBinomial_succ, toralBinomial_succ, zero_zpow ((m : ℤ) + 1) (by omega),
        zero_zpow (-((m : ℤ) + 1)) (by omega), sub_zero, inv_zero, zero_smul, zero_smul,
        mul_zero, mul_zero, mul_zero, zero_mul]
  have h' : k D q (-y) * x = u ^ (-N) • (x * k D q (-y)) := by
    have := congrArg (fun z => k D q (-y) * z * k D q (-y)) h
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, k_neg_mul_k, one_mul] at this
    rw [mul_assoc, k_mul_k_neg, mul_one] at this
    rw [this, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hu), one_smul]
  have hf (c : ℤ) (m : ℕ) : (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y)) * x =
      x * (u ^ (c + N - m) • k D q y - u ^ ((m : ℤ) - (c + N)) • k D q (-y)) := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h, h', smul_smul, smul_smul, mul_sub,
      mul_smul_comm, mul_smul_comm, ← zpow_add₀ hu, ← zpow_add₀ hu]
    congr 3 <;> ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [toralBinomial_succ, toralBinomial_succ, mul_assoc, smul_mul_assoc, hf, ← mul_smul_comm,
      ← mul_assoc, ih, mul_assoc]

/-- `[K_y; c choose m] Fⱼ^(n) = Fⱼ^(n) [K_y; c - n⟨αⱼ, y⟩ choose m]`, in the parameter `q`. -/
theorem toralBinomial_mul_quantumDividedPower_f (q' : K) (y : Y) (c : ℤ) (m : ℕ)
    (j : ι) (n : ℕ) :
    toralBinomial D q q y c m * quantumDividedPower q' (f D q j) n =
      quantumDividedPower q' (f D q j) n *
        toralBinomial D q q y (c - n * D.pairing (D.root j) y) m := by
  rw [sub_eq_add_neg]
  refine toralBinomial_mul_of_k_mul ?_ c m
  rw [k_mul_quantumDividedPower_f, ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm]

/-- `Eⱼ^(n) [K_y; c choose m] = [K_y; c - n⟨αⱼ, y⟩ choose m] Eⱼ^(n)`, in the parameter `q`. -/
theorem quantumDividedPower_e_mul_toralBinomial (q' : K) (y : Y) (c : ℤ) (m : ℕ)
    (j : ι) (n : ℕ) :
    quantumDividedPower q' (e D q j) n * toralBinomial D q q y c m =
      toralBinomial D q q y (c - n * D.pairing (D.root j) y) m *
        quantumDividedPower q' (e D q j) n := by
  have hk : k D q y * quantumDividedPower q' (e D q j) n =
      q ^ ((n : ℤ) * D.pairing (D.root j) y) • (quantumDividedPower q' (e D q j) n * k D q y) := by
    rw [k_mul_quantumDividedPower_e, ← zpow_natCast, ← zpow_mul, mul_comm]
  have h := toralBinomial_mul_of_k_mul hk (c - n * D.pairing (D.root j) y) m
  rwa [sub_add_cancel, eq_comm] at h

/-- `[Kᵢ; c choose m] Fⱼ^(n) = Fⱼ^(n) [Kᵢ; c - n aᵢⱼ choose m]`, in the parameter
`qᵢ = q^(dᵢ)`. -/
theorem toralBinomial_simpleTorus_mul_quantumDividedPower_f (q' : K) (c : ℤ) (m : ℕ) (j : ι)
    (n : ℕ) :
    toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) c m *
        quantumDividedPower q' (f D q j) n =
      quantumDividedPower q' (f D q j) n *
        toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) (c - n * D.cartan i j) m := by
  rw [sub_eq_add_neg]
  refine toralBinomial_mul_of_k_mul ?_ c m
  rw [k_mul_quantumDividedPower_f, zpow_neg, zpow_pairing_simpleTorus, ← zpow_neg,
    ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm]

/-- `Eⱼ^(n) [Kᵢ; c choose m] = [Kᵢ; c - n aᵢⱼ choose m] Eⱼ^(n)`, in the parameter
`qᵢ = q^(dᵢ)`. -/
theorem quantumDividedPower_e_mul_toralBinomial_simpleTorus (q' : K) (c : ℤ) (m : ℕ) (j : ι)
    (n : ℕ) :
    quantumDividedPower q' (e D q j) n *
        toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) c m =
      toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) (c - n * D.cartan i j) m *
        quantumDividedPower q' (e D q j) n := by
  have hk : k D q (D.simpleTorus i) * quantumDividedPower q' (e D q j) n =
      (q ^ D.symmetrizer i) ^ ((n : ℤ) * D.cartan i j) •
        (quantumDividedPower q' (e D q j) n * k D q (D.simpleTorus i)) := by
    rw [k_mul_quantumDividedPower_e, zpow_pairing_simpleTorus, ← zpow_natCast, ← zpow_mul,
      mul_comm]
  have h := toralBinomial_mul_of_k_mul hk (c - n * D.cartan i j) m
  rwa [sub_add_cancel, eq_comm] at h

/-- The toral binomial identity of `quantumInteger_smul_toralBinomialPolynomial_succ` in `U`. -/
theorem quantumInteger_smul_toralBinomial_succ {u : K} {s : ℕ}
    (hs : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (y : Y) (b : ℕ) (c : ℤ) :
    quantumInteger u ((b : ℤ) + 1) • toralBinomial D q u y c (s + 1) =
      quantumInteger u ((b : ℤ) - s) • toralBinomial D q u y (c - 1) (s + 1) +
        toralBinomial D q u y (c - 1) s * toralBinomial D q u y (c + b - s) 1 := by
  have h := congrArg (laurentEval (kUnitsHom D q (.ofAdd y)))
    (quantumInteger_smul_toralBinomialPolynomial_succ hs b c)
  simpa only [map_add, map_mul, AlgHom.apply_laurentPolynomial_C, ← Algebra.smul_def,
    ← toralBinomial_def] using h

/-! ### Lusztig's commutation formula -/

section RankOne

variable (i)

local notation "qᵢ" => q ^ D.symmetrizer i

/-- `Eᵢ^(n+1) Fᵢ = Fᵢ Eᵢ^(n+1) + [Kᵢ; -n choose 1] Eᵢ^(n)`, in the parameter `qᵢ`. -/
theorem quantumDividedPower_e_succ_mul_f (n : ℕ) (hn : quantumFactorial qᵢ (n + 1) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) (n + 1) * f D q i =
      f D q i * quantumDividedPower qᵢ (e D q i) (n + 1) +
        toralBinomial D q qᵢ (D.simpleTorus i) (-n) 1 * quantumDividedPower qᵢ (e D q i) n := by
  have h2 :=
    quantumDividedPower_e_mul_toralBinomial_simpleTorus (D := D) (q := q) (i := i) qᵢ n 1 i n
  rw [D.cartan_apply_self, show (n : ℤ) - n * 2 = -n by ring, toralBinomial_one,
    mul_smul_comm, ← simpleK_def, ← simpleKInv_def] at h2
  rw [← h2, ← sub_eq_iff_eq_add', quantumDividedPower_e_succ_mul_f_sub i n hn]

private theorem quantumDividedPower_e_mul_quantumDividedPower_f_aux (a b : ℕ)
    (h : quantumFactorial qᵢ (a + b) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) a * quantumDividedPower qᵢ (f D q i) b =
      ∑ t ∈ range (b + 1), if t ≤ a then
        quantumDividedPower qᵢ (f D q i) (b - t) *
          toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
            quantumDividedPower qᵢ (e D q i) (a - t) else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb : quantumFactorial qᵢ (b + 1) ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
    have hρ := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hb
    specialize ih (quantumFactorial_ne_zero_of_le (by omega) h)
    have hBf (c : ℤ) (t : ℕ) : toralBinomial D q qᵢ (D.simpleTorus i) c t * f D q i =
        f D q i * toralBinomial D q qᵢ (D.simpleTorus i) (c - 2) t := by
      rw [sub_eq_add_neg]
      refine toralBinomial_mul_of_k_mul ?_ c t
      rw [← simpleK_def, simpleK_mul_f, D.cartan_apply_self]
    -- The two families of terms on both sides.
    set h1 : ℕ → QuantizedEnvelopingAlgebra D q := fun t => if t ≤ a then
      quantumInteger qᵢ ((b : ℤ) - t + 1) • (quantumDividedPower qᵢ (f D q i) (b + 1 - t) *
        toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b - 2) t *
          quantumDividedPower qᵢ (e D q i) (a - t)) else 0 with hh1
    set h2 : ℕ → QuantizedEnvelopingAlgebra D q := fun t => if t + 1 ≤ a then
      quantumDividedPower qᵢ (f D q i) (b - t) *
        toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
          toralBinomial D q qᵢ (D.simpleTorus i) (t + 1 - a) 1 *
            quantumDividedPower qᵢ (e D q i) (a - (t + 1)) else 0 with hh2
    have hL : ∀ t ∈ range (b + 1), (if t ≤ a then
        quantumDividedPower qᵢ (f D q i) (b - t) *
          toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
            quantumDividedPower qᵢ (e D q i) (a - t) else 0) * f D q i = h1 t + h2 t := by
      intro t ht
      have ht : t ≤ b := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have hfac : quantumFactorial qᵢ (b - t + 1) ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
      by_cases hta : t ≤ a
      · rcases hta.eq_or_lt with rfl | hlt
        · simp only [hh1, hh2, le_refl, ite_true, show ¬t + 1 ≤ t by omega, ite_false, add_zero,
            Nat.sub_self, quantumDividedPower_zero, mul_one]
          rw [mul_assoc, hBf, ← mul_assoc, quantumDividedPower_mul_self (f D q i) hfac,
            smul_mul_assoc, show b - t + 1 = b + 1 - t by omega, Nat.cast_sub ht]
        · obtain ⟨n, hn⟩ : ∃ n, a - t = n + 1 := ⟨a - t - 1, by omega⟩
          simp only [hh1, hh2, hta, show t + 1 ≤ a by omega, ite_true]
          rw [hn, show a - (t + 1) = n by omega, mul_assoc,
            quantumDividedPower_e_succ_mul_f i n (quantumFactorial_ne_zero_of_le (by omega) h),
            mul_add, ← mul_assoc, mul_assoc _ _ (f D q i), hBf, ← mul_assoc,
            quantumDividedPower_mul_self (f D q i) hfac, smul_mul_assoc, smul_mul_assoc,
            show b - t + 1 = b + 1 - t by omega, Nat.cast_sub ht, ← mul_assoc,
            show (-(n : ℤ)) = t + 1 - a by omega]
      · simp [hh1, hh2, hta, show ¬t < a by omega]
    have hR : ∀ t ∈ range (b + 1 + 1), quantumInteger qᵢ ((b : ℤ) + 1) • (if t ≤ a then
        quantumDividedPower qᵢ (f D q i) (b + 1 - t) *
          toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - (b + 1 : ℕ)) t *
            quantumDividedPower qᵢ (e D q i) (a - t) else 0) =
          (if t ≤ b then h1 t else 0) + (if t = 0 then 0 else h2 (t - 1)) := by
      intro t ht
      have ht : t ≤ b + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rcases t with _ | s
      · simp [hh1]
      by_cases hsa : s + 1 ≤ a
      · have hs : qᵢ ^ ((s : ℤ) + 1) - qᵢ ^ (-((s : ℤ) + 1)) ≠ 0 := fun h0 =>
          quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero
            (quantumFactorial_ne_zero_of_le (m := s + 1) (by omega) h)
            (by rw [quantumInteger_def, h0, zero_div])
        simp only [hh1, hh2, hsa, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [← smul_mul_assoc, ← mul_smul_comm, quantumInteger_smul_toralBinomial_succ hs,
          mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
          show b + 1 - (s + 1) = b - s by omega,
          show 2 * ((s + 1 : ℕ) : ℤ) - a - ((b + 1 : ℕ) : ℤ) - 1 = 2 * s - a - b by push_cast; ring,
          show 2 * ((s + 1 : ℕ) : ℤ) - a - ((b + 1 : ℕ) : ℤ) + b - s = (s : ℤ) + 1 - a by
            push_cast; ring]
        by_cases hsb : s + 1 ≤ b
        · simp only [hsb, ite_true]
          rw [show (b : ℤ) - ((s + 1 : ℕ) : ℤ) + 1 = b - s by push_cast; ring,
            show 2 * ((s + 1 : ℕ) : ℤ) - a - b - 2 = 2 * s - a - b by push_cast; ring]
        · simp only [hsb, ite_false]
          rw [show s = b by omega, sub_self, quantumInteger_zero, zero_smul, zero_add]
      · simp [hh1, hh2, hsa, show ¬s < a by omega]
    refine smul_right_injective _ hρ ?_
    simp only
    rw [← mul_smul_comm, ← quantumDividedPower_mul_self (f D q i) hb, ← mul_assoc, ih, sum_mul,
      sum_congr rfl hL, smul_sum, sum_congr rfl hR, sum_add_distrib, sum_add_distrib,
      sum_range_succ (fun t => if t ≤ b then h1 t else 0),
      sum_range_succ' (fun t => if t = 0 then 0 else h2 (t - 1))]
    simp only [show ¬b + 1 ≤ b by omega, ite_false, add_zero, Nat.succ_ne_zero, ite_true,
      Nat.add_sub_cancel]
    congr 1
    exact sum_congr rfl fun t ht => by simp [Nat.lt_succ_iff.mp (mem_range.mp ht)]

/-- **Lusztig's commutation formula**:
`Eᵢ^(a) Fᵢ^(b) = ∑_{t ≤ min a b} Fᵢ^(b-t) [Kᵢ; 2t-a-b choose t] Eᵢ^(a-t)`, with divided powers
and toral binomials in `qᵢ = q^(dᵢ)`, whenever `[a+b]_(qᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_mul_quantumDividedPower_f (a b : ℕ)
    (h : quantumFactorial qᵢ (a + b) ≠ 0) :
    quantumDividedPower qᵢ (e D q i) a * quantumDividedPower qᵢ (f D q i) b =
      ∑ t ∈ range (min a b + 1), quantumDividedPower qᵢ (f D q i) (b - t) *
        toralBinomial D q qᵢ (D.simpleTorus i) (2 * t - a - b) t *
          quantumDividedPower qᵢ (e D q i) (a - t) := by
  rw [quantumDividedPower_e_mul_quantumDividedPower_f_aux i a b h, ← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  omega

end RankOne

/-- For `i ≠ j` the divided powers of `Eᵢ` and `Fⱼ` commute. -/
theorem quantumDividedPower_e_mul_quantumDividedPower_f_of_ne {j : ι} (hij : i ≠ j) (q' q'' : K)
    (a b : ℕ) :
    quantumDividedPower q' (e D q i) a * quantumDividedPower q'' (f D q j) b =
      quantumDividedPower q'' (f D q j) b * quantumDividedPower q' (e D q i) a := by
  simp only [quantumDividedPower_def]
  exact ((((commute_e_f D q hij).pow_pow a b).smul_left _).smul_right _).eq

end QuantizedEnvelopingAlgebra

end TauCeti
