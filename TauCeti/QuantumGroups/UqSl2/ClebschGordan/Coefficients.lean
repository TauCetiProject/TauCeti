/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

/-!
# Closed formulas for the quantum Clebsch–Gordan highest vectors

Writing `α_i` for the normalized coefficients of the signed ladder tensor highest vectors, for
`j ≤ n` their closed forms are
`α_i = (-δ)^i q^(im - i(i-1)) [n-j+i]_q! [m-i]_q! / ([n-j]_q! [m]_q!)`
when `i ≤ m` and the denominator factorials are nonzero, and equivalently
`α_i = (-δ)^i q^(im - i(i-1)) [n-j+i choose i]_q / [m choose i]_q`.
The latter holds for every `i` whenever `[i]_q! ≠ 0`. These formulas give the coordinates of each
highest vector directly, without iterating its recurrence or assuming a tensor decomposition.

The factorial solution follows A. Virelizier, *Quantum groups*, Section 4.1, printed
page 14. His positive type-1 ladder basis and quantum integers are rescaled to the native
symmetric convention, and the leading coefficient is normalized to one. The right sign
contributes `(-δ)^i`; the left sign cancels in the highest-vector recurrence. Each closed
formula assumes only the quantum factorials needed by its denominators; generic parameters
supply those hypotheses. The zero-tail lemma holds at every parameter.
-/

public noncomputable section

open Finset TauCeti.BialgebraModule TauCeti.UqSl2.LadderModule

namespace TauCeti.UqSl2

variable {q : ℂ}

/-- The normalized Clebsch–Gordan coefficients in factorial form. The bounds ensure that
both descending and ascending factorial indices have their intended integer values. -/
theorem clebschGordanCoeff_eq_quantumFactorial (m n : ℕ) (δ : ℤˣ) {j i : ℕ}
    (hj : j ≤ n) (hi : i ≤ m) (hm : quantumFactorial q m ≠ 0)
    (hnj : quantumFactorial q (n - j) ≠ 0) :
    clebschGordanCoeff q m n δ j i =
      (-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        (quantumFactorial q (n - j + i) * quantumFactorial q (m - i)) /
          (quantumFactorial q (n - j) * quantumFactorial q m) := by
  induction i with
  | zero => simp [hm, hnj]
  | succ i ih =>
    have hden := quantumInteger_ne_zero_of_quantumFactorial_ne_zero
      (k := (m : ℤ) - i) hm (by omega) (by omega)
    have hq0 := ne_zero_of_quantumFactorial_ne_zero (by omega : m ≠ 0) hm
    have hmfac := quantumFactorial_succ q (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at hmfac
    have hnfac := quantumFactorial_succ q (n - j + i)
    have hcastn : ((n - j + i : ℕ) : ℤ) + 1 = (n : ℤ) - j + i + 1 := by omega
    have hcastm : ((m - (i + 1) : ℕ) : ℤ) + 1 = (m : ℤ) - i := by omega
    rw [hcastn] at hnfac
    rw [hcastm] at hmfac
    have hexp : ((i + 1 : ℕ) : ℤ) * m - (i + 1 : ℕ) * ((i + 1 : ℕ) - (1 : ℤ)) =
        ((i : ℤ) * m - i * (i - 1)) + ((m : ℤ) - 2 * i) := by push_cast; ring
    rw [clebschGordanCoeff_succ, ih (by omega),
      show n - j + (i + 1) = n - j + i + 1 by omega, hnfac, hmfac, hexp,
      zpow_add₀ hq0, pow_succ]
    field_simp [hm, hnj, hden]

/-- The normalized coefficients vanish once the left ladder index is exceeded.
This uses the defining division-by-zero convention and holds at every parameter. -/
@[simp] theorem clebschGordanCoeff_eq_zero_of_lt {m n : ℕ} {δ : ℤˣ} {j i : ℕ} (hi : m < i) :
    clebschGordanCoeff q m n δ j i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [clebschGordanCoeff_succ]
    by_cases h : m < i
    · rw [ih h, mul_zero]
    · have him : i = m := by omega
      subst i
      simp

private theorem quantumBinomial_succ_left_eq (q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    quantumBinomial q (n + 1) k * quantumInteger q ((n + 1 - k : ℕ) : ℤ) =
      quantumBinomial q n k * quantumInteger q (n + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have habs := quantumBinomial_succ_right_eq q n k
    have hadd := quantumInteger_add q ((n : ℤ) - k) ((k : ℤ) + 1)
    rw [show (n : ℤ) - k + (k + 1) = n + 1 by ring] at hadd
    rw [quantumBinomial_succ_succ_zpow]
    push_cast at habs ⊢
    rw [show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega]
    linear_combination -q ^ ((n : ℤ) - k) * habs -
      quantumBinomial q n (k + 1) * hadd

private theorem quantumBinomial_cg_num_succ (q : ℂ) (n j i : ℕ) (hj : j ≤ n) :
    quantumBinomial q (n - j + (i + 1)) (i + 1) * quantumInteger q (i + 1) =
      quantumBinomial q (n - j + i) i *
        quantumInteger q ((n : ℤ) - j + i + 1) := by
  have hright := quantumBinomial_succ_right_eq q (n - j + i + 1) i
  have hleft := quantumBinomial_succ_left_eq q (n := n - j + i) (k := i) (by omega)
  rw [show ((n - j + i + 1 : ℕ) : ℤ) - i = (n : ℤ) - j + 1 by omega] at hright
  rw [show ((n - j + i + 1 - i : ℕ) : ℤ) = (n : ℤ) - j + 1 by omega,
    show ((n - j + i : ℕ) : ℤ) + 1 = (n : ℤ) - j + i + 1 by omega] at hleft
  rw [show n - j + (i + 1) = n - j + i + 1 by omega]
  calc
    _ = quantumBinomial q (n - j + i + 1) i *
        quantumInteger q ((n : ℤ) - j + 1) := hright
    _ = _ := hleft

private theorem quantumBinomial_cg_ratio_succ (q : ℂ) (m n j i : ℕ)
    (hi : quantumFactorial q (i + 1) ≠ 0) (hj : j ≤ n) :
    (quantumInteger q ((n : ℤ) - j + i + 1) / quantumInteger q ((m : ℤ) - i)) *
        (quantumBinomial q (n - j + i) i / quantumBinomial q m i) =
      quantumBinomial q (n - j + (i + 1)) (i + 1) /
        quantumBinomial q m (i + 1) := by
  have hiq := quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hi
  have hnum := quantumBinomial_cg_num_succ q n j i hj
  have hden := quantumBinomial_succ_right_eq q m i
  by_cases hmi : quantumInteger q ((m : ℤ) - i) = 0
  · have hbms : quantumBinomial q m (i + 1) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hiq
      rw [hden]
      simpa using mul_eq_zero_of_right (quantumBinomial q m i) hmi
    simp [hmi, hbms]
  by_cases hbmi : quantumBinomial q m i = 0
  · have hbms : quantumBinomial q m (i + 1) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hiq
      rw [hden, hbmi, zero_mul]
    simp [hbmi, hbms]
  have hbms : quantumBinomial q m (i + 1) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    exact (mul_ne_zero hbmi hmi) hden.symm
  calc
    _ = (quantumBinomial q (n - j + i) i *
          quantumInteger q ((n : ℤ) - j + i + 1)) /
        (quantumBinomial q m i * quantumInteger q ((m : ℤ) - i)) := by ring
    _ = (quantumBinomial q (n - j + (i + 1)) (i + 1) *
          quantumInteger q (i + 1)) /
        (quantumBinomial q m (i + 1) * quantumInteger q (i + 1)) := by
          rw [hnum, hden]
    _ = _ := by field_simp

/-- The normalized coefficients satisfy
`α_i = (-δ)^i q^(im - i(i-1)) [n-j+i choose i]_q / [m choose i]_q`.
The nonvanishing of `[i]_q!` is the only genericity needed, and the zero denominator beyond the
left ladder makes the formula valid for every `i`. -/
theorem clebschGordanCoeff_eq_quantumBinomial (m n : ℕ) (δ : ℤˣ) {j i : ℕ}
    (hi : quantumFactorial q i ≠ 0) (hj : j ≤ n) :
    clebschGordanCoeff q m n δ j i =
      (-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        quantumBinomial q (n - j + i) i / quantumBinomial q m i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hifac := quantumFactorial_ne_zero_of_le (Nat.le_succ i) hi
    have hq0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero i) hi
    have hratio := quantumBinomial_cg_ratio_succ q m n j i hi hj
    have hexp : ((i + 1 : ℕ) : ℤ) * m - (i + 1 : ℕ) * ((i + 1 : ℕ) - (1 : ℤ)) =
        ((i : ℤ) * m - i * (i - 1)) + ((m : ℤ) - 2 * i) := by push_cast; ring
    rw [clebschGordanCoeff_succ, ih hifac, hexp, zpow_add₀ hq0, pow_succ]
    calc
      _ = (-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
          ((quantumInteger q ((n : ℤ) - j + i + 1) /
              quantumInteger q ((m : ℤ) - i)) *
            (quantumBinomial q (n - j + i) i / quantumBinomial q m i)) *
          (-(δ : ℂ)) * q ^ ((m : ℤ) - 2 * i) := by ring
      _ = _ := by rw [hratio]; ring

variable [Fact (q ≠ 0)]

/-- An explicit symmetric quantum-binomial formula for the signed tensor highest vector, assuming
only `[j]_q! ≠ 0`. The vector has weight `εδ q^(m+n-2j)` by
`clebschGordanVector_mem_weightSpace`; when `q` is generic and `j ≤ m`, it is also killed by `E`
by `e_smul_clebschGordanVector`. -/
theorem clebschGordanVector_eq_sum_quantumBinomial (m : ℕ) (ε : ℤˣ) (n : ℕ) (δ : ℤˣ)
    {j : ℕ} (hjfac : quantumFactorial q j ≠ 0) (hjn : j ≤ n) :
    clebschGordanVector q m ε n δ j = ∑ i ∈ range (j + 1),
      ((-(δ : ℂ)) ^ i * q ^ ((i : ℤ) * m - i * (i - 1)) *
        quantumBinomial q (n - j + i) i / quantumBinomial q m i) •
          tmul ℂ (UqSl2 q) (vec q m ε i) (vec q n δ (j - i)) := by
  rw [clebschGordanVector_def]
  exact sum_congr rfl fun i hi ↦ by
    have hii : i ≤ j := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [clebschGordanCoeff_eq_quantumBinomial m n δ
      (quantumFactorial_ne_zero_of_le hii hjfac) hjn]

end TauCeti.UqSl2
