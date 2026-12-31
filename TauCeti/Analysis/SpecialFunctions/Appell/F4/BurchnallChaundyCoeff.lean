/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Coefficients of the Burchnall–Chaundy expansion of Appell's F₄

The Burchnall–Chaundy expansion expresses 𝐅₄(α, β; γ, γ′; x(1-y), y(1-x)) as a series
whose terms are products of two Gauss hypergeometric functions. This file proves the equality of
the coefficients of xᴹ yᴺ on both sides, for all complex parameters. Grouping the terms of
the left side by m+n and applying Chu–Vandermonde gives a single sum, which Euler's
transformation converts into the right side.

## Main results

* `Complex.sum_choose_mul_appellF4Coeff`: the coefficient identity of DLMF 16.16.7.

## References

* J. L. Burchnall and T. W. Chaundy, *Expansions of Appell's double hypergeometric functions*,
  Quart. J. Math. Oxford Ser. **11** (1940), 249–270.
* NIST Digital Library of Mathematical Functions, §16.16, <https://dlmf.nist.gov/16.16>.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Complex

private lemma reflect (b : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (-b - k + 1) = (-1) ^ k * (ascPochhammer ℂ k).eval b :=
  TauCeti.ascPochhammer_eval_neg_sub_add_one b k

private lemma vandermonde_div (u v : ℂ) (j : ℕ) :
    ∑ A ∈ range (j + 1),
      (ascPochhammer ℂ A).eval u / (A ! : ℂ) *
        ((ascPochhammer ℂ (j - A)).eval v / ((j - A)! : ℂ)) =
      (ascPochhammer ℂ j).eval (u + v) / (j ! : ℂ) := by
  rw [← TauCeti.sum_choose_mul_ascPochhammer_eval j (Commute.all u v), sum_div]
  refine sum_congr rfl fun A hA => ?_
  have hAj : A ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hA)
  have H : (j.choose A : ℂ) * (A ! : ℂ) * ((j - A)! : ℂ) = (j ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hAj
  rw [← H]
  have hc : (j.choose A : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hAj).ne'
  field_simp

private lemma choose_div_factorial {n A : ℕ} (h : A ≤ n) :
    (n.choose A : ℂ) / (n ! : ℂ) = 1 / ((A ! : ℂ) * ((n - A)! : ℂ)) := by
  have H : (n.choose A : ℂ) * (A ! : ℂ) * ((n - A)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hc : (n.choose A : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [← H]
  field_simp

private lemma signed_reflection (c : ℂ) {m M : ℕ} (h : m ≤ M) :
    (-1 : ℂ) ^ (M - m) * (ascPochhammer ℂ (M - m)).eval (c + m) =
      (ascPochhammer ℂ (M - m)).eval (1 - c - M) := by
  rw [show (1 : ℂ) - c - M = -(c + m) - ((M - m : ℕ) : ℂ) + 1 by
    rw [Nat.cast_sub h]; ring, reflect]

private lemma inv_gamma_shift (c : ℂ) {m M : ℕ} (h : m ≤ M) :
    (Gamma (c + m))⁻¹ = (ascPochhammer ℂ (M - m)).eval (c + m) * (Gamma (c + M))⁻¹ := by
  rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (c + m) (M - m)]
  congr 3
  rw [Nat.cast_sub h]
  ring

private lemma collect_left (a b c c' : ℂ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1),
      (-1 : ℂ) ^ ((M - m) + (N - n)) * (n.choose (M - m) : ℂ) * (m.choose (N - n) : ℂ) *
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
          (ascPochhammer ℂ (M - m)).eval (c + m) * (ascPochhammer ℂ (N - n)).eval (c' + n) /
          ((m ! : ℂ) * (n ! : ℂ))) =
    ∑ t ∈ range (M + 1),
      (ascPochhammer ℂ (N + t)).eval a * (ascPochhammer ℂ (N + t)).eval b *
        ((ascPochhammer ℂ (M - t)).eval (2 - c - c' - M - N) /
          (((M - t)! : ℂ) * ((N - M + t)! : ℂ) * (t ! : ℂ))) := by
  classical
  let F : ℕ → ℕ → ℂ := fun m n =>
    (-1 : ℂ) ^ ((M - m) + (N - n)) * (n.choose (M - m) : ℂ) * (m.choose (N - n) : ℂ) *
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
        (ascPochhammer ℂ (M - m)).eval (c + m) * (ascPochhammer ℂ (N - n)).eval (c' + n) /
        ((m ! : ℂ) * (n ! : ℂ)))
  let G : ℕ → ℕ → ℂ := fun t A =>
    (ascPochhammer ℂ (N + t)).eval a * (ascPochhammer ℂ (N + t)).eval b *
      ((ascPochhammer ℂ A).eval (1 - c - M) / (A ! : ℂ) *
        ((ascPochhammer ℂ (M - t - A)).eval (1 - c' - N) / ((M - t - A)! : ℂ))) /
      (((N - M + t)! : ℂ) * (t ! : ℂ))
  let S := ((range (M + 1)) ×ˢ (range (N + 1))).filter fun p => N ≤ p.1 + p.2
  let T := ((range (M + 1)) ×ˢ (range (M + 1))).filter fun p => p.2 ≤ M - p.1
  have hleft : ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1), F m n =
      ∑ p ∈ S, F p.1 p.2 := by
    rw [← sum_product']
    symm
    refine sum_subset (filter_subset _ _) fun p hp hpS => ?_
    have hp2 : p.2 ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)
    have : p.1 < N - p.2 := by
      simp only [S, mem_filter, hp, true_and, not_le] at hpS
      omega
    simp [F, Nat.choose_eq_zero_of_lt this]
  -- Reindex each nonzero term by t = m + n - N and A = M - m.
  have hbij : ∑ p ∈ S, F p.1 p.2 = ∑ p ∈ T, G p.1 p.2 := by
    refine sum_bij' (fun p _ => (p.1 + p.2 - N, M - p.1))
      (fun p _ => (M - p.2, (N - M) + p.1 + p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, T, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · intro p hp
      simp only [S, T, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · intro p hp
      simp only [S, mem_filter, mem_product, mem_range] at hp
      ext <;> dsimp <;> omega
    · intro p hp
      simp only [T, mem_filter, mem_product, mem_range] at hp
      ext <;> dsimp <;> omega
    · intro p hp
      rcases p with ⟨m, n⟩
      simp only [S, mem_filter, mem_product, mem_range] at hp
      dsimp only
      have hz : M - m ≤ n := by omega
      have hB : N - n ≤ m := by omega
      have c1 := choose_div_factorial hz
      have c2 := choose_div_factorial hB
      rw [show n - (M - m) = N - M + (m + n - N) by omega] at c1
      rw [show m - (N - n) = m + n - N by omega] at c2
      have r1 := signed_reflection c (show m ≤ M by omega)
      have r2 := signed_reflection c' (show n ≤ N by omega)
      dsimp only [F, G]
      rw [show M - (m + n - N) - (M - m) = N - n by omega,
        show N + (m + n - N) = m + n by omega, ← r1, ← r2, pow_add]
      calc
        _ = ((-1 : ℂ) ^ (M - m) * (ascPochhammer ℂ (M - m)).eval (c + m)) *
            ((-1 : ℂ) ^ (N - n) * (ascPochhammer ℂ (N - n)).eval (c' + n)) *
            ((n.choose (M - m) : ℂ) / (n ! : ℂ)) *
            ((m.choose (N - n) : ℂ) / (m ! : ℂ)) *
            ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b) := by ring
        _ = _ := by rw [c1, c2]; ring
  -- Collect the reindexed terms along each diagonal t.
  have hright : ∑ p ∈ T, G p.1 p.2 =
      ∑ t ∈ range (M + 1), ∑ A ∈ range (M - t + 1), G t A := by
    simp only [T, sum_filter]
    rw [sum_product (range (M + 1)) (range (M + 1))
      (fun p : ℕ × ℕ => if p.2 ≤ M - p.1 then G p.1 p.2 else 0)]
    refine sum_congr rfl fun t _ => ?_
    dsimp only
    rw [← sum_filter]
    congr 1
    ext A
    simp only [mem_filter, mem_range]
    omega
  -- Unfold the local abbreviation F so that the bijections above apply.
  change ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1), F m n = _
  rw [hleft, hbij, hright]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [G]
  rw [← sum_div, ← mul_sum, vandermonde_div,
    show (1 : ℂ) - c - M + (1 - c' - N) = 2 - c - c' - M - N by ring]
  ring

private lemma gauss_coeff_nat (A B : ℂ) (d t : ℕ) :
    (regularizedGaussHGFunSeries A B ((d : ℂ) + 1)).coeff t =
      (ascPochhammer ℂ t).eval A * (ascPochhammer ℂ t).eval B /
        ((t ! : ℂ) * ((d + t)! : ℂ)) := by
  rw [coeff_regularizedGaussHGFunSeries]
  congr 3
  rw [show (d : ℂ) + 1 + t = ((d + t : ℕ) : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial]

private lemma reduced_coeff_of_le (a b c c' : ℂ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1),
      (-1 : ℂ) ^ ((M - m) + (N - n)) * (n.choose (M - m) : ℂ) * (m.choose (N - n) : ℂ) *
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
          (ascPochhammer ℂ (M - m)).eval (c + m) * (ascPochhammer ℂ (N - n)).eval (c' + n) /
          ((m ! : ℂ) * (n ! : ℂ))) =
    ∑ k ∈ range (M + 1),
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) *
        ((ascPochhammer ℂ (M - k)).eval (a + k) * (ascPochhammer ℂ (M - k)).eval (b + k) /
          ((M - k)! : ℂ)) *
        ((ascPochhammer ℂ (N - k)).eval (a + k) * (ascPochhammer ℂ (N - k)).eval (b + k) /
          ((N - k)! : ℂ)) := by
  rw [collect_left a b c c' hMN]
  let C : ℂ := ((N - M : ℕ) : ℂ) + 1
  have hE := sum_coeff_regularizedGaussHGFunSeries_mul_ascPochhammer (a + N) (b + N) C
    (2 - c - c' - M - N) M
  calc
    _ = (ascPochhammer ℂ N).eval a * (ascPochhammer ℂ N).eval b *
        ∑ t ∈ range (M + 1),
          (regularizedGaussHGFunSeries (a + N) (b + N) C).coeff t *
            ((ascPochhammer ℂ (M - t)).eval (2 - c - c' - M - N) / ((M - t)! : ℂ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [C]
      rw [gauss_coeff_nat, TauCeti.ascPochhammer_add_eval a N t,
        TauCeti.ascPochhammer_add_eval b N t]
      ring
    _ = (ascPochhammer ℂ N).eval a * (ascPochhammer ℂ N).eval b *
        ∑ t ∈ range (M + 1),
          (regularizedGaussHGFunSeries (C - (a + N)) (C - (b + N)) C).coeff t *
            ((ascPochhammer ℂ (M - t)).eval ((2 - c - c' - M - N) + (a + N) + (b + N) - C) /
              ((M - t)! : ℂ)) := by rw [hE]
    _ = _ := by
      -- Reverse the order of summation so that the index is the exponent of (1 - z)⁻δ.
      rw [mul_sum, ← sum_range_reflect _ (M + 1)]
      refine sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkN : k ≤ N := hkM.trans hMN
      rw [Nat.add_sub_cancel, show M - (M - k) = k by omega]
      dsimp only [C]
      rw [gauss_coeff_nat,
        show ((N - M : ℕ) : ℂ) + 1 - (a + N) = -(a + k) - ((M - k : ℕ) : ℂ) + 1 by
          rw [Nat.cast_sub hMN, Nat.cast_sub hkM]; ring,
        show ((N - M : ℕ) : ℂ) + 1 - (b + N) = -(b + k) - ((M - k : ℕ) : ℂ) + 1 by
          rw [Nat.cast_sub hMN, Nat.cast_sub hkM]; ring,
        show (2 : ℂ) - c - c' - M - N + (a + N) + (b + N) - (((N - M : ℕ) : ℂ) + 1) =
          a + b - c - c' + 1 by rw [Nat.cast_sub hMN]; ring,
        reflect, reflect, show N - M + (M - k) = N - k by omega]
      have ha := TauCeti.ascPochhammer_add_eval a k (N - k)
      have hb := TauCeti.ascPochhammer_add_eval b k (N - k)
      rw [Nat.add_sub_of_le hkN] at ha hb
      rw [ha, hb]
      have hs : (-1 : ℂ) ^ (M - k) * (-1 : ℂ) ^ (M - k) = 1 := by
        rw [← mul_pow]; simp
      linear_combination
        ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ (N - k)).eval (a + k) *
          (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ (N - k)).eval (b + k) *
          (ascPochhammer ℂ (M - k)).eval (a + k) * (ascPochhammer ℂ (M - k)).eval (b + k) *
          (ascPochhammer ℂ k).eval (a + b - c - c' + 1) /
          (((M - k)! : ℂ) * ((N - k)! : ℂ) * (k ! : ℂ))) * hs

/-- **The coefficients of the Burchnall–Chaundy expansion** (DLMF 16.16.7). For all complex
parameters, the coefficient of `xᴹ yᴺ` in `𝐅₄(a, b; c, c′; x(1-y), y(1-x))` equals the
corresponding coefficient in the series of products of Gauss functions. -/
theorem sum_choose_mul_appellF4Coeff (a b c c' : ℂ) (M N : ℕ) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1),
      (-1 : ℂ) ^ ((M - m) + (N - n)) * (n.choose (M - m) : ℂ) * (m.choose (N - n) : ℂ) *
        appellF4Coeff a b c c' m n =
    ∑ k ∈ range (min M N + 1),
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) *
        ((ascPochhammer ℂ (M - k)).eval (a + k) * (ascPochhammer ℂ (M - k)).eval (b + k) /
          (Gamma (c + M) * ((M - k)! : ℂ))) *
        ((ascPochhammer ℂ (N - k)).eval (a + k) * (ascPochhammer ℂ (N - k)).eval (b + k) /
          (Gamma (c' + N) * ((N - k)! : ℂ))) := by
  wlog hMN : M ≤ N generalizing M N c c'
  · have h := this c' c N M (le_of_not_ge hMN)
    rw [min_comm N M] at h
    rw [sum_comm]
    convert h using 1
    · refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      rw [appellF4Coeff_def, appellF4Coeff_def, Nat.add_comm n m,
        Nat.add_comm (M - m) (N - n)]
      ring
    · refine sum_congr rfl fun k _ => ?_
      rw [show a + b - c' - c + 1 = a + b - c - c' + 1 by ring]
      ring
  · rw [min_eq_left hMN]
    have h := congrArg (fun z : ℂ => z * (Gamma (c + M))⁻¹ * (Gamma (c' + N))⁻¹)
      (reduced_coeff_of_le a b c c' hMN)
    simp only [sum_mul] at h
    convert h using 1
    · refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
      rw [appellF4Coeff_def,
        inv_gamma_shift c (Nat.lt_succ_iff.mp (mem_range.mp hm)),
        inv_gamma_shift c' (Nat.lt_succ_iff.mp (mem_range.mp hn))]
      ring
    · refine sum_congr rfl fun k _ => ?_
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Complex

