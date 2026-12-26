/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Buchholz's expansion of Kummer's function in Bessel functions

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z = ∑ (a)ₙ zⁿ / (n! Γ(b + n))` for the
regularized Kummer function and `𝐅(c, z) = Complex.regularizedHGFun 0 {c} z = ∑ zⁿ / (n! Γ(c + n))`
for the regularized `₀F₁`. Buchholz's expansion (DLMF 13.11.3) is

`𝐌(a, b, z) = e^{z/2} ∑ₛ Aₛ (z/2)ˢ 𝐅(b + s, −(b − 2a) z/2)`

with coefficients `A₀ = 1`, `A₁ = 0`, `A₂ = b/2` and
`(n + 1) A_{n+1} = (n + b − 1) A_{n−1} + (2a − b) A_{n−2}` for `n ≥ 2` (DLMF 13.11.4). In this form,
free of branches, it holds for all complex `a`, `b` and `z`. As `(x/2)^ν 𝐅(ν + 1, −x²/4) = J_ν(x)`,
it can be written with the Bessel functions `J_{b−1+s}(√(2z(b − 2a)))`. With principal powers and
square root this needs `−π < arg z + arg (b − 2a) ≤ π`: at `a = 0.2 − 0.5i`, `b = 1.4 + 0.4i`,
`z = −1.2 + 0.3i` the two sides of the Bessel function form are different.

## The proof

The double series `∑ₛ ∑ₖ Aₛ wˢ (q w)ᵏ / (k! Γ(b + s + k))`, with `w = z/2` and `q = 2a − b`,
converges absolutely. Summed over `k` first it is the series of the expansion. Summed along the
antidiagonals `s + k = n` it is `e^{−w} 𝐌(a, b, 2w)`, because

`∑_{s+k=n} Aₛ qᵏ / k! = ∑_{m+r=n} (a)ₘ 2ᵐ / m! · (−1)ʳ (b + m)ᵣ / r!`.

Both sides of this identity satisfy `(n + 2) uₙ₊₂ = (b + n) uₙ + q uₙ₊₁` with `u₀ = 1`, `u₁ = q`.
For the right side only the first-order recursions of `cₘ = (a)ₘ 2ᵐ / m!` and
`v(m, r) = (−1)ʳ (b + m)ᵣ / r!`, the coefficients of `(1 − 2t)^{−a}` and `(1 + t)^{−(b + m)}`, are
used. That recurrence is stated for all sequences with these recursions in an integral domain of
characteristic zero. It is obtained by splitting the weight `n + 1 = m + r` of `uₙ₊₁` between the
two factors.

## Main definitions

* `Complex.buchholzCoeff`: the coefficients `Aₙ`.

## Main results

* `Complex.buchholzCoeff_zero`, `Complex.buchholzCoeff_one`, `Complex.buchholzCoeff_two`,
  `Complex.buchholzCoeff_add_three`, `Complex.add_three_mul_buchholzCoeff`: the recursion.
* `Complex.norm_buchholzCoeff_le`: `‖Aₙ‖ ≤ (1 + ‖b‖ + ‖2a − b‖)ⁿ`.
* `Finset.Nat.natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence`,
  `Finset.Nat.natCast_add_two_mul_sum_antidiagonal_add_two_of_recurrence`: the first-order step
  `(n + 1) uₙ₊₁ = ∑_{m+r=n} (2a − b + m) cₘ v(m + 1, r)` and the three-term recurrence for the sums
  `uₙ = ∑_{m+r=n} cₘ v(m, r)`.
* `Complex.hasSum_regularizedHGFun_buchholz`: Buchholz's expansion, for all `a`, `b`, `z`.
* `Complex.hasSum_regularizedHGFun_buchholz_besselJ`: Buchholz's expansion in the functions
  `J_{b−1+s}`, with principal branches.

## References

* A. B. Olde Daalhuis, Chapter 13 of the NIST Digital Library of Mathematical Functions,
  13.11.3 and 13.11.4, <https://dlmf.nist.gov/13.11>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §6.7.1, pp. 284–285.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Confluent/Series.lean` (`besselExpansionCoeff`, `norm_besselExpansionCoeff_le`,
`regularizedHGFun_eq_besselExpansion`, `regularizedHGFun_besselJ_series`). The proof of the bound
of the coefficients is adapted from there; the proof of the expansion is different.
-/

public section

noncomputable section

open Finset
open scoped Nat Real

namespace Complex

/-! ### The coefficients -/

/-- The coefficients `Aₙ` of Buchholz's expansion (DLMF 13.11.4): `A₀ = 1`, `A₁ = 0`, `A₂ = b/2`
and `(n + 3) Aₙ₊₃ = (n + 1 + b) Aₙ₊₁ + (2a − b) Aₙ`. -/
def buchholzCoeff (a b : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => b / 2
  | n + 3 => (((n : ℂ) + 1 + b) * buchholzCoeff a b (n + 1) + (2 * a - b) * buchholzCoeff a b n) /
      ((n : ℂ) + 3)

/-- `A₀ = 1`. -/
@[simp]
theorem buchholzCoeff_zero (a b : ℂ) : buchholzCoeff a b 0 = 1 := by
  rw [buchholzCoeff]

/-- `A₁ = 0`. -/
@[simp]
theorem buchholzCoeff_one (a b : ℂ) : buchholzCoeff a b 1 = 0 := by
  rw [buchholzCoeff]

/-- `A₂ = b/2`. -/
@[simp]
theorem buchholzCoeff_two (a b : ℂ) : buchholzCoeff a b 2 = b / 2 := by
  rw [buchholzCoeff]

/-- The recursion of the coefficients, solved for `Aₙ₊₃`. -/
theorem buchholzCoeff_add_three (a b : ℂ) (n : ℕ) :
    buchholzCoeff a b (n + 3) =
      ((n + 1 + b) * buchholzCoeff a b (n + 1) + (2 * a - b) * buchholzCoeff a b n) / (n + 3) := by
  rw [buchholzCoeff]

/-- The recursion `(n + 3) Aₙ₊₃ = (n + 1 + b) Aₙ₊₁ + (2a − b) Aₙ` of the coefficients. -/
theorem add_three_mul_buchholzCoeff (a b : ℂ) (n : ℕ) :
    (n + 3) * buchholzCoeff a b (n + 3) =
      (n + 1 + b) * buchholzCoeff a b (n + 1) + (2 * a - b) * buchholzCoeff a b n := by
  rw [buchholzCoeff_add_three, mul_div_cancel₀]
  exact_mod_cast Nat.succ_ne_zero (n + 2)

/-- The coefficients grow at most geometrically: `‖Aₙ‖ ≤ (1 + ‖b‖ + ‖2a − b‖)ⁿ`. -/
theorem norm_buchholzCoeff_le (a b : ℂ) (n : ℕ) :
    ‖buchholzCoeff a b n‖ ≤ (1 + ‖b‖ + ‖2 * a - b‖) ^ n := by
  set M := 1 + ‖b‖ + ‖2 * a - b‖
  have hb := norm_nonneg b
  have hq := norm_nonneg (2 * a - b)
  have hM : 1 ≤ M := by linarith
  induction n using buchholzCoeff.induct with
  | case1 => simp
  | case2 => simpa using zero_le_one.trans hM
  | case3 =>
    rw [buchholzCoeff_two, norm_div, norm_ofNat]
    nlinarith
  | case4 n ih1 ih0 =>
    have hn : ‖(n : ℂ) + 3‖ = n + 3 := by exact_mod_cast norm_natCast (n + 3)
    have hnb : ‖(n : ℂ) + 1 + b‖ ≤ n + 1 + ‖b‖ :=
      (norm_add_le _ _).trans_eq (by congr 1; exact_mod_cast norm_natCast (n + 1))
    rw [buchholzCoeff_add_three, norm_div, hn, div_le_iff₀ (by positivity)]
    calc ‖((n : ℂ) + 1 + b) * buchholzCoeff a b (n + 1) + (2 * a - b) * buchholzCoeff a b n‖
        ≤ ‖(n : ℂ) + 1 + b‖ * ‖buchholzCoeff a b (n + 1)‖ +
            ‖2 * a - b‖ * ‖buchholzCoeff a b n‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (n + 1 + ‖b‖) * M ^ (n + 2) + ‖2 * a - b‖ * M ^ (n + 2) := by
          gcongr
          · exact ih1.trans (pow_le_pow_right₀ hM n.succ.le_succ)
          · exact ih0.trans (pow_le_pow_right₀ hM (Nat.le_add_right n 2))
      _ = (n + M) * M ^ (n + 2) := by ring
      _ ≤ M * (n + 3) * M ^ (n + 2) := by gcongr; nlinarith
      _ = M ^ (n + 3) * (n + 3) := by ring

/-! ### The identity of the antidiagonal sums -/

/-- The sums `uₙ = ∑_{s+k=n} Aₛ eₖ` satisfy `(n + 2) uₙ₊₂ = (b + n) uₙ + (2a − b) uₙ₊₁`, if `e`
satisfies the recursion of `eₖ = (2a − b)ᵏ / k!`. -/
private theorem add_two_mul_sum_antidiagonal_buchholzCoeff (a b : ℂ) {e : ℕ → ℂ}
    (he : ∀ k : ℕ, (k + 1) * e (k + 1) = (2 * a - b) * e k) (n : ℕ) :
    (n + 2) * ∑ p ∈ antidiagonal (n + 2), buchholzCoeff a b p.1 * e p.2 =
      (b + n) * ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * e p.2 +
        (2 * a - b) * ∑ p ∈ antidiagonal (n + 1), buchholzCoeff a b p.1 * e p.2 := by
  -- The factor `n + 2` splits into the indices of `A` and of `e`.
  have h := Nat.natCast_add_one_smul_sum_antidiagonal_succ (R := ℂ)
    (fun p ↦ buchholzCoeff a b p.1 * e p.2) (n + 1)
  have he' (m : ℕ) : ∑ p ∈ antidiagonal m,
      ((p.2 : ℂ) + 1) * (buchholzCoeff a b p.1 * e (p.2 + 1)) =
      (2 * a - b) * ∑ p ∈ antidiagonal m, buchholzCoeff a b p.1 * e p.2 := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ by linear_combination buchholzCoeff a b p.1 * he p.2
  have hA : ∑ p ∈ antidiagonal n, ((p.1 : ℂ) + 2) * (buchholzCoeff a b (p.1 + 2) * e p.2) =
      ∑ p ∈ antidiagonal n, (b + p.1) * (buchholzCoeff a b p.1 * e p.2) +
        ∑ p ∈ antidiagonal n, p.2 * (buchholzCoeff a b p.1 * e p.2) := by
    cases n with
    | zero =>
      simp only [Nat.antidiagonal_zero, sum_singleton, Nat.cast_zero, zero_add, buchholzCoeff_zero,
        buchholzCoeff_two]
      ring
    | succ n =>
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_add, Nat.cast_one, he', Nat.cast_zero, zero_mul, zero_add, add_zero,
        buchholzCoeff_zero, buchholzCoeff_two]
      rw [mul_sum, add_assoc, ← sum_add_distrib]
      congr 1
      · ring
      · refine sum_congr rfl fun p _ ↦ ?_
        linear_combination e p.2 * add_three_mul_buchholzCoeff a b p.1
  have hn : (b + n) * ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * e p.2 =
      ∑ p ∈ antidiagonal n, (b + p.1) * (buchholzCoeff a b p.1 * e p.2) +
        ∑ p ∈ antidiagonal n, p.2 * (buchholzCoeff a b p.1 * e p.2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mem_antidiagonal.1 hp, Nat.cast_add]
    ring
  have hU : ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℂ) + 1) * (buchholzCoeff a b (p.1 + 1) * e p.2) =
      ∑ p ∈ antidiagonal n, ((p.1 : ℂ) + 2) * (buchholzCoeff a b (p.1 + 2) * e p.2) := by
    simp [Nat.sum_antidiagonal_succ, add_assoc, one_add_one_eq_two]
  simp only [smul_eq_mul, he'] at h
  push_cast at h
  linear_combination h + hU + hA - hn

/-- If `(m + 1) cₘ₊₁ = 2 (a + m) cₘ` and `(r + 1) v(m, r + 1) = −(b + m) v(m + 1, r)`, then the sums
`uₙ = ∑_{m+r=n} cₘ v(m, r)` satisfy
`(n + 1) uₙ₊₁ = ∑_{m+r=n} (2a − b + m) cₘ v(m + 1, r)`. -/
theorem _root_.Finset.Nat.natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence {K : Type*}
    [CommRing K] {a b : K} {c : ℕ → K} {v : ℕ → ℕ → K}
    (hc : ∀ m : ℕ, (m + 1) * c (m + 1) = 2 * (a + m) * c m)
    (hv : ∀ m r : ℕ, (r + 1) * v m (r + 1) = -(b + m) * v (m + 1) r) (n : ℕ) :
    (n + 1) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 =
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 := by
  have h := Nat.natCast_add_one_smul_sum_antidiagonal_succ (R := K) (fun p ↦ c p.1 * v p.1 p.2) n
  simp only [smul_eq_mul, ← sum_add_distrib] at h
  rw [h]
  refine sum_congr rfl fun p _ ↦ ?_
  linear_combination v (p.1 + 1) p.2 * hc p.1 + c p.1 * hv p.1 p.2

/-- If `(m + 1) cₘ₊₁ = 2 (a + m) cₘ`, `v(m, 0) = 1` and
`(r + 1) v(m, r + 1) = −(b + m + r) v(m, r)`, as for `cₘ = (a)ₘ 2ᵐ / m!` and
`v(m, r) = (−1)ʳ (b + m)ᵣ / r!`, then the sums `uₙ = ∑_{m+r=n} cₘ v(m, r)` satisfy
`(n + 2) uₙ₊₂ = (b + n) uₙ + (2a − b) uₙ₊₁`. -/
theorem _root_.Finset.Nat.natCast_add_two_mul_sum_antidiagonal_add_two_of_recurrence {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] {a b : K} {c : ℕ → K} {v : ℕ → ℕ → K}
    (hc : ∀ m : ℕ, (m + 1) * c (m + 1) = 2 * (a + m) * c m) (hv₀ : ∀ m, v m 0 = 1)
    (hv₁ : ∀ m r : ℕ, (r + 1) * v m (r + 1) = -(b + m + r) * v m r) (n : ℕ) :
    (n + 2) * ∑ p ∈ antidiagonal (n + 2), c p.1 * v p.1 p.2 =
      (b + n) * ∑ p ∈ antidiagonal n, c p.1 * v p.1 p.2 +
        (2 * a - b) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 := by
  have hv (m r : ℕ) : (r + 1) * v m (r + 1) = -(b + m) * v (m + 1) r := by
    induction r with
    | zero => simpa [hv₀] using hv₁ m 0
    | succ r ih =>
      have h := hv₁ (m + 1) r
      have h' := hv₁ m (r + 1)
      push_cast at h h' ⊢
      refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := K) r) ?_
      linear_combination (r + 1) * h' - (b + m + r + 1) * ih + (b + m) * h
  have hpascal (m r : ℕ) : v (m + 1) (r + 1) + v (m + 1) r = v m (r + 1) := by
    have h := hv₁ (m + 1) r
    push_cast at h
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := K) r) ?_
    linear_combination h - hv m r
  have h₁ : ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 +
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 =
      ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v p.1 p.2 := by
    simp only [Nat.sum_antidiagonal_succ', add_assoc, ← sum_add_distrib, ← mul_add, hpascal, hv₀]
  have h₂ : ∑ p ∈ antidiagonal (n + 1), p.1 * c p.1 * v p.1 p.2 =
      ∑ p ∈ antidiagonal n, 2 * (a + p.1) * c p.1 * v (p.1 + 1) p.2 := by
    simp [Nat.sum_antidiagonal_succ, hc]
  have h₃ : ∑ p ∈ antidiagonal n, 2 * (a + p.1) * c p.1 * v (p.1 + 1) p.2 =
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 +
        (b + n) * ∑ p ∈ antidiagonal n, c p.1 * v p.1 p.2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mem_antidiagonal.1 hp, Nat.cast_add]
    linear_combination c p.1 * (hv p.1 p.2 - hv₁ p.1 p.2)
  have h₄ : ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v p.1 p.2 =
      (2 * a - b) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 +
        ∑ p ∈ antidiagonal (n + 1), p.1 * c p.1 * v p.1 p.2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  have h := Nat.natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence hc hv (n + 1)
  push_cast at h
  linear_combination h + h₁ + h₂ + h₃ + h₄

/-- The identity `∑_{s+k=n} Aₛ (2a − b)ᵏ / k! = ∑_{m+r=n} (a)ₘ 2ᵐ / m! · (−1)ʳ (b + m)ᵣ / r!`. -/
private theorem sum_antidiagonal_buchholzCoeff (a b : ℂ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * ((2 * a - b) ^ p.2 / p.2 !) =
      ∑ p ∈ antidiagonal n, ((ascPochhammer ℂ p.1).eval a * 2 ^ p.1 / p.1 !) *
        ((-1) ^ p.2 * (ascPochhammer ℂ p.2).eval (b + p.1) / p.2 !) := by
  have he (k : ℕ) : ((k : ℂ) + 1) * ((2 * a - b) ^ (k + 1) / (k + 1)!) =
      (2 * a - b) * ((2 * a - b) ^ k / k !) := by
    rw [Nat.natCast_add_one_mul_div_factorial_succ]
    ring
  have hc (m : ℕ) : ((m : ℂ) + 1) * ((ascPochhammer ℂ (m + 1)).eval a * 2 ^ (m + 1) / (m + 1)!) =
      2 * (a + m) * ((ascPochhammer ℂ m).eval a * 2 ^ m / m !) := by
    rw [Nat.natCast_add_one_mul_div_factorial_succ, ascPochhammer_succ_eval]
    ring
  have hv₁ (m r : ℕ) : ((r : ℂ) + 1) *
      ((-1) ^ (r + 1) * (ascPochhammer ℂ (r + 1)).eval (b + m) / (r + 1)!) =
      -(b + m + r) * ((-1) ^ r * (ascPochhammer ℂ r).eval (b + m) / r !) := by
    rw [Nat.natCast_add_one_mul_div_factorial_succ, ascPochhammer_succ_eval]
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [Nat.sum_antidiagonal_succ, sub_eq_neg_add, mul_comm a]
  | more n ih₀ ih₁ =>
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    refine mul_left_cancel₀ hn ((add_two_mul_sum_antidiagonal_buchholzCoeff a b
      (e := fun k ↦ (2 * a - b) ^ k / k !) he n).trans ?_)
    rw [ih₀, ih₁]
    exact (Nat.natCast_add_two_mul_sum_antidiagonal_add_two_of_recurrence
      (c := fun m ↦ (ascPochhammer ℂ m).eval a * 2 ^ m / m !)
      (v := fun m r ↦ (-1) ^ r * (ascPochhammer ℂ r).eval (b + m) / r !) hc (fun m ↦ by simp)
      hv₁ n).symm

/-- The coefficient of `wⁿ` in `e^{−w} 𝐌(a, b, 2w)` is
`Γ(b + n)⁻¹ ∑_{s+k=n} Aₛ (2a − b)ᵏ / k!`. -/
private theorem sum_antidiagonal_regularizedHGFunCoeff (a b : ℂ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, regularizedHGFunCoeff {a} {b} p.1 * 2 ^ p.1 *
        ((-1) ^ p.2 / p.2 !) =
      (Gamma (b + n))⁻¹ *
        ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * ((2 * a - b) ^ p.2 / p.2 !) := by
  rw [sum_antidiagonal_buchholzCoeff, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [regularizedHGFunCoeff_singleton, div_eq_mul_inv _ (_ * _), mul_inv,
    inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + p.1) p.2, add_assoc, ← Nat.cast_add,
    mem_antidiagonal.1 hp]
  ring

/-! ### The expansion -/

/-- The double series of Buchholz's expansion converges absolutely. -/
private theorem summable_buchholz (a b w y : ℂ) :
    Summable fun p : ℕ × ℕ ↦ buchholzCoeff a b p.1 * w ^ p.1 *
      (regularizedHGFunCoeff 0 {b + p.1} p.2 * y ^ p.2) := by
  obtain ⟨C, hC, hΓ⟩ := exists_norm_inv_Gamma_add_natCast_le b one_lt_two
  set M := 1 + ‖b‖ + ‖2 * a - b‖
  refine .of_norm_bounded (((Real.summable_pow_div_factorial (2 * M * ‖w‖)).mul_of_nonneg
    (Real.summable_pow_div_factorial (2 * ‖y‖)) (fun _ ↦ by positivity)
    fun _ ↦ by positivity).mul_left C) fun ⟨s, k⟩ ↦ ?_
  have h : ‖(Gamma (b + s + k))⁻¹‖ ≤ C * 2 ^ (s + k) / s ! := by
    rw [add_assoc, ← Nat.cast_add]
    refine (hΓ (s + k)).trans ?_
    gcongr
    exact Nat.le_add_right s k
  calc _ = ‖buchholzCoeff a b s‖ * ‖w‖ ^ s *
        ((k ! : ℝ)⁻¹ * ‖(Gamma (b + s + k))⁻¹‖ * ‖y‖ ^ k) := by
        simp [mul_comm]
    _ ≤ M ^ s * ‖w‖ ^ s * ((k ! : ℝ)⁻¹ * (C * 2 ^ (s + k) / s !) * ‖y‖ ^ k) := by
        gcongr
        exact norm_buchholzCoeff_le a b s
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, pow_add]; ring

/-- **Buchholz's expansion** of the regularized Kummer function (DLMF 13.11.3), in the form free of
branches: `𝐌(a, b, z) = e^{z/2} ∑ₛ Aₛ (z/2)ˢ 𝐅(b + s, −(b − 2a) z/2)` for all complex `a`, `b` and
`z`, where `𝐅(c, ·)` is the regularized `₀F₁`. -/
theorem hasSum_regularizedHGFun_buchholz (a b z : ℂ) :
    HasSum (fun s : ℕ ↦ exp (z / 2) * buchholzCoeff a b s * (z / 2) ^ s *
        regularizedHGFun 0 {b + s} (-(b - 2 * a) * z / 2))
      (regularizedHGFun {a} {b} z) := by
  set w := z / 2 with hw
  have hy : -(b - 2 * a) * z / 2 = (2 * a - b) * w := by rw [hw]; ring
  -- The coefficient of `wⁿ` in the double series is the one in `e^{-w} 𝐌(a, b, 2w)`.
  have hcoeff (n : ℕ) : ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * w ^ p.1 *
      (regularizedHGFunCoeff 0 {b + p.1} p.2 * ((2 * a - b) * w) ^ p.2) =
      ∑ p ∈ antidiagonal n, regularizedHGFunCoeff {a} {b} p.1 * z ^ p.1 *
        ((-w) ^ p.2 / p.2 !) := by
    have hz : z = 2 * w := by rw [hw]; ring
    trans w ^ n * ((Gamma (b + n))⁻¹ *
      ∑ p ∈ antidiagonal n, buchholzCoeff a b p.1 * ((2 * a - b) ^ p.2 / p.2 !))
    · rw [← mul_assoc, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← mem_antidiagonal.1 hp, regularizedHGFunCoeff_zero_singleton, Nat.cast_add,
        ← add_assoc, mul_pow]
      ring
    · rw [← sum_antidiagonal_regularizedHGFunCoeff, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← mem_antidiagonal.1 hp, hz, neg_pow w, mul_pow, pow_add]
      ring
  have hsum := summable_buchholz a b w ((2 * a - b) * w)
  have hexp : HasSum (fun k : ℕ ↦ (-w) ^ k / k !) (exp (-w)) := by
    simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-w)
  have hKummer := hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z
  -- Summing the double series along the antidiagonals gives `𝐌(a, b, z) e^{-w}`.
  have hdiag := hsum.hasSum.sum_antidiagonal
  simp only [hcoeff] at hdiag
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_regularizedHGFun (a := {a}) (b := {b}) (by simp) z)
    (NormedSpace.norm_expSeries_div_summable (-w))
  rw [hdiag.tsum_eq, hKummer.tsum_eq, hexp.tsum_eq] at hprod
  -- Summing it over `k` first gives the series of the statement.
  have hrow := hsum.hasSum.prod_fiberwise fun s ↦
    (hasSum_regularizedHGFun (a := 0) (b := {b + (s : ℂ)}) (by simp)
      ((2 * a - b) * w)).mul_left (buchholzCoeff a b s * w ^ s)
  rw [← hprod] at hrow
  convert hrow.mul_left (exp w) using 1
  · simp only [hy, mul_assoc]
  · rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **Buchholz's expansion** of the regularized Kummer function in Bessel functions (DLMF 13.11.3),
with principal powers and square root:
`𝐌(a, b, z) = e^{z/2} ∑ₛ Aₛ (b − 2a)^{(1−b−s)/2} (z/2)^{(1−b+s)/2} J_{b−1+s}(√(2z(b − 2a)))`
for `z ≠ 0`, `b ≠ 2a` and `−π < arg z + arg (b − 2a) ≤ π`. See
`Complex.hasSum_regularizedHGFun_buchholz` for the form without these conditions. -/
theorem hasSum_regularizedHGFun_buchholz_besselJ {a b z : ℂ} (hz : z ≠ 0) (hab : b ≠ 2 * a)
    (harg : z.arg + (b - 2 * a).arg ∈ Set.Ioc (-π) π) :
    HasSum (fun s : ℕ ↦ exp (z / 2) * buchholzCoeff a b s *
        (b - 2 * a) ^ ((1 - b - s) / 2) * (z / 2) ^ ((1 - b + s) / 2) *
        besselJ (b - 1 + s) ((2 * z * (b - 2 * a)) ^ (1 / 2 : ℂ)))
      (regularizedHGFun {a} {b} z) := by
  refine (hasSum_regularizedHGFun_buchholz a b z).congr_fun fun s ↦ ?_
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hc : b - 2 * a ≠ 0 := sub_ne_zero.2 hab
  have h4 : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) ^ 2 by norm_num, one_div, sq_cpow_two_inv (by norm_num),
      ofReal_ofNat]
  have hsqrt : (2 * z * (b - 2 * a)) ^ (1 / 2 : ℂ) = 2 * (z / 2 * (b - 2 * a)) ^ (1 / 2 : ℂ) := by
    rw [show 2 * z * (b - 2 * a) = 4 * (z / 2 * (b - 2 * a)) by ring, ofNat_mul_cpow, h4]
  have hcc : (b - 2 * a) ^ ((1 - b - s) / 2) * (b - 2 * a) ^ ((b - 1 + s) / 2) = 1 := by
    rw [← cpow_add _ _ hc, show (1 - b - s) / 2 + (b - 1 + s) / 2 = (0 : ℂ) by ring, cpow_zero]
  have hww : (z / 2) ^ ((1 - b + s) / 2) * (z / 2) ^ ((b - 1 + s) / 2) = (z / 2) ^ s := by
    rw [← cpow_add _ _ hw, show (1 - b + s) / 2 + (b - 1 + s) / 2 = (s : ℂ) by ring, cpow_natCast]
  rw [hsqrt, besselJ_two_mul_cpow_one_div_two, mul_cpow (by rwa [arg_div_ofNat]),
    show b - 1 + s + 1 = b + s by ring,
    show -(z / 2 * (b - 2 * a)) = -(b - 2 * a) * z / 2 by ring]
  linear_combination exp (z / 2) * buchholzCoeff a b s *
      regularizedHGFun 0 {b + s} (-(b - 2 * a) * z / 2) *
    ((z / 2) ^ ((1 - b + s) / 2) * (z / 2) ^ ((b - 1 + s) / 2) * hcc + hww)

end Complex
