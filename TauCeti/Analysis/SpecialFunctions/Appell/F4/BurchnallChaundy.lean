/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Choose.Cast

/-!
# The Burchnall–Chaundy expansion of Appell's `F₄`

For all complex parameters, with `δ = α + β - γ - γ′ + 1`,

```text
𝐅₄(α, β; γ, γ′; x(1 - y), y(1 - x))
    = ∑ₖ (α)ₖ (β)ₖ (δ)ₖ / k! · xᵏ yᵏ 𝐅(α + k, β + k; γ + k; x) 𝐅(α + k, β + k; γ′ + k; y)
```

(DLMF 16.16.7) where `√(‖x‖(1 + ‖y‖)) + √(‖y‖(1 + ‖x‖)) < 1`, in particular on the polydisc
`‖x‖ < 1/5`, `‖y‖ < 1/5`. When `γ′ = α + β - γ + 1` only the term `k = 0` remains, and the left
side is a product of two Gauss functions (DLMF 16.16.6).

Both sides are absolutely convergent double power series in `x` and `y` on that region, and the
expansion is the equality of their coefficients. That equality is a finite identity, valid for all
parameters: on the left the sums along `m + n` fixed are Chu–Vandermonde sums, and what remains is
Euler's transformation of the Gauss series, multiplied by a binomial series.

## Main results

* `Complex.sum_sum_choose_mul_choose_mul_appellF4Coeff`: the equality of the coefficients of
  `x ^ M * y ^ N`.
* `Complex.hasSum_regularizedAppellF4_burchnallChaundy_of_sqrt_add_sqrt_lt_one`: the expansion of
  `𝐅₄` where `√(‖x‖(1 + ‖y‖)) + √(‖y‖(1 + ‖x‖)) < 1`.
* `Complex.hasSum_regularizedAppellF4_burchnallChaundy`,
  `Complex.hasSum_appellF4_burchnallChaundy`: the expansions of `𝐅₄` and `F₄` on
  `Complex.appellF4Polydisc`.
* `Complex.regularizedAppellF4_reduction_16_16_6`, `Complex.appellF4_reduction_16_16_6`: the
  product formulas for `γ′ = α + β - γ + 1`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.16.6 and 16.16.7,
  <https://dlmf.nist.gov/16.16>.
* J. L. Burchnall and T. W. Chaundy, *Expansions of Appell's double hypergeometric functions*,
  Quart. J. Math. Oxford 11 (1940), 249–270.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.12, p. 97.

The finite coefficient identity follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Appell/BurchnallChaundy.lean` (`coefficient_sum`), there for
parameters `γ`, `γ′` that are not nonpositive integers and with the expansion near the origin.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Complex

variable (a b c c' : ℂ)

/-! ### The coefficient identity -/

/-- The contribution of the term of index `(m, n)` of `𝐅₄(α, β; γ, γ′; x(1 - y), y(1 - x))` to the
coefficient of `x ^ M * y ^ N`, for `m ≤ M` and `n ≤ N`. -/
private def bcTerm (M N m n : ℕ) : ℂ :=
  (-1) ^ (M - m + (N - n)) * n.choose (M - m) * m.choose (N - n) * appellF4Coeff a b c c' m n

/-- The contribution of the term of index `k` of the Burchnall–Chaundy expansion to the coefficient
of `x ^ M * y ^ N`, for `k ≤ M` and `k ≤ N`. -/
private def bcCoeff (M N k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
    (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / k ! *
    (regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff (M - k) *
    (regularizedGaussHGFunSeries (a + k) (b + k) (c' + k)).coeff (N - k)

/-- The factor `(α)_N (β)_N / (Γ(γ + M) Γ(γ′ + N) M! N!)` common to both sides of the coefficient
identity for `M ≤ N`. -/
private def bcFactor (M N : ℕ) : ℂ :=
  (ascPochhammer ℂ N).eval a * (ascPochhammer ℂ N).eval b * (Gamma (c + M))⁻¹ *
    (Gamma (c' + N))⁻¹ / (M ! * N !)

/-- The sum of `bcTerm` along `m + n` fixed is a Chu–Vandermonde sum. -/
private theorem sum_bcTerm (t s f : ℕ) :
    ∑ d ∈ range (s + 1), bcTerm a b c c' (t + s) (s + f) (t + d) (s + f - d) =
      (ascPochhammer ℂ (t + s + f)).eval a * (ascPochhammer ℂ (t + s + f)).eval b *
        (ascPochhammer ℂ s).eval (2 - c - c' - (t + s : ℕ) - (s + f : ℕ)) *
        (Gamma (c + (t + s : ℕ)))⁻¹ * (Gamma (c' + (s + f : ℕ)))⁻¹ / (f ! * t ! * s !) := by
  have hv := TauCeti.sum_choose_mul_ascPochhammer_eval s
    (Commute.all (1 - c' - (s + f : ℕ)) (1 - c - (t + s : ℕ)))
  rw [show 1 - c' - (s + f : ℕ) + (1 - c - (t + s : ℕ)) =
    2 - c - c' - (t + s : ℕ) - (s + f : ℕ) by ring] at hv
  rw [← hv, mul_sum, sum_mul, sum_mul, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hd))
  have hc := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (c + (t + d : ℕ)) e
  have hc' := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (c' + (e + f : ℕ)) d
  have hr := TauCeti.ascPochhammer_eval_neg_sub_add_one (c + (t + d : ℕ)) e
  have hr' := TauCeti.ascPochhammer_eval_neg_sub_add_one (c' + (e + f : ℕ)) d
  rw [show -(c + (t + d : ℕ)) - e + 1 = 1 - c - (t + (d + e) : ℕ) by push_cast; ring] at hr
  rw [show -(c' + (e + f : ℕ)) - d + 1 = 1 - c' - (d + e + f : ℕ) by push_cast; ring] at hr'
  rw [show c + (t + d : ℕ) + e = c + (t + (d + e) : ℕ) by push_cast; ring] at hc
  rw [show c' + (e + f : ℕ) + d = c' + (d + e + f : ℕ) by push_cast; ring] at hc'
  rw [bcTerm, show d + e + f - d = e + f by omega, show t + (d + e) - (t + d) = e by omega,
    show d + e + f - (e + f) = d by omega, Nat.add_sub_cancel_left, appellF4Coeff_def, hc, hc',
    hr, hr', show t + d + (e + f) = t + (d + e) + f by ring, Nat.cast_add_choose,
    Nat.cast_add_choose, add_comm t d, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]
  ring

/-- For `M ≤ N` the terms with `m + n < N` vanish, and the others are grouped by `m + n = N + t`. -/
private theorem sum_sum_bcTerm_of_le {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1), bcTerm a b c c' M N m n =
      ∑ t ∈ range (M + 1), ∑ d ∈ range (M - t + 1), bcTerm a b c c' M N (t + d) (N - d) := by
  calc _ = ∑ m ∈ range (M + 1), ∑ d ∈ range (m + 1),
          bcTerm a b c c' M N (d + (m - d)) (N - (m - d)) := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hmM := mem_range.1 hm
        rw [← sum_range_reflect, ← sum_subset (range_mono (by omega : m + 1 ≤ N + 1))]
        · rw [← sum_range_reflect]
          refine sum_congr rfl fun d hd ↦ ?_
          have := mem_range.1 hd
          congr 1; omega
        · intro n hn hn'
          rw [mem_range] at hn hn'
          rw [bcTerm, Nat.choose_eq_zero_of_lt (by omega : m < N - (N + 1 - 1 - n))]
          simp
    _ = _ := by
        rw [sum_range_diag_flip (M + 1) fun t d ↦ bcTerm a b c c' M N (t + d) (N - d)]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 ht))]

/-- The sums along `m + n` fixed, in the form of the left side of
`TauCeti.sum_choose_mul_ascPochhammer_euler`. -/
private theorem sum_bcTerm_eq_bcFactor_mul (t s r : ℕ) :
    ∑ d ∈ range (s + 1), bcTerm a b c c' (t + s) (t + s + r) (t + d) (t + s + r - d) =
      bcFactor a b c c' (t + s) (t + s + r) * (((t + s).choose t : ℂ) *
        (ascPochhammer ℂ t).eval (a + (t + s + r : ℕ)) *
        (ascPochhammer ℂ t).eval (b + (t + s + r : ℕ)) *
        (ascPochhammer ℂ s).eval ((r : ℂ) + 1 + t) *
        (ascPochhammer ℂ s).eval (2 - c - c' - (t + s : ℕ) - (t + s + r : ℕ))) := by
  have hp := (TauCeti.ascPochhammer_add_eval (1 : ℂ) (r + t) s).symm
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, mul_comm,
    show (1 : ℂ) + (r + t : ℕ) = r + 1 + t by push_cast; ring,
    show r + t + s = t + s + r by ring] at hp
  have h := sum_bcTerm a b c c' t s (r + t)
  rw [show s + (r + t) = t + s + r by ring, show t + s + (r + t) = t + s + r + t by ring,
    TauCeti.ascPochhammer_add_eval a, TauCeti.ascPochhammer_add_eval b] at h
  have hne := left_ne_zero_of_mul (hp.trans_ne (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  rw [h, bcFactor, Nat.cast_add_choose, ← hp]
  field_simp [Nat.factorial_ne_zero]

/-- The definition of `bcCoeff`, with the Pochhammer symbols combined. -/
private theorem bcCoeff_add_add (k l r : ℕ) :
    bcCoeff a b c c' (k + l) (k + l + r) k =
      (ascPochhammer ℂ (k + l + r)).eval a * (ascPochhammer ℂ (k + l + r)).eval b *
        ((ascPochhammer ℂ l).eval (a + k) * (ascPochhammer ℂ l).eval (b + k)) *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) * (Gamma (c + (k + l : ℕ)))⁻¹ *
        (Gamma (c' + (k + l + r : ℕ)))⁻¹ / (k ! * l ! * (r + l)!) := by
  rw [show k + l + r = k + (r + l) by ring, bcCoeff, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries,
    TauCeti.ascPochhammer_add_eval a, TauCeti.ascPochhammer_add_eval b,
    show c + k + l = c + (k + l : ℕ) by push_cast; ring,
    show c' + k + (r + l : ℕ) = c' + (k + (r + l) : ℕ) by push_cast; ring]
  ring

/-- The right side of `TauCeti.sum_choose_mul_ascPochhammer_euler`, in reversed order, in terms of
`bcCoeff`. -/
private theorem bcFactor_mul_eq_bcCoeff (k l r : ℕ) :
    bcFactor a b c c' (k + l) (k + l + r) * (((k + l).choose l : ℂ) *
        (ascPochhammer ℂ l).eval (1 - a - (k + l : ℕ)) *
        (ascPochhammer ℂ l).eval (1 - b - (k + l : ℕ)) *
        (ascPochhammer ℂ k).eval ((r : ℂ) + 1 + l) *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1)) =
      bcCoeff a b c c' (k + l) (k + l + r) k := by
  have hp := (TauCeti.ascPochhammer_add_eval (1 : ℂ) (r + l) k).symm
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, mul_comm,
    show (1 : ℂ) + (r + l : ℕ) = r + 1 + l by push_cast; ring,
    show r + l + k = k + l + r by ring] at hp
  have hne := left_ne_zero_of_mul (hp.trans_ne (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
  have hab : (ascPochhammer ℂ l).eval (1 - a - (k + l : ℕ)) *
      (ascPochhammer ℂ l).eval (1 - b - (k + l : ℕ)) =
        (ascPochhammer ℂ l).eval (a + k) * (ascPochhammer ℂ l).eval (b + k) := by
    rw [show 1 - a - (k + l : ℕ) = -(a + k) - l + 1 by push_cast; ring,
      show 1 - b - (k + l : ℕ) = -(b + k) - l + 1 by push_cast; ring,
      TauCeti.ascPochhammer_eval_neg_sub_add_one, TauCeti.ascPochhammer_eval_neg_sub_add_one,
      mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [bcCoeff_add_add, ← hab, bcFactor, ← Nat.choose_symm_add, Nat.cast_add_choose, ← hp]
  field_simp [Nat.factorial_ne_zero]

/-- The coefficient identity for `M ≤ N`. -/
private theorem sum_bcTerm_eq_of_le {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1), bcTerm a b c c' M N m n =
      ∑ k ∈ range (M + 1), bcCoeff a b c c' M N k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have he := TauCeti.sum_choose_mul_ascPochhammer_euler M (a + (M + r : ℕ)) (b + (M + r : ℕ))
    (r + 1) (2 - c - c' - M - (M + r : ℕ))
  rw [show (r : ℂ) + 1 - (a + (M + r : ℕ)) = 1 - a - M by push_cast; ring,
    show (r : ℂ) + 1 - (b + (M + r : ℕ)) = 1 - b - M by push_cast; ring,
    show a + (M + r : ℕ) + (b + (M + r : ℕ)) + (2 - c - c' - M - (M + r : ℕ)) - (r + 1) =
      a + b - c - c' + 1 by push_cast; ring] at he
  rw [sum_sum_bcTerm_of_le (hMN := hMN)]
  refine Eq.trans (sum_congr rfl fun t ht ↦ ?_) ((mul_sum _ _ _).symm.trans
    ((congrArg (bcFactor a b c c' M (M + r) * ·) he).trans ((mul_sum _ _ _).trans ?_)))
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ht))
    rw [Nat.add_sub_cancel_left]
    exact sum_bcTerm_eq_bcFactor_mul a b c c' t s r
  · rw [← sum_flip]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    exact bcFactor_mul_eq_bcCoeff a b c c' k l r

/-- **The coefficient identity of the Burchnall–Chaundy expansion**: for all `M` and `N` and all
parameters, the coefficient of `x ^ M * y ^ N` in `𝐅₄(α, β; γ, γ′; x(1 - y), y(1 - x))` equals that
in `∑ₖ (α)ₖ (β)ₖ (δ)ₖ / k! · xᵏ yᵏ 𝐅(α + k, β + k; γ + k; x) 𝐅(α + k, β + k; γ′ + k; y)`, where
`δ = α + β - γ - γ′ + 1`. -/
theorem sum_sum_choose_mul_choose_mul_appellF4Coeff (M N : ℕ) :
    ∑ m ∈ range (M + 1), ∑ n ∈ range (N + 1), (-1) ^ (M - m + (N - n)) * n.choose (M - m) *
        m.choose (N - n) * appellF4Coeff a b c c' m n =
      ∑ k ∈ range (min M N + 1), (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / k ! *
        (regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff (M - k) *
        (regularizedGaussHGFunSeries (a + k) (b + k) (c' + k)).coeff (N - k) := by
  rcases le_total M N with h | h
  · rw [min_eq_left h]
    exact sum_bcTerm_eq_of_le a b c c' h
  · -- exchange the variables
    rw [min_eq_right h, sum_comm]
    refine Eq.trans (sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_)
      ((sum_bcTerm_eq_of_le a b c' c h).trans (sum_congr rfl fun k _ ↦ ?_))
    · rw [bcTerm, appellF4Coeff_swap, add_comm (M - m)]
      ring
    · rw [bcCoeff, show a + b - c' - c + 1 = a + b - c - c' + 1 by ring]
      ring

/-! ### The expansion -/

section Expansion

variable {a b c c'} {x y : ℂ}

/-- The term of index `M` of `z ^ m * ∑ⱼ f j * z ^ j`, as a power series in `z`. -/
private def shiftTerm (f : ℕ → ℂ) (z : ℂ) (m M : ℕ) : ℂ :=
  if m ≤ M then f (M - m) * z ^ (M - m) * z ^ m else 0

private theorem shiftTerm_of_le (f : ℕ → ℂ) (z : ℂ) {m M : ℕ} (h : m ≤ M) :
    shiftTerm f z m M = f (M - m) * z ^ M := by
  rw [shiftTerm, ite_eq_left h, mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem shiftTerm_of_lt (f : ℕ → ℂ) (z : ℂ) {m M : ℕ} (h : M < m) :
    shiftTerm f z m M = 0 := ite_eq_right h.not_ge

private theorem hasSum_shiftTerm {f : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun j ↦ f j * z ^ j) s)
    (m : ℕ) : HasSum (shiftTerm f z m) (s * z ^ m) :=
  (TauCeti.hasSum_ite_le_sub_iff m).2 (h.mul_right (z ^ m))

private theorem hasSum_norm_shiftTerm {f : ℕ → ℂ} {z : ℂ} {s : ℝ}
    (h : HasSum (fun j ↦ ‖f j‖ * ‖z‖ ^ j) s) (m : ℕ) :
    HasSum (fun M ↦ ‖shiftTerm f z m M‖) (s * ‖z‖ ^ m) := by
  simpa only [shiftTerm, apply_ite norm, norm_mul, norm_pow, norm_zero] using
    (TauCeti.hasSum_ite_le_sub_iff m).2 (h.mul_right (‖z‖ ^ m))

/-- The region of the Burchnall–Chaundy expansion lies in the simplex `‖x‖ + ‖y‖ < 1`. -/
private theorem norm_add_norm_lt_one_of_sqrt
    (h : √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1) : ‖x‖ + ‖y‖ < 1 := by
  have h₁ := Real.sq_sqrt (by positivity : 0 ≤ ‖x‖ * (1 + ‖y‖))
  have h₂ := Real.sq_sqrt (by positivity : 0 ≤ ‖y‖ * (1 + ‖x‖))
  have h₃ := Real.sqrt_nonneg (‖x‖ * (1 + ‖y‖))
  have h₄ := Real.sqrt_nonneg (‖y‖ * (1 + ‖x‖))
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- The left side of the Burchnall–Chaundy expansion as a double power series in `x` and `y`. -/
private theorem regularizedAppellF4_mul_one_sub_eq_tsum
    (h : √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1) :
    regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x)) =
      ∑' q : ℕ × ℕ, (∑ m ∈ range (q.1 + 1), ∑ n ∈ range (q.2 + 1), bcTerm a b c c' q.1 q.2 m n) *
        x ^ q.1 * y ^ q.2 := by
  have hxy := norm_add_norm_lt_one_of_sqrt h
  have hx1 : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have hy1 : ‖y‖ < 1 := by linarith [norm_nonneg x]
  have hb {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
      HasSum (fun j ↦ (-1) ^ j * (n.choose j : ℂ) * z ^ j) ((1 - z) ^ n) := by
    have h := hasSum_ringChoose_mul_pow n (z := -z) (by rwa [norm_neg])
    simp only [Ring.choose_natCast, cpow_natCast, ← sub_eq_add_neg] at h
    exact h.congr_fun fun j ↦ by rw [neg_pow]; ring
  have hb' {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
      HasSum (fun j ↦ ‖(-1) ^ j * (n.choose j : ℂ)‖ * ‖z‖ ^ j) ((1 + ‖z‖) ^ n) := by
    simpa [Ring.choose_natCast] using
      Real.hasSum_ringChoose_mul_pow n (x := ‖z‖) (by rwa [abs_norm])
  have hx (p : ℕ × ℕ) := hasSum_norm_shiftTerm (hb' hx1 p.2) p.1
  have hy (p : ℕ × ℕ) := hasSum_norm_shiftTerm (hb' hy1 p.1) p.2
  have hs := summable_norm_appellF4Coeff a b c c' (x := (‖x‖ * (1 + ‖y‖) : ℝ))
    (y := (‖y‖ * (1 + ‖x‖) : ℝ)) (by
      rwa [mem_appellF4Domain, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)])
  have key := TauCeti.hasSum_mul_mul_tsum_of_summable_norm
    (g := fun p : ℕ × ℕ ↦ appellF4Coeff a b c c' p.1 p.2)
    (fun p ↦ hasSum_shiftTerm (hb hx1 p.2) p.1)
    (fun p ↦ hasSum_shiftTerm (hb hy1 p.1) p.2)
    (fun p ↦ (hx p).summable) (fun p ↦ (hy p).summable)
    (hs.congr fun p ↦ ?_)
    (c := fun q ↦ (∑ m ∈ range (q.1 + 1), ∑ n ∈ range (q.2 + 1), bcTerm a b c c' q.1 q.2 m n) *
        x ^ q.1 * y ^ q.2) fun q ↦ ?_
  · rw [regularizedAppellF4_def, ← key.tsum_eq]
    exact tsum_congr fun p ↦ by rw [mul_pow, mul_pow]; ring
  · rw [(hx p).tsum_eq, (hy p).tsum_eq, norm_mul, norm_mul, norm_pow, norm_pow, norm_real,
      norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_pow, mul_pow]
    ring
  · rw [← sum_product' (f := bcTerm a b c c' q.1 q.2), sum_mul, sum_mul]
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (s := range (q.1 + 1) ×ˢ range (q.2 + 1)) fun p hp ↦ ?_ using 1
    · refine sum_congr rfl fun p hp ↦ ?_
      rw [mem_product, mem_range_succ_iff, mem_range_succ_iff] at hp
      rw [shiftTerm_of_le _ _ hp.1, shiftTerm_of_le _ _ hp.2, bcTerm, pow_add]
      ring
    · rw [mem_product, mem_range_succ_iff, mem_range_succ_iff, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp <;> simp [shiftTerm_of_lt _ _ hp]

/-- Absolute convergence of the right side of the Burchnall–Chaundy expansion, for
`‖x‖ + ‖y‖ < 1`. -/
private theorem summable_norm_burchnallChaundy (h : ‖x‖ + ‖y‖ < 1) :
    Summable fun k : ℕ ↦ ‖(ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
      (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ)‖ *
      ((∑' m, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff m‖ * ‖x‖ ^ m) *
        ‖x‖ ^ k) *
      ((∑' n, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (c' + k)).coeff n‖ * ‖y‖ ^ n) *
        ‖y‖ ^ k) := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between h
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  obtain ⟨A, hA'⟩ := exists_norm_ascPochhammer_mul_tsum_norm_coeff_le a b c (z := x) (ρ := ρ)
    (by linarith) hρ1
  obtain ⟨B, hB'⟩ := exists_norm_ascPochhammer_mul_tsum_norm_coeff_le b a c' (z := y) (ρ := ρ)
    (by linarith) hρ1
  set q := ‖x‖ * ‖y‖ * ((ρ - ‖x‖)⁻¹ * (ρ - ‖y‖)⁻¹) with hq
  have hρx : 0 < ρ - ‖x‖ := by linarith
  have hρy : 0 < ρ - ‖y‖ := by linarith
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hx hy) (by positivity)
  have hq1 : |q| < 1 := by
    rw [abs_of_nonneg hq0, hq, ← mul_inv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith
  have hS (γ z : ℂ) (k : ℕ) : 0 ≤
      ∑' m, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (γ + k)).coeff m‖ * ‖z‖ ^ m :=
    tsum_nonneg fun _ ↦ by positivity
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
    (mul_nonneg (hS c x k) (by positivity))) (mul_nonneg (hS c' y k) (by positivity))) (fun k ↦ ?_)
    ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := ‖a + b - c - c' + 1‖) hq1).summable.mul_left (A * B))
  have hB'' := hB' k
  rw [regularizedGaussHGFunSeries_symm] at hB''
  have hd := TauCeti.norm_eval_ascPochhammer_div_factorial_le (w := a + b - c - c' + 1) le_rfl k
  rw [mul_div_assoc, norm_mul, norm_mul]
  calc _ = (‖(ascPochhammer ℂ k).eval a‖ *
          ∑' m, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff m‖ * ‖x‖ ^ m) *
        (‖(ascPochhammer ℂ k).eval b‖ *
          ∑' n, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (c' + k)).coeff n‖ * ‖y‖ ^ n) *
        ‖(ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ)‖ *
        (‖x‖ ^ k * ‖y‖ ^ k) := by ring
    _ ≤ (A * (ρ - ‖x‖)⁻¹ ^ k) * (B * (ρ - ‖y‖)⁻¹ ^ k) *
        Ring.multichoose ‖a + b - c - c' + 1‖ k * (‖x‖ ^ k * ‖y‖ ^ k) := by
        have hA0 := (mul_nonneg (norm_nonneg _) (hS c x k)).trans (hA' k)
        have hB0 := mul_nonneg (norm_nonneg ((ascPochhammer ℂ k).eval b)) (hS c' y k)
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (hA' k) hB'' hB0 hA0) hd
          (norm_nonneg _) (mul_nonneg hA0 (hB0.trans hB''))) (by positivity)
    _ = _ := by rw [hq, mul_pow, mul_pow, mul_pow]; ring

/-- The right side of the Burchnall–Chaundy expansion as a double power series in `x` and `y`. -/
private theorem hasSum_burchnallChaundy_tsum (h : ‖x‖ + ‖y‖ < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / k ! *
        (regularizedGaussHGFun (a + k) (b + k) (c + k) x * x ^ k) *
        (regularizedGaussHGFun (a + k) (b + k) (c' + k) y * y ^ k))
      (∑' q : ℕ × ℕ, (∑ k ∈ range (min q.1 q.2 + 1), bcCoeff a b c c' q.1 q.2 k) *
        x ^ q.1 * y ^ q.2) := by
  have hx1 : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have hy1 : ‖y‖ < 1 := by linarith [norm_nonneg x]
  have hn (γ : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) := hasSum_norm_shiftTerm (z := z)
    (by simpa only [norm_mul, norm_pow] using
      (summable_norm_regularizedGaussHGFun (a + k) (b + k) (γ + k) hz).hasSum) k
  refine TauCeti.hasSum_mul_mul_tsum_of_summable_norm
    (fun k ↦ hasSum_shiftTerm (hasSum_regularizedGaussHGFun _ _ _ hx1) k)
    (fun k ↦ hasSum_shiftTerm (hasSum_regularizedGaussHGFun _ _ _ hy1) k)
    (fun k ↦ (hn c hx1 k).summable) (fun k ↦ (hn c' hy1 k).summable)
    ((summable_norm_burchnallChaundy (a := a) (b := b) (c := c) (c' := c') h).congr
      fun k ↦ ?_) fun q ↦ ?_
  · rw [(hn c hx1 k).tsum_eq, (hn c' hy1 k).tsum_eq]
  · rw [sum_mul, sum_mul]
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (s := range (min q.1 q.2 + 1)) fun k hk ↦ ?_ using 1
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range_succ_iff, le_min_iff] at hk
      rw [shiftTerm_of_le _ _ hk.1, shiftTerm_of_le _ _ hk.2, bcCoeff]
      ring
    · rw [mem_range_succ_iff, le_min_iff, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk <;> simp [shiftTerm_of_lt _ _ hk]

variable (a b c c')

/-- **The Burchnall–Chaundy expansion** of `𝐅₄` (DLMF 16.16.7), for all parameters, where
`√(‖x‖(1 + ‖y‖)) + √(‖y‖(1 + ‖x‖)) < 1`. -/
theorem hasSum_regularizedAppellF4_burchnallChaundy_of_sqrt_add_sqrt_lt_one
    (h : √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / k ! * x ^ k * y ^ k *
        regularizedGaussHypergeometric (a + k) (b + k) (c + k) x *
        regularizedGaussHypergeometric (a + k) (b + k) (c' + k) y)
      (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
  have hxy := norm_add_norm_lt_one_of_sqrt h
  have hx1 : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have hy1 : ‖y‖ < 1 := by linarith [norm_nonneg x]
  rw [regularizedAppellF4_mul_one_sub_eq_tsum h]
  convert hasSum_burchnallChaundy_tsum (a := a) (b := b) (c := c) (c' := c') hxy using 1
  · funext k
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hx1,
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hy1]
    ring
  · refine tsum_congr fun q ↦ ?_
    simp only [bcTerm, bcCoeff]
    rw [sum_sum_choose_mul_choose_mul_appellF4Coeff]

/-- **The Burchnall–Chaundy expansion** of `𝐅₄` (DLMF 16.16.7), for all parameters, on the polydisc
`‖x‖ < 1/5`, `‖y‖ < 1/5`. -/
theorem hasSum_regularizedAppellF4_burchnallChaundy (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / k ! * x ^ k * y ^ k *
        regularizedGaussHypergeometric (a + k) (b + k) (c + k) x *
        regularizedGaussHypergeometric (a + k) (b + k) (c' + k) y)
      (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) :=
  hasSum_regularizedAppellF4_burchnallChaundy_of_sqrt_add_sqrt_lt_one a b c c'
    (sqrt_add_sqrt_lt_one_of_mem_appellF4Polydisc h)

/-- **The Burchnall–Chaundy expansion** of `F₄` (DLMF 16.16.7) on the polydisc `‖x‖ < 1/5`,
`‖y‖ < 1/5`. If `γ` or `γ′` is a nonpositive integer, both sides are `0` by convention. -/
theorem hasSum_appellF4_burchnallChaundy (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) /
        ((ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval c' * k !) * x ^ k * y ^ k *
        gaussHypergeometric (a + k) (b + k) (c + k) x *
        gaussHypergeometric (a + k) (b + k) (c' + k) y)
      (appellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
  rw [appellF4_def]
  convert (hasSum_regularizedAppellF4_burchnallChaundy a b c c' h).mul_left
    (Gamma c * Gamma c') using 2 with k
  rw [gaussHypergeometric_def, gaussHypergeometric_def, Gamma_eq_Gamma_add_div_ascPochhammer k c,
    Gamma_eq_Gamma_add_div_ascPochhammer k c']
  ring

/-- **Reduction of `𝐅₄` to a product of Gauss functions** for `γ′ = α + β - γ + 1`
(DLMF 16.16.6), for all parameters, on the polydisc `‖x‖ < 1/5`, `‖y‖ < 1/5`. -/
theorem regularizedAppellF4_reduction_16_16_6 (h : (x, y) ∈ appellF4Polydisc) :
    regularizedAppellF4 a b c (a + b - c + 1) (x * (1 - y)) (y * (1 - x)) =
      regularizedGaussHypergeometric a b c x *
        regularizedGaussHypergeometric a b (a + b - c + 1) y := by
  refine (hasSum_regularizedAppellF4_burchnallChaundy a b c (a + b - c + 1) h).unique ?_
  convert hasSum_single 0 fun k hk ↦ ?_ using 1
  · simp
  · rw [show a + b - c - (a + b - c + 1) + 1 = 0 by ring,
      ascPochhammer_ne_zero_eval_zero _ hk]
    simp

/-- **Reduction of `F₄` to a product of Gauss functions** for `γ′ = α + β - γ + 1`
(DLMF 16.16.6), on the polydisc `‖x‖ < 1/5`, `‖y‖ < 1/5`. If `γ` or `γ′` is a nonpositive integer,
both sides are `0` by convention. -/
theorem appellF4_reduction_16_16_6 (h : (x, y) ∈ appellF4Polydisc) :
    appellF4 a b c (a + b - c + 1) (x * (1 - y)) (y * (1 - x)) =
      gaussHypergeometric a b c x * gaussHypergeometric a b (a + b - c + 1) y := by
  rw [appellF4_def, regularizedAppellF4_reduction_16_16_6 a b c h, gaussHypergeometric_def,
    gaussHypergeometric_def]
  ring

end Expansion

end Complex
