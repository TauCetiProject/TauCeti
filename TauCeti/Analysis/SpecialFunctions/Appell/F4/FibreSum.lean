/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.UniformBound
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The fibre sum of Appell's `F₄`

Summing the double series of Appell's `F₄` over `n` with `m` fixed expresses it through Gauss
functions of `y`. With the principal branch `F` of the Gauss function in place of its series, the
**fibre sum**

```text
Φ(α, β; γ, γ′; x, y) = ∑ₘ (α)ₘ (β)ₘ / ((γ)ₘ m!) xᵐ F(α + m, β + m; γ′; y)
```

makes sense also for `‖y‖ ≥ 1`, off the cut `[1, ∞)` of `F`. For `γ ∉ {0, −1, −2, …}` it equals
`F₄(α, β; γ, γ′; x, y)` on the domain `√‖x‖ + √‖y‖ < 1` of the double series. This file shows that
it converges absolutely and locally uniformly, and is analytic in `(x, y)`, on the open set

```text
√‖x‖ + √‖y‖ < √‖1 − y‖,
```

which contains `(0, −t)` for every `t ≥ 0`. So the fibre sum continues `F₄` analytically from the
origin along the negative `y`-axis, beyond the domain of the double series.

These statements about convergence and analyticity need no hypothesis on the parameters. For
`γ = −k` with `k : ℕ` the terms with `m > k` vanish by Lean's convention `1/0 = 0`, and for
`γ′ ∈ {0, −1, −2, …}` the fibre sum is `0`, like Lean's `F(α, β; γ′; ·)`.

## Main definitions

* `Complex.appellF4Fibre`: the fibre sum `Φ`.
* `Complex.appellF4PfaffDomain`: the set `√‖x‖ + √‖y‖ < √‖1 − y‖`.

## Main results

* `Complex.appellF4Fibre_comm`, `Complex.appellF4Fibre_zero_left`,
  `Complex.appellF4Fibre_zero_right`: the symmetry in `α` and `β`, and the values on the axes.
* `Complex.hasSum_appellF4Fibre`, `Complex.appellF4Fibre_eq_appellF4`: on `√‖x‖ + √‖y‖ < 1` the
  fibre sum converges to `F₄`.
* `Complex.summable_norm_appellF4Fibre_of_mem_pfaffDomain`,
  `Complex.hasSumLocallyUniformlyOn_appellF4Fibre_pfaffDomain`,
  `Complex.analyticOnNhd_appellF4Fibre_pfaffDomain`: absolute and locally uniform convergence, and
  analyticity, on `Complex.appellF4PfaffDomain`.
* `Complex.exists_isOpen_analyticOnNhd_appellF4Fibre`: convergence and analyticity on an open set
  containing the segment from `(0, 0)` to `(0, −2)`.

## Implementation notes

Pfaff's transformation writes `xᵐ F(α + m, β + m; γ′; y)` as
`(1 − y)^{−α} Xᵐ F(α + m, γ′ − β − m; γ′; Y)` with `X = x/(1 − y)` and `Y = y/(y − 1)`, and
`(x, y)` satisfies `√‖x‖ + √‖y‖ < √‖1 − y‖` exactly when `y ≠ 1` and `√‖X‖ + √‖Y‖ < 1`. For a
natural number `A ≥ ‖α‖, ‖β‖, ‖γ′ − β‖`, the products `(α)ₘ (α + m)ₙ` and
`(β)ₘ (γ′ − β − m)ₙ` are both at most `(A)ₘ₊ₙ` in norm. So the double series in `X` and `Y` is
dominated by the series of `𝐅₄(A, A; 1, γ′; ·, ·)`, whose absolute convergence is
`Complex.summable_norm_appellF4Coeff`.

## Attribution

The passage to the arguments `x/(1 − y)` and `y/(y − 1)` through Pfaff's transformation of the
fibres follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/GeneralizedHypergeometric/Appell/RegularizedF4.lean` (`appellF4PfaffDomain`,
`regularizedF4PfaffChart_eq_tsum_rows`, `mem_appellF4PfaffDomain_nonpos`). The majorant and the
statements for the fibre sum itself are written for this file.

## References

* NIST *Digital Library of Mathematical Functions*, 15.8.1, <https://dlmf.nist.gov/15.8.E1>, and
  16.13.4, <https://dlmf.nist.gov/16.13.E4>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Def. 3.2.1, p. 80.
-/

public section

open Filter Set
open scoped Nat Topology

namespace Complex

/-! ### The fibre sum -/

/-- The fibre sum `Φ(α, β; γ, γ′; x, y) = ∑ₘ (α)ₘ (β)ₘ / ((γ)ₘ m!) xᵐ F(α + m, β + m; γ′; y)` of
Appell's `F₄`, with `F` the principal branch of the Gauss function. Where the series is not
summable the value is `0`. -/
noncomputable def appellF4Fibre (a b c c' x y : ℂ) : ℂ :=
  ∑' m : ℕ, (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
    ((ascPochhammer ℂ m).eval c * m !) * x ^ m * gaussHypergeometric (a + m) (b + m) c' y

/-- The defining series of `Complex.appellF4Fibre`. -/
theorem appellF4Fibre_def (a b c c' x y : ℂ) :
    appellF4Fibre a b c c' x y =
      ∑' m : ℕ, (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
        ((ascPochhammer ℂ m).eval c * m !) * x ^ m *
          gaussHypergeometric (a + m) (b + m) c' y := (rfl)

/-- **Symmetry in `α` and `β`** of the fibre sum. -/
theorem appellF4Fibre_comm (a b c c' x y : ℂ) :
    appellF4Fibre a b c c' x y = appellF4Fibre b a c c' x y := by
  simp only [appellF4Fibre_def, gaussHypergeometric_def,
    regularizedGaussHypergeometric_comm (a + _), mul_comm ((ascPochhammer ℂ _).eval a)]

/-- At `x = 0` the fibre sum is the Gauss function `F(α, β; γ′; y)`. -/
@[simp]
theorem appellF4Fibre_zero_left (a b c c' y : ℂ) :
    appellF4Fibre a b c c' 0 y = gaussHypergeometric a b c' y := by
  rw [appellF4Fibre_def, tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero, zero_mul]]
  simp

/-- At `y = 0`, for `γ′ ∉ {0, −1, −2, …}`, the fibre sum is the Gauss series `₂F₁(α, β; γ; x)`. -/
theorem appellF4Fibre_zero_right (a b c : ℂ) {c' : ℂ} (hc' : ∀ k : ℕ, c' ≠ -k) (x : ℂ) :
    appellF4Fibre a b c c' x 0 = ₂F₁ a b c x := by
  rw [appellF4Fibre_def, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [gaussHypergeometric_zero _ _ hc', mul_one, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- **The fibre sum on the domain of the double series**: for `γ ∉ {0, −1, −2, …}` and
`√‖x‖ + √‖y‖ < 1`, the fibre sum converges to `F₄(α, β; γ, γ′; x, y)`. -/
theorem hasSum_appellF4Fibre (a b : ℂ) {c : ℂ} (c' : ℂ) {x y : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : (x, y) ∈ appellF4Domain) :
    HasSum (fun m : ℕ => (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
        ((ascPochhammer ℂ m).eval c * m !) * x ^ m * gaussHypergeometric (a + m) (b + m) c' y)
      (appellF4 a b c c' x y) := by
  have h' : (y, x) ∈ appellF4Domain := by simpa only [mem_appellF4Domain, add_comm] using h
  have hy : ‖y‖ < 1 := (mem_appellBidisc.1
    (appellSimplex_subset_appellBidisc (appellF4Domain_subset_appellSimplex h))).2
  rw [appellF4_def, regularizedAppellF4_swap]
  refine ((hasSum_regularizedAppellF4_fiber a b c' c h').mul_left
    (Gamma c * Gamma c')).congr_fun fun m => ?_
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hy,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul hc]
  field [Gamma_ne_zero hc]

/-- For `γ ∉ {0, −1, −2, …}`, the fibre sum is `F₄(α, β; γ, γ′; x, y)` on `√‖x‖ + √‖y‖ < 1`. -/
theorem appellF4Fibre_eq_appellF4 (a b : ℂ) {c : ℂ} (c' : ℂ) {x y : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : (x, y) ∈ appellF4Domain) : appellF4Fibre a b c c' x y = appellF4 a b c c' x y := by
  rw [appellF4Fibre_def]
  exact (hasSum_appellF4Fibre a b c' hc h).tsum_eq

/-! ### The Pfaff domain -/

/-- `√‖x‖ + √‖y‖ < √‖1 − y‖`, the set of the `(x, y)` with `y ≠ 1` whose Pfaff transform
`(x/(1 − y), y/(y − 1))` lies in the domain `√‖X‖ + √‖Y‖ < 1` of `F₄`. -/
def appellF4PfaffDomain : Set (ℂ × ℂ) := {p | √‖p.1‖ + √‖p.2‖ < √‖1 - p.2‖}

/-- Membership in the Pfaff domain is its defining inequality. -/
@[simp] theorem mem_appellF4PfaffDomain {p : ℂ × ℂ} :
    p ∈ appellF4PfaffDomain ↔ √‖p.1‖ + √‖p.2‖ < √‖1 - p.2‖ := (Iff.rfl)

/-- The Pfaff domain is open. -/
theorem isOpen_appellF4PfaffDomain : IsOpen appellF4PfaffDomain :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The Pfaff domain contains the nonpositive `y`-axis. -/
theorem zero_neg_ofReal_mem_appellF4PfaffDomain {t : ℝ} (ht : 0 ≤ t) :
    ((0 : ℂ), -(t : ℂ)) ∈ appellF4PfaffDomain := by
  have h1 : ‖(1 : ℂ) - -(t : ℂ)‖ = 1 + t := by
    rw [sub_neg_eq_add, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [mem_appellF4PfaffDomain, norm_zero, Real.sqrt_zero, zero_add, norm_neg, norm_real,
    Real.norm_of_nonneg ht, h1]
  exact Real.sqrt_lt_sqrt ht (by linarith)

/-- On the Pfaff domain, `y` lies off the cut `[1, ∞)` of the Gauss function. -/
theorem one_sub_mem_slitPlane_of_mem_appellF4PfaffDomain {p : ℂ × ℂ}
    (hp : p ∈ appellF4PfaffDomain) : 1 - p.2 ∈ slitPlane := by
  have h : ‖p.2‖ < ‖1 - p.2‖ := (Real.sqrt_lt_sqrt_iff (norm_nonneg _)).1
    ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans_lt hp)
  refine TauCeti.mem_slitPlane_of_norm_one_sub_lt_one_add ?_
  rw [sub_sub_cancel]
  linarith

/-- The Pfaff transform `(x/(1 − y), y/(y − 1))` maps the Pfaff domain into the domain of `F₄`. -/
theorem div_one_sub_mem_appellF4Domain {p : ℂ × ℂ} (hp : p ∈ appellF4PfaffDomain) :
    (p.1 / (1 - p.2), p.2 / (p.2 - 1)) ∈ appellF4Domain := by
  rw [mem_appellF4PfaffDomain] at hp
  rw [mem_appellF4Domain, norm_div, norm_div, norm_sub_rev p.2, Real.sqrt_div (norm_nonneg _),
    Real.sqrt_div (norm_nonneg _), ← add_div, div_lt_one]
  · exact hp
  · exact (by positivity : 0 ≤ √‖p.1‖ + √‖p.2‖).trans_lt hp

/-! ### Convergence and analyticity on the Pfaff domain -/

/-- The coefficients of the double series in `x/(1 − y)` and `y/(y − 1)` that Pfaff's transformation
of the fibres produces are dominated by those of `𝐅₄(A, A; 1, γ′; ·, ·)`. -/
private theorem norm_fibreWeight_mul_coeff_le {A : ℕ} {a b c c' : ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (hbc : ‖c' - b‖ ≤ A) {K σ : ℝ}
    (hK : ∀ m : ℕ, ‖((ascPochhammer ℂ m).eval c)⁻¹‖ ≤ K * σ ^ m / m !) (m n : ℕ) :
    ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b / ((ascPochhammer ℂ m).eval c * m !) *
        (regularizedGaussHGFunSeries (a + m) (c' - (b + m)) c').coeff n‖ ≤
      K * σ ^ m * ‖appellF4Coeff A A 1 c' m n‖ := by
  have hR (k : ℕ) : ‖(ascPochhammer ℂ k).eval (A : ℂ)‖ = (ascPochhammer ℝ k).eval (A : ℝ) := by
    rw [ascPochhammer_nat_eq_natCast_ascFactorial, ascPochhammer_nat_eq_natCast_ascFactorial,
      norm_natCast]
  have h1 : ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m)‖ ≤
      (ascPochhammer ℝ (m + n)).eval (A : ℝ) := by
    rw [← TauCeti.ascPochhammer_add_eval]
    exact TauCeti.norm_ascPochhammer_eval_le_of_norm_le _ ha
  have h2 : ‖(ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval (c' - (b + m))‖ ≤
      (ascPochhammer ℝ (m + n)).eval (A : ℝ) := by
    rw [TauCeti.ascPochhammer_add_eval, norm_mul]
    have h3 : ‖c' - (b + m)‖ ≤ (A : ℝ) + m := by
      rw [← sub_sub]
      exact (norm_sub_le _ _).trans (by rw [norm_natCast]; gcongr)
    exact mul_le_mul (TauCeti.norm_ascPochhammer_eval_le_of_norm_le _ hb)
      (TauCeti.norm_ascPochhammer_eval_le_of_norm_le _ h3) (norm_nonneg _)
      ((norm_nonneg _).trans (TauCeti.norm_ascPochhammer_eval_le_of_norm_le _ hb))
  calc _ = ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m)‖ *
          ‖(ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval (c' - (b + m))‖ *
          ‖((ascPochhammer ℂ m).eval c)⁻¹‖ * ‖(Gamma (c' + n))⁻¹‖ / (m ! * n !) := by
        rw [coeff_regularizedGaussHGFunSeries]
        simp only [norm_div, norm_mul, norm_inv, norm_natCast]
        ring
    _ ≤ (ascPochhammer ℝ (m + n)).eval (A : ℝ) * (ascPochhammer ℝ (m + n)).eval (A : ℝ) *
          (K * σ ^ m / m !) * ‖(Gamma (c' + n))⁻¹‖ / (m ! * n !) := by
        have := (norm_nonneg _).trans h1
        gcongr
        exact hK m
    _ = _ := by
        rw [appellF4Coeff_def, add_comm (1 : ℂ), Gamma_nat_eq_factorial]
        simp only [norm_div, norm_mul, norm_inv, norm_natCast, hR]
        ring

/-- A term of the fibre sum is dominated by a row of the double series of `𝐅₄(A, A; 1, γ′; ·, ·)`
at radii that bound the Pfaff transform of `(x, y)`. -/
private theorem norm_fibreTerm_le {A : ℕ} {a b c c' : ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (hbc : ‖c' - b‖ ≤ A) {K σ r₁ r₂ : ℝ}
    (hK : ∀ m : ℕ, ‖((ascPochhammer ℂ m).eval c)⁻¹‖ ≤ K * σ ^ m / m !)
    (hr : (((σ * r₁ : ℝ) : ℂ), (r₂ : ℂ)) ∈ appellF4Domain) {x y : ℂ}
    (hx₁ : ‖x / (1 - y)‖ ≤ r₁) (hy₂ : ‖y / (y - 1)‖ ≤ r₂) (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b / ((ascPochhammer ℂ m).eval c * m !) *
        x ^ m * gaussHypergeometric (a + m) (b + m) c' y‖ ≤
      ‖Gamma c'‖ * ‖(1 - y) ^ (-a)‖ *
        (K * ∑' n, ‖appellF4Coeff A A 1 c' m n * ((σ * r₁ : ℝ) : ℂ) ^ m * (r₂ : ℂ) ^ n‖) := by
  have hr₁ : 0 ≤ r₁ := (norm_nonneg _).trans hx₁
  have hr₂ : 0 ≤ r₂ := (norm_nonneg _).trans hy₂
  have hr₂' : r₂ < 1 := by
    simpa [abs_of_nonneg hr₂] using (mem_appellBidisc.1
      (appellSimplex_subset_appellBidisc (appellF4Domain_subset_appellSimplex hr))).2
  have hK0 : 0 < K := zero_lt_one.trans_le (by simpa using hK 0)
  have hσ : 0 ≤ σ := nonneg_of_mul_nonneg_right (a := K)
    ((norm_nonneg _).trans ((hK 1).trans_eq (by simp))) hK0
  -- off the cut plane the principal branch is `0`
  by_cases hy : 1 - y ∉ slitPlane
  · rw [gaussHypergeometric_def, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hy,
      mul_zero, mul_zero, norm_zero]
    positivity
  rw [not_not] at hy
  have hy1 : 1 - y ≠ 0 := slitPlane_ne_zero hy
  set w := (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
    ((ascPochhammer ℂ m).eval c * m !)
  -- Pfaff's transformation of the fibre, expanded in powers of `y / (y - 1)`
  have hsum := (hasSum_regularizedGaussHGFun (a + m) (c' - (b + m)) c'
    (hy₂.trans_lt hr₂')).mul_left (w * (x / (1 - y)) ^ m)
  have hle := hsum.norm_le_of_bounded
    (((summable_norm_appellF4Coeff A A 1 c' hr).prod_factor m).mul_left K).hasSum fun n => ?_
  · rw [tsum_mul_left] at hle
    have hterm : w * x ^ m * gaussHypergeometric (a + m) (b + m) c' y =
        Gamma c' * (1 - y) ^ (-a) * (w * (x / (1 - y)) ^ m *
          regularizedGaussHGFun (a + m) (c' - (b + m)) c' (y / (y - 1))) := by
      rw [gaussHypergeometric_def, regularizedGaussHypergeometric_pfaff _ _ _ hy,
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (hy₂.trans_lt hr₂'),
        neg_add, cpow_add _ _ hy1, cpow_neg _ (m : ℂ), cpow_natCast, div_pow]
      ring
    rw [hterm, norm_mul, norm_mul]
    gcongr
  · calc _ = ‖w * (regularizedGaussHGFunSeries (a + m) (c' - (b + m)) c').coeff n‖ *
          ‖x / (1 - y)‖ ^ m * ‖y / (y - 1)‖ ^ n := by
          simp only [norm_mul, norm_pow]
          ring
      _ ≤ K * σ ^ m * ‖appellF4Coeff A A 1 c' m n‖ * r₁ ^ m * r₂ ^ n := by
          gcongr
          exact norm_fibreWeight_mul_coeff_le ha hb hbc hK m n
      _ = _ := by
          simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr₁,
            Real.norm_of_nonneg hr₂, Real.norm_of_nonneg hσ]
          ring

/-- Near each point of the Pfaff domain, the terms of the fibre sum have a summable majorant. -/
private theorem exists_summable_norm_le (a b c c' : ℂ) {q : ℂ × ℂ}
    (hq : q ∈ appellF4PfaffDomain) :
    ∃ U ∈ 𝓝 q, ∃ u : ℕ → ℝ, Summable u ∧ ∀ m : ℕ, ∀ p ∈ U,
      ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
        ((ascPochhammer ℂ m).eval c * m !) * p.1 ^ m *
          gaussHypergeometric (a + m) (b + m) c' p.2‖ ≤ u m := by
  have hs := one_sub_mem_slitPlane_of_mem_appellF4PfaffDomain hq
  have hs0 := slitPlane_ne_zero hs
  have hs0' : q.2 - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  -- radii `r₁`, `r₂` and `σ > 1` with `(σ r₁, r₂)` in the domain of `F₄`
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ : ℝ, 1 < σ ∧
      (((σ * (‖q.1 / (1 - q.2)‖ + (σ - 1)) : ℝ) : ℂ),
        ((‖q.2 / (q.2 - 1)‖ + (σ - 1) : ℝ) : ℂ)) ∈ appellF4Domain := by
    have hc : Continuous fun σ : ℝ => (((σ * (‖q.1 / (1 - q.2)‖ + (σ - 1)) : ℝ) : ℂ),
        ((‖q.2 / (q.2 - 1)‖ + (σ - 1) : ℝ) : ℂ)) := by fun_prop
    have h1 : ∀ᶠ σ : ℝ in 𝓝 1, (((σ * (‖q.1 / (1 - q.2)‖ + (σ - 1)) : ℝ) : ℂ),
        ((‖q.2 / (q.2 - 1)‖ + (σ - 1) : ℝ) : ℂ)) ∈ appellF4Domain :=
      hc.continuousAt.eventually_mem (isOpen_appellF4Domain.mem_nhds
        (by simpa using div_one_sub_mem_appellF4Domain hq))
    exact ((eventually_mem_nhdsWithin (s := Ioi 1)).and (h1.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨A, hA⟩ := exists_nat_ge (max ‖a‖ (max ‖b‖ ‖c' - b‖))
  rw [max_le_iff, max_le_iff] at hA
  obtain ⟨K, hK0, hK⟩ := exists_norm_inv_ascPochhammer_eval_le c hσ
  have hx : ∀ᶠ p : ℂ × ℂ in 𝓝 q, ‖p.1 / (1 - p.2)‖ < ‖q.1 / (1 - q.2)‖ + (σ - 1) :=
    ContinuousAt.eventually_lt (by fun_prop (disch := assumption)) continuousAt_const
      (by linarith)
  have hy : ∀ᶠ p : ℂ × ℂ in 𝓝 q, ‖p.2 / (p.2 - 1)‖ < ‖q.2 / (q.2 - 1)‖ + (σ - 1) :=
    ContinuousAt.eventually_lt (by fun_prop (disch := assumption)) continuousAt_const
      (by linarith)
  have hpow : ∀ᶠ p : ℂ × ℂ in 𝓝 q, ‖(1 - p.2) ^ (-a)‖ < ‖(1 - q.2) ^ (-a)‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop (disch := assumption)) continuousAt_const
      (by linarith)
  refine ⟨_, hx.and (hy.and hpow), _,
    ((summable_norm_appellF4Coeff A A 1 c' hσr).prod.mul_left K).mul_left
      (‖Gamma c'‖ * (‖(1 - q.2) ^ (-a)‖ + 1)), fun m p hp => ?_⟩
  refine (norm_fibreTerm_le hA.1 hA.2.1 hA.2.2 hK hσr hp.1.le hp.2.1.le m).trans ?_
  gcongr
  exact hp.2.2.le

/-- **Absolute convergence of the fibre sum** where `√‖x‖ + √‖y‖ < √‖1 − y‖`, for all
parameters. -/
theorem summable_norm_appellF4Fibre_of_mem_pfaffDomain (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4PfaffDomain) :
    Summable fun m : ℕ => ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
      ((ascPochhammer ℂ m).eval c * m !) * x ^ m * gaussHypergeometric (a + m) (b + m) c' y‖ := by
  obtain ⟨U, hU, u, hu, hle⟩ := exists_summable_norm_le a b c c' h
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => hle m _ (mem_of_mem_nhds hU)

/-- **Locally uniform convergence of the fibre sum** where `√‖x‖ + √‖y‖ < √‖1 − y‖`, for all
parameters. -/
theorem hasSumLocallyUniformlyOn_appellF4Fibre_pfaffDomain (a b c c' : ℂ) :
    HasSumLocallyUniformlyOn (fun (m : ℕ) (p : ℂ × ℂ) =>
        (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
          ((ascPochhammer ℂ m).eval c * m !) * p.1 ^ m *
            gaussHypergeometric (a + m) (b + m) c' p.2)
      (fun p => appellF4Fibre a b c c' p.1 p.2) appellF4PfaffDomain := by
  refine hasSumLocallyUniformlyOn_of_of_forall_exists_nhds fun q hq => ?_
  obtain ⟨U, hU, u, hu, hle⟩ := exists_summable_norm_le a b c c' hq
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
  simp only [appellF4Fibre_def]
  exact HasSumUniformlyOn.of_norm_le_summable hu hle

/-- **Analyticity of the fibre sum** in `(x, y)` where `√‖x‖ + √‖y‖ < √‖1 − y‖`, for all
parameters. -/
theorem analyticOnNhd_appellF4Fibre_pfaffDomain (a b c c' : ℂ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF4Fibre a b c c' p.1 p.2)
      appellF4PfaffDomain := by
  intro q hq
  obtain ⟨U, hU, u, hu, hle⟩ := exists_summable_norm_le a b c c' hq
  obtain ⟨W, hWU, hW, hqW⟩ := mem_nhds_iff.1 (inter_mem hU (isOpen_appellF4PfaffDomain.mem_nhds hq))
  simp only [appellF4Fibre_def]
  refine TauCeti.analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional hu (fun m => ?_) hW
    (fun m p hp => hle m p (hWU hp).1) q hqW
  have hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => gaussHypergeometric (a + m) (b + m) c' p.2) W :=
    (analyticOnNhd_gaussHypergeometric _ _ _).differentiableOn.comp differentiableOn_snd
      fun p hp => one_sub_mem_slitPlane_of_mem_appellF4PfaffDomain (hWU hp).2
  fun_prop

/-- **The fibre sum along the segment from `(0, 0)` to `(0, −2)`**: it converges and is analytic on
an open set containing this segment. Near the origin, for `γ ∉ {0, −1, −2, …}`, the fibre sum is
`F₄` (`Complex.appellF4Fibre_eq_appellF4`). -/
theorem exists_isOpen_analyticOnNhd_appellF4Fibre (a b c c' : ℂ) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ (∀ t ∈ Icc (0 : ℝ) 2, ((0 : ℂ), -(t : ℂ)) ∈ V) ∧
      (∀ p ∈ V, Summable fun m : ℕ => (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
        ((ascPochhammer ℂ m).eval c * m !) * p.1 ^ m *
          gaussHypergeometric (a + m) (b + m) c' p.2) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF4Fibre a b c c' p.1 p.2) V :=
  ⟨appellF4PfaffDomain, isOpen_appellF4PfaffDomain,
    fun _ ht => zero_neg_ofReal_mem_appellF4PfaffDomain ht.1,
    fun _ hp => (summable_norm_appellF4Fibre_of_mem_pfaffDomain a b c c' hp).of_norm,
    analyticOnNhd_appellF4Fibre_pfaffDomain a b c c'⟩

end Complex
