/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.UniformBound
import TauCeti.Analysis.SpecialFunctions.Pochhammer

/-!
# Joint holomorphy of the Appell series

The four regularized Appell series `𝐅₁`, `𝐅₂`, `𝐅₃` and `𝐅₄` (DLMF 16.13.1–16.13.4) are jointly
analytic in all their parameters and both variables, on the product of the whole parameter space
with their domains of convergence: the bidisc `max(‖x‖, ‖y‖) < 1` for `𝐅₁` and `𝐅₃`, the simplex
`‖x‖ + ‖y‖ < 1` for `𝐅₂`, and `√‖x‖ + √‖y‖ < 1` for `𝐅₄`. In particular, for fixed parameters,
each series is analytic in `(x, y)` on its domain. No hypothesis on the parameters is needed: the
reciprocal Gamma factors of the regularized coefficients are entire.

## Main results

* `Complex.analyticOnNhd_uncurry_regularizedAppellF1Series`,
  `Complex.analyticOnNhd_uncurry_regularizedAppellF2Series`,
  `Complex.analyticOnNhd_uncurry_regularizedAppellF3Series`,
  `Complex.analyticOnNhd_uncurry_regularizedAppellF4`: joint analyticity in the parameters,
  collected in a vector `Fin k → ℂ`, and the variables.
* `Complex.differentiableOn_regularizedAppellF1Series`,
  `Complex.differentiableOn_regularizedAppellF2Series`,
  `Complex.differentiableOn_regularizedAppellF3Series`,
  `Complex.differentiableOn_regularizedAppellF4`: the same as joint holomorphy.
* `Complex.analyticOnNhd_regularizedAppellF1Series`,
  `Complex.analyticOnNhd_regularizedAppellF2Series`,
  `Complex.analyticOnNhd_regularizedAppellF3Series`,
  `Complex.analyticOnNhd_regularizedAppellF4`: analyticity in `(x, y)` for fixed parameters.

## Implementation notes

Near a point with parameters `p₀` and variables `(x₀, y₀)`, choose `t > 1` and radii
`r₁ > ‖x₀‖`, `r₂ > ‖y₀‖` with `(t r₁, t r₂)` still in the domain, and a natural number `M` above
the norms of the parameters near `p₀`. A Pochhammer symbol `(a)ₖ` with `‖a‖ ≤ M` is at most
`(M)ₖ`, and `‖1/Γ(c + k)‖ ≤ C tᵏ / k!` uniformly for `‖c‖ ≤ M`
(`Complex.exists_norm_inv_Gamma_add_natCast_le_of_norm_le`). So the coefficients are dominated,
uniformly near `p₀`, by a constant times `t^(m+n)` times the coefficients of the same series at
the parameters `M` (upper) and `1` (lower), whose series converges absolutely at `(t r₁, t r₂)`
by `Complex.summable_norm_appellF1Coeff` and its analogues. Joint analyticity then follows from
`Complex.analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le`.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, §3.2, p. 80.
* NIST *Digital Library of Mathematical Functions*, 16.13.1–16.13.4,
  <https://dlmf.nist.gov/16.13>.
-/

public section

open Set
open scoped Nat

namespace Complex

/-! ### Comparison of the coefficients -/

/-- A Pochhammer symbol `(a)ₖ` with `‖a‖ ≤ M` is at most `(M)ₖ` in norm. -/
private theorem norm_ascPochhammer_le {M : ℕ} {a : ℂ} (ha : ‖a‖ ≤ M) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ ‖(ascPochhammer ℂ k).eval (M : ℂ)‖ := by
  rw [ascPochhammer_nat_eq_natCast_ascFactorial, norm_natCast]
  exact TauCeti.norm_ascPochhammer_eval_le_ascFactorial k ha

/-- The uniform bound for `1/Γ(c + k)`, as a comparison with `1/Γ(1 + k) = 1/k!`. -/
private theorem norm_inv_Gamma_le {C σ : ℝ} {R : ℝ}
    (hΓ : ∀ s : ℂ, ‖s‖ ≤ R → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n !) {c : ℂ}
    (hc : ‖c‖ ≤ R) (k : ℕ) : ‖(Gamma (c + k))⁻¹‖ ≤ C * σ ^ k * ‖(Gamma (1 + k))⁻¹‖ := by
  rw [add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  simpa only [norm_inv, norm_natCast, div_eq_mul_inv] using hΓ c hc k

/-! ### A criterion for joint analyticity -/

/-- If `(x, y) ∈ D` for an open `D`, then some `t > 1` keeps
`(t (‖x‖ + (t - 1)), t (‖y‖ + (t - 1)))` in `D`. -/
private theorem exists_one_lt_mem {D : Set (ℂ × ℂ)} (hD : IsOpen D) {u v : ℝ}
    (h : ((u : ℂ), (v : ℂ)) ∈ D) :
    ∃ t : ℝ, 1 < t ∧ (((t * (u + (t - 1)) : ℝ) : ℂ), ((t * (v + (t - 1)) : ℝ) : ℂ)) ∈ D := by
  set g : ℝ → ℂ × ℂ := fun t => (((t * (u + (t - 1)) : ℝ) : ℂ), ((t * (v + (t - 1)) : ℝ) : ℂ))
  have hg : Continuous g := by fun_prop
  have h1 : g 1 ∈ D := by simpa [g] using h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hD.preimage hg) 1 h1
  refine ⟨1 + ε / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

/-- **Joint analyticity of a parametrised Appell-type double series.** Let `D` be an open domain
whose membership depends only on the norms of the variables, `c p m n` coefficients entire in
the parameter vector `p`, and `d M` comparison coefficients whose double series converges
absolutely on `D`. If for all `M` and `σ > 1`, `‖c p m n‖ ≤ K σ^(m+n) ‖d M m n‖` whenever
`‖p‖ ≤ M`, then `∑ c p m n xᵐ yⁿ` is jointly analytic on the whole parameter space times `D`. -/
private theorem analyticOnNhd_of_norm_le {k : ℕ} {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    (hnorm : ∀ x y : ℂ, (x, y) ∈ D → ((‖x‖ : ℂ), (‖y‖ : ℂ)) ∈ D)
    {c : (Fin k → ℂ) → ℕ → ℕ → ℂ} (hc : ∀ m n, Differentiable ℂ fun p => c p m n)
    (d : ℕ → ℕ → ℕ → ℂ)
    (hd : ∀ M : ℕ, ∀ x y : ℂ, (x, y) ∈ D →
      Summable fun q : ℕ × ℕ => ‖d M q.1 q.2 * x ^ q.1 * y ^ q.2‖)
    (hle : ∀ M : ℕ, ∀ σ : ℝ, 1 < σ → ∃ K : ℝ, ∀ p : Fin k → ℂ, ‖p‖ ≤ M → ∀ m n,
      ‖c p m n‖ ≤ K * σ ^ (m + n) * ‖d M m n‖) :
    AnalyticOnNhd ℂ (fun z : (Fin k → ℂ) × ℂ × ℂ =>
      ∑' q : ℕ × ℕ, c z.1 q.1 q.2 * z.2.1 ^ q.1 * z.2.2 ^ q.2) (univ ×ˢ D) := by
  rintro ⟨p₀, x₀, y₀⟩ ⟨-, h⟩
  obtain ⟨t, ht, htD⟩ := exists_one_lt_mem hD (hnorm x₀ y₀ h)
  set r₁ := ‖x₀‖ + (t - 1)
  set r₂ := ‖y₀‖ + (t - 1)
  have : 0 ≤ r₁ := by positivity
  have : 0 ≤ r₂ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (‖p₀‖ + 1)
  obtain ⟨K, hK⟩ := hle M t ht
  -- the majorant `K t^(m+n) ‖d M m n‖ r₁ᵐ r₂ⁿ` is `K` times the comparison series at
  -- `(t r₁, t r₂)`
  have hsum : Summable fun q : ℕ × ℕ =>
      K * t ^ (q.1 + q.2) * ‖d M q.1 q.2‖ * r₁ ^ q.1 * r₂ ^ q.2 := by
    refine ((hd M _ _ htD).mul_left K).congr fun q => ?_
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t * r₁),
      Real.norm_of_nonneg (by positivity : 0 ≤ t * r₂)]
    rw [mul_pow, mul_pow, pow_add]
    ring
  refine analyticOnNhd_tsum_mul_pow_mul_pow_of_norm_le Metric.isOpen_ball
    (fun q => (hc q.1 q.2).differentiableOn) (fun q p hp => hK p ?_ q.1 q.2) hsum (p₀, x₀, y₀)
    ⟨Metric.mem_ball_self one_pos, lt_add_of_pos_right _ (by linarith),
      lt_add_of_pos_right _ (by linarith)⟩
  have := norm_le_insert' p p₀
  rw [Metric.mem_ball, dist_eq_norm] at hp
  linarith

/-! ### The four Appell series -/

/-- Pochhammer symbols of a coordinate of the parameter vector are entire in the parameters. -/
private theorem differentiable_ascPochhammer_eval_apply {k : ℕ} (i : Fin k) (n : ℕ) :
    Differentiable ℂ fun p : Fin k → ℂ => (ascPochhammer ℂ n).eval (p i) :=
  (Polynomial.differentiable _).comp (differentiable_apply i)

/-- `1/Γ` of a shifted coordinate of the parameter vector is entire in the parameters. -/
private theorem differentiable_inv_Gamma_apply {k : ℕ} (i : Fin k) (n : ℕ) :
    Differentiable ℂ fun p : Fin k → ℂ => (Gamma (p i + n))⁻¹ :=
  differentiable_one_div_Gamma.comp ((differentiable_apply i).add_const _)

/-- The coefficients of `𝐅₁` are entire in the parameters. -/
private theorem differentiable_appellF1Coeff (m n : ℕ) :
    Differentiable ℂ fun p : Fin 4 → ℂ => appellF1Coeff (p 0) (p 1) (p 2) (p 3) m n := by
  simp only [appellF1Coeff_def]
  have := differentiable_ascPochhammer_eval_apply (k := 4)
  have := differentiable_inv_Gamma_apply (k := 4)
  fun_prop

/-- The coefficients of `𝐅₂` are entire in the parameters. -/
private theorem differentiable_appellF2Coeff (m n : ℕ) :
    Differentiable ℂ fun p : Fin 5 → ℂ => appellF2Coeff (p 0) (p 1) (p 2) (p 3) (p 4) m n := by
  simp only [appellF2Coeff_def]
  have := differentiable_ascPochhammer_eval_apply (k := 5)
  have := differentiable_inv_Gamma_apply (k := 5)
  fun_prop

/-- The coefficients of `𝐅₃` are entire in the parameters. -/
private theorem differentiable_appellF3Coeff (m n : ℕ) :
    Differentiable ℂ fun p : Fin 5 → ℂ => appellF3Coeff (p 0) (p 1) (p 2) (p 3) (p 4) m n := by
  simp only [appellF3Coeff_def]
  have := differentiable_ascPochhammer_eval_apply (k := 5)
  have := differentiable_inv_Gamma_apply (k := 5)
  fun_prop

/-- The coefficients of `𝐅₄` are entire in the parameters. -/
private theorem differentiable_appellF4Coeff (m n : ℕ) :
    Differentiable ℂ fun p : Fin 4 → ℂ => appellF4Coeff (p 0) (p 1) (p 2) (p 3) m n := by
  simp only [appellF4Coeff_def]
  have := differentiable_ascPochhammer_eval_apply (k := 4)
  have := differentiable_inv_Gamma_apply (k := 4)
  fun_prop

variable {M : ℕ} {C σ : ℝ}

/-- The coefficients of `𝐅₁` at parameters of norm at most `M` are dominated by those at
`(M; M, M; 1)`. -/
private theorem norm_appellF1Coeff_le
    (hΓ : ∀ s : ℂ, ‖s‖ ≤ M → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n !)
    {p : Fin 4 → ℂ} (hp : ‖p‖ ≤ M) (m n : ℕ) :
    ‖appellF1Coeff (p 0) (p 1) (p 2) (p 3) m n‖ ≤
      C * σ ^ (m + n) * ‖appellF1Coeff M M M 1 m n‖ := by
  have hpi (i : Fin 4) : ‖p i‖ ≤ M := (norm_le_pi_norm p i).trans hp
  simp only [appellF1Coeff_def, norm_div, norm_mul]
  calc _ ≤ ‖(ascPochhammer ℂ (m + n)).eval (M : ℂ)‖ * ‖(ascPochhammer ℂ m).eval (M : ℂ)‖ *
        ‖(ascPochhammer ℂ n).eval (M : ℂ)‖ *
          (C * σ ^ (m + n) * ‖(Gamma (1 + ((m + n : ℕ) : ℂ)))⁻¹‖) /
            (‖(m ! : ℂ)‖ * ‖(n ! : ℂ)‖) := by
        gcongr ?_ * ?_ * ?_ * ?_ / _
        exacts [norm_ascPochhammer_le (hpi 0) _, norm_ascPochhammer_le (hpi 1) _,
          norm_ascPochhammer_le (hpi 2) _, norm_inv_Gamma_le hΓ (hpi 3) _]
    _ = _ := by ring

/-- The coefficients of `𝐅₂` at parameters of norm at most `M` are dominated by those at
`(M; M, M; 1, 1)`. -/
private theorem norm_appellF2Coeff_le
    (hΓ : ∀ s : ℂ, ‖s‖ ≤ M → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n !)
    {p : Fin 5 → ℂ} (hp : ‖p‖ ≤ M) (m n : ℕ) :
    ‖appellF2Coeff (p 0) (p 1) (p 2) (p 3) (p 4) m n‖ ≤
      C ^ 2 * σ ^ (m + n) * ‖appellF2Coeff M M M 1 1 m n‖ := by
  have hpi (i : Fin 5) : ‖p i‖ ≤ M := (norm_le_pi_norm p i).trans hp
  simp only [appellF2Coeff_def, norm_div, norm_mul]
  have h0 (k : ℕ) : 0 ≤ C * σ ^ k * ‖(Gamma (1 + (k : ℂ)))⁻¹‖ :=
    (norm_nonneg _).trans (norm_inv_Gamma_le hΓ (hpi 3) k)
  calc _ ≤ ‖(ascPochhammer ℂ (m + n)).eval (M : ℂ)‖ * ‖(ascPochhammer ℂ m).eval (M : ℂ)‖ *
        ‖(ascPochhammer ℂ n).eval (M : ℂ)‖ * (C * σ ^ m * ‖(Gamma (1 + (m : ℂ)))⁻¹‖) *
          (C * σ ^ n * ‖(Gamma (1 + (n : ℂ)))⁻¹‖) / (‖(m ! : ℂ)‖ * ‖(n ! : ℂ)‖) := by
        gcongr ?_ * ?_ * ?_ * ?_ * ?_ / _
        exacts [mul_nonneg (by positivity) (h0 m), norm_ascPochhammer_le (hpi 0) _,
          norm_ascPochhammer_le (hpi 1) _, norm_ascPochhammer_le (hpi 2) _,
          norm_inv_Gamma_le hΓ (hpi 3) _, norm_inv_Gamma_le hΓ (hpi 4) _]
    _ = _ := by ring

/-- The coefficients of `𝐅₃` at parameters of norm at most `M` are dominated by those at
`(M, M; M, M; 1)`. -/
private theorem norm_appellF3Coeff_le
    (hΓ : ∀ s : ℂ, ‖s‖ ≤ M → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n !)
    {p : Fin 5 → ℂ} (hp : ‖p‖ ≤ M) (m n : ℕ) :
    ‖appellF3Coeff (p 0) (p 1) (p 2) (p 3) (p 4) m n‖ ≤
      C * σ ^ (m + n) * ‖appellF3Coeff M M M M 1 m n‖ := by
  have hpi (i : Fin 5) : ‖p i‖ ≤ M := (norm_le_pi_norm p i).trans hp
  simp only [appellF3Coeff_def, norm_div, norm_mul]
  calc _ ≤ ‖(ascPochhammer ℂ m).eval (M : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (M : ℂ)‖ *
        ‖(ascPochhammer ℂ m).eval (M : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (M : ℂ)‖ *
          (C * σ ^ (m + n) * ‖(Gamma (1 + ((m + n : ℕ) : ℂ)))⁻¹‖) /
            (‖(m ! : ℂ)‖ * ‖(n ! : ℂ)‖) := by
        gcongr ?_ * ?_ * ?_ * ?_ * ?_ / _
        exacts [norm_ascPochhammer_le (hpi 0) _, norm_ascPochhammer_le (hpi 1) _,
          norm_ascPochhammer_le (hpi 2) _, norm_ascPochhammer_le (hpi 3) _,
          norm_inv_Gamma_le hΓ (hpi 4) _]
    _ = _ := by ring

/-- The coefficients of `𝐅₄` at parameters of norm at most `M` are dominated by those at
`(M, M; 1, 1)`. -/
private theorem norm_appellF4Coeff_le
    (hΓ : ∀ s : ℂ, ‖s‖ ≤ M → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n !)
    {p : Fin 4 → ℂ} (hp : ‖p‖ ≤ M) (m n : ℕ) :
    ‖appellF4Coeff (p 0) (p 1) (p 2) (p 3) m n‖ ≤
      C ^ 2 * σ ^ (m + n) * ‖appellF4Coeff M M 1 1 m n‖ := by
  have hpi (i : Fin 4) : ‖p i‖ ≤ M := (norm_le_pi_norm p i).trans hp
  simp only [appellF4Coeff_def, norm_div, norm_mul]
  have h0 (k : ℕ) : 0 ≤ C * σ ^ k * ‖(Gamma (1 + (k : ℂ)))⁻¹‖ :=
    (norm_nonneg _).trans (norm_inv_Gamma_le hΓ (hpi 2) k)
  calc _ ≤ ‖(ascPochhammer ℂ (m + n)).eval (M : ℂ)‖ * ‖(ascPochhammer ℂ (m + n)).eval (M : ℂ)‖ *
        (C * σ ^ m * ‖(Gamma (1 + (m : ℂ)))⁻¹‖) * (C * σ ^ n * ‖(Gamma (1 + (n : ℂ)))⁻¹‖) /
          (‖(m ! : ℂ)‖ * ‖(n ! : ℂ)‖) := by
        gcongr ?_ * ?_ * ?_ * ?_ / _
        exacts [mul_nonneg (by positivity) (h0 m), norm_ascPochhammer_le (hpi 0) _,
          norm_ascPochhammer_le (hpi 1) _, norm_inv_Gamma_le hΓ (hpi 2) _,
          norm_inv_Gamma_le hΓ (hpi 3) _]
    _ = _ := by ring

/-- **Joint analyticity of `𝐅₁`** (DLMF 16.13.1): the series
`𝐅₁(α; β, β′; γ; x, y)` is analytic in `(α, β, β′, γ, x, y)`, with the parameters collected in a
vector `p : Fin 4 → ℂ`, on all parameters and the bidisc. -/
theorem analyticOnNhd_uncurry_regularizedAppellF1Series :
    AnalyticOnNhd ℂ (fun z : (Fin 4 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF1Series (z.1 0) (z.1 1) (z.1 2) (z.1 3) z.2.1 z.2.2)
      (univ ×ˢ appellBidisc) := by
  simp only [regularizedAppellF1Series_def]
  refine analyticOnNhd_of_norm_le isOpen_appellBidisc (fun x y h => by simpa using h)
    differentiable_appellF1Coeff (fun M m n => appellF1Coeff M M M 1 m n)
    (fun M x y h => summable_norm_appellF1Coeff _ _ _ _ h) fun M σ hσ => ?_
  obtain ⟨C, -, hC⟩ := exists_norm_inv_Gamma_add_natCast_le_of_norm_le M hσ
  exact ⟨C, fun p hp m n => norm_appellF1Coeff_le hC hp m n⟩

/-- **Joint analyticity of `𝐅₂`** (DLMF 16.13.2): the series
`𝐅₂(α; β, β′; γ, γ′; x, y)` is analytic in all parameters, collected in `p : Fin 5 → ℂ`, and
`(x, y)`, on all parameters and the simplex `‖x‖ + ‖y‖ < 1`. -/
theorem analyticOnNhd_uncurry_regularizedAppellF2Series :
    AnalyticOnNhd ℂ (fun z : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF2Series (z.1 0) (z.1 1) (z.1 2) (z.1 3) (z.1 4) z.2.1 z.2.2)
      (univ ×ˢ appellSimplex) := by
  simp only [regularizedAppellF2Series_def]
  refine analyticOnNhd_of_norm_le isOpen_appellSimplex (fun x y h => by simpa using h)
    differentiable_appellF2Coeff (fun M m n => appellF2Coeff M M M 1 1 m n)
    (fun M x y h => summable_norm_appellF2Coeff _ _ _ _ _ h) fun M σ hσ => ?_
  obtain ⟨C, -, hC⟩ := exists_norm_inv_Gamma_add_natCast_le_of_norm_le M hσ
  exact ⟨C ^ 2, fun p hp m n => norm_appellF2Coeff_le hC hp m n⟩

/-- **Joint analyticity of `𝐅₃`** (DLMF 16.13.3): the series
`𝐅₃(α, α′; β, β′; γ; x, y)` is analytic in all parameters, collected in `p : Fin 5 → ℂ`, and
`(x, y)`, on all parameters and the bidisc. -/
theorem analyticOnNhd_uncurry_regularizedAppellF3Series :
    AnalyticOnNhd ℂ (fun z : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF3Series (z.1 0) (z.1 1) (z.1 2) (z.1 3) (z.1 4) z.2.1 z.2.2)
      (univ ×ˢ appellBidisc) := by
  simp only [regularizedAppellF3Series_def]
  refine analyticOnNhd_of_norm_le isOpen_appellBidisc (fun x y h => by simpa using h)
    differentiable_appellF3Coeff (fun M m n => appellF3Coeff M M M M 1 m n)
    (fun M x y h => summable_norm_appellF3Coeff _ _ _ _ _ h) fun M σ hσ => ?_
  obtain ⟨C, -, hC⟩ := exists_norm_inv_Gamma_add_natCast_le_of_norm_le M hσ
  exact ⟨C, fun p hp m n => norm_appellF3Coeff_le hC hp m n⟩

/-- **Joint analyticity of `𝐅₄`** (DLMF 16.13.4): the function `𝐅₄(α, β; γ, γ′; x, y)` is
analytic in all parameters, collected in `p : Fin 4 → ℂ`, and `(x, y)`, on all parameters and
`√‖x‖ + √‖y‖ < 1`. -/
theorem analyticOnNhd_uncurry_regularizedAppellF4 :
    AnalyticOnNhd ℂ (fun z : (Fin 4 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF4 (z.1 0) (z.1 1) (z.1 2) (z.1 3) z.2.1 z.2.2)
      (univ ×ˢ appellF4Domain) := by
  simp only [regularizedAppellF4_def]
  refine analyticOnNhd_of_norm_le isOpen_appellF4Domain (fun x y h => by simpa using h)
    differentiable_appellF4Coeff (fun M m n => appellF4Coeff M M 1 1 m n)
    (fun M x y h => summable_norm_appellF4Coeff _ _ _ _ h) fun M σ hσ => ?_
  obtain ⟨C, -, hC⟩ := exists_norm_inv_Gamma_add_natCast_le_of_norm_le M hσ
  exact ⟨C ^ 2, fun p hp m n => norm_appellF4Coeff_le hC hp m n⟩

/-- **Joint holomorphy of `𝐅₁`** in all parameters and both variables, on all parameters and the
bidisc. -/
theorem differentiableOn_regularizedAppellF1Series :
    DifferentiableOn ℂ
      (fun p : (Fin 4 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF1Series (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1 p.2.2)
      (univ ×ˢ appellBidisc) :=
  analyticOnNhd_uncurry_regularizedAppellF1Series.differentiableOn

/-- **Joint holomorphy of `𝐅₂`** in all parameters and both variables, on all parameters and the
simplex. -/
theorem differentiableOn_regularizedAppellF2Series :
    DifferentiableOn ℂ
      (fun p : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF2Series (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) p.2.1 p.2.2)
      (univ ×ˢ appellSimplex) :=
  analyticOnNhd_uncurry_regularizedAppellF2Series.differentiableOn

/-- **Joint holomorphy of `𝐅₃`** in all parameters and both variables, on all parameters and the
bidisc. -/
theorem differentiableOn_regularizedAppellF3Series :
    DifferentiableOn ℂ
      (fun p : (Fin 5 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF3Series (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) p.2.1 p.2.2)
      (univ ×ˢ appellBidisc) :=
  analyticOnNhd_uncurry_regularizedAppellF3Series.differentiableOn

/-- **Joint holomorphy of `𝐅₄`** in all parameters and both variables, on all parameters and
`√‖x‖ + √‖y‖ < 1`. -/
theorem differentiableOn_regularizedAppellF4 :
    DifferentiableOn ℂ
      (fun p : (Fin 4 → ℂ) × (ℂ × ℂ) =>
        regularizedAppellF4 (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1 p.2.2)
      (univ ×ˢ appellF4Domain) :=
  analyticOnNhd_uncurry_regularizedAppellF4.differentiableOn

/-- For fixed parameters, `𝐅₁(α; β, β′; γ; x, y)` is analytic in `(x, y)` on the bidisc. -/
theorem analyticOnNhd_regularizedAppellF1Series (a b b' c : ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => regularizedAppellF1Series a b b' c q.1 q.2)
      appellBidisc := fun q hq =>
  -- the entries of `![a, b, b', c]` are the parameters by definition
  (analyticOnNhd_uncurry_regularizedAppellF1Series (![a, b, b', c], q) ⟨trivial, hq⟩).comp
    (analyticAt_const.prod analyticAt_id)

/-- For fixed parameters, `𝐅₂(α; β, β′; γ, γ′; x, y)` is analytic in `(x, y)` on the
simplex. -/
theorem analyticOnNhd_regularizedAppellF2Series (a b b' c c' : ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => regularizedAppellF2Series a b b' c c' q.1 q.2)
      appellSimplex := fun q hq =>
  -- the entries of `![a, b, b', c, c']` are the parameters by definition
  (analyticOnNhd_uncurry_regularizedAppellF2Series (![a, b, b', c, c'], q) ⟨trivial, hq⟩).comp
    (analyticAt_const.prod analyticAt_id)

/-- For fixed parameters, `𝐅₃(α, α′; β, β′; γ; x, y)` is analytic in `(x, y)` on the bidisc. -/
theorem analyticOnNhd_regularizedAppellF3Series (a a' b b' c : ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => regularizedAppellF3Series a a' b b' c q.1 q.2)
      appellBidisc := fun q hq =>
  -- the entries of `![a, a', b, b', c]` are the parameters by definition
  (analyticOnNhd_uncurry_regularizedAppellF3Series (![a, a', b, b', c], q) ⟨trivial, hq⟩).comp
    (analyticAt_const.prod analyticAt_id)

/-- For fixed parameters, `𝐅₄(α, β; γ, γ′; x, y)` is analytic in `(x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem analyticOnNhd_regularizedAppellF4 (a b c c' : ℂ) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => regularizedAppellF4 a b c c' q.1 q.2) appellF4Domain :=
  fun q hq =>
  -- the entries of `![a, b, c, c']` are the parameters by definition
  (analyticOnNhd_uncurry_regularizedAppellF4 (![a, b, c, c'], q) ⟨trivial, hq⟩).comp
    (analyticAt_const.prod analyticAt_id)

end Complex
