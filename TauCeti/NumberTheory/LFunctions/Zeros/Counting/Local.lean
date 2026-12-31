/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Counting.Jensen
public import TauCeti.NumberTheory.LFunctions.Continued.StripGrowth
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
import TauCeti.Analysis.Polynomial.AtInfinity

/-!
# Local zero counts of entire completions

For an analytic L-function record `d` of degree `n`, with conductor `N`, gamma factor `γ`,
continued function `L = d.continuedL`, polar polynomial `P` and analytic conductor
`𝔮 = d.analyticConductorAt`, the entire completion `Λ⁺ = d.entireCompletion` factors as
`Λ⁺(s) = P(s) N ^ (s/2) γ(s) L(s)` away from the poles of `γ` and the roots of `P`. This file
bounds the number of zeros of `Λ⁺` in the disc `closedBall (1/2 + iT) 1` by `B log 𝔮(iT)` at
every real height `T`, with `B` independent of the record within a family.

The family is fixed by the degree `n`, a bound `M` on the gamma shifts with a margin `ε`, the
polar polynomial `P`, a lower bound `κ` for `‖L‖` at the base point `2 + iT` (an Euler product
gives one for the Dedekind zeta functions and Hecke L-functions) and a bound `S₀` for
`∑ ‖a(k)‖ k ^ (-3)`. In each range the count comes from a ratio bound
`‖Λ⁺(s)‖ ≤ K 𝔮(iT) ^ B ‖Λ⁺(2 + iT)‖` on `closedBall (2 + iT) 4`, turned into a zero count by
Jensen's bound on the discs of radii `3` and `4` about `2 + iT`, which contain
`closedBall (1/2 + iT) 1`, as `𝔮(iT) ≥ 3`.

* **Large heights** (`exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_le_abs`,
  `exists_zeroCount_entireCompletion_closedBall_le_mul_log_of_le_abs`): for `|T| ≥ T₁`, the four
  factors are compared separately. The polynomial and `N ^ (s/2)` cost powers of `𝔮(iT)`, the
  two gamma factors are compared by Stirling at the same height range, and `L` is bounded above
  by the wide-strip convexity corollary and below by `κ` at `2 + iT`. Bounding `Λ⁺` alone and
  dividing would leave a factor `exp (π n |T| / 4)`.
* **Low heights** (`exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_abs_le`): for
  `|T| ≤ T₁`, the disc of radius `4` can meet the poles of `γ` and of `L`, where neither Stirling
  nor the convexity corollary applies. Under the margin `ε ≤ 1/2 + Re μ` the gamma factor is
  regular on `Re s ≥ 1/2`, and the functional equation gives `‖Λ⁺(s)‖ = ‖Λ⁺(1 - conj s)‖`, which
  reflects the left half of the disc into the rectangle `1/2 ≤ Re s ≤ 3`. There
  `Λ⁺(s) = N ^ (s/2) γ(s) (P L)(s)`, and at bounded heights `γ` is bounded above and below by
  compactness, while the pole-cleared function `(P L)` is bounded by a power of `N ≤ 𝔮(iT)` by
  the convexity bound and the Dirichlet series.
* **All heights** (`exists_zeroCount_entireCompletion_closedBall_le_mul_log`): the two ranges
  combined, with the threshold `T₁` of the first used in the second.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.3, Proposition 5.7.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, §§15–16.
-/

public section

open Complex Metric Set Polynomial

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-! ### Auxiliary estimates -/

/-- A point of `closedBall (2 + iT) 4` has real part in `[-2, 6]`, and its height differs from
`|T|` by at most `4`. -/
private theorem re_mem_Icc_and_abs_im_of_mem_closedBall {T : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (2 + T * I) 4) :
    s.re ∈ Icc (-2 : ℝ) 6 ∧ |T| ≤ |s.im| + 4 ∧ |s.im| ≤ |T| + 4 := by
  rw [mem_closedBall_iff_norm] at hs
  have hre : |s.re - 2| ≤ 4 := by simpa using (abs_re_le_norm _).trans hs
  have him : |s.im - T| ≤ 4 := by simpa using (abs_im_le_norm _).trans hs
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [abs_le.1 hre, abs_sub_abs_le_abs_sub T s.im, abs_sub_comm s.im T,
      abs_sub_abs_le_abs_sub s.im T]

/-- Two Stirling bounds at heights `t` and `τ ≤ t + 4` compare the two values: the exponential
factors differ by at most `exp (4 a)`, and each power of a height is at most `Z ^ A₀` once the
heights lie in `[1, Z]` and the exponents in `[-A₀, A₀]`. -/
private theorem le_mul_of_stirling_bounds {x y C₁ C₂ a t τ α β A₀ Z : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (ha : 0 ≤ a) (hx : x ≤ C₂ * Real.exp (-a * t) * t ^ α)
    (hy : C₁ * Real.exp (-a * τ) * τ ^ β ≤ y) (ht : 1 ≤ t) (hτ : 1 ≤ τ) (htZ : t ≤ Z)
    (hτZ : τ ≤ Z) (hτt : τ ≤ t + 4) (hα : |α| ≤ A₀) (hβ : |β| ≤ A₀) :
    x ≤ C₂ / C₁ * Real.exp (4 * a) * Z ^ A₀ * Z ^ A₀ * y := by
  have hA₀ : 0 ≤ A₀ := (abs_nonneg α).trans hα
  have hZ0 : 0 < Z := by linarith
  have htα : t ^ α ≤ Z ^ A₀ :=
    (Real.rpow_le_rpow_of_exponent_le ht (le_of_abs_le hα)).trans
      (Real.rpow_le_rpow (by linarith) htZ hA₀)
  have hτβ : 1 ≤ Z ^ A₀ * τ ^ β := by
    have h1 : Z ^ (-A₀) ≤ τ ^ β :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hτZ (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hτ (neg_le_of_abs_le hβ))
    calc (1 : ℝ) = Z ^ A₀ * Z ^ (-A₀) := by
          rw [Real.rpow_neg hZ0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hZ0 _).ne']
      _ ≤ _ := by gcongr
  have hexp : Real.exp (-a * t) ≤ Real.exp (4 * a) * Real.exp (-a * τ) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith
  calc x ≤ C₂ * Real.exp (-a * t) * t ^ α := hx
    _ ≤ C₂ * (Real.exp (4 * a) * Real.exp (-a * τ)) * Z ^ A₀ := by gcongr
    _ ≤ C₂ * (Real.exp (4 * a) * Real.exp (-a * τ)) * Z ^ A₀ * (Z ^ A₀ * τ ^ β) :=
        le_mul_of_one_le_right (by positivity) hτβ
    _ = C₂ / C₁ * Real.exp (4 * a) * Z ^ A₀ * Z ^ A₀ * (C₁ * Real.exp (-a * τ) * τ ^ β) := by
        field_simp
    _ ≤ _ := by gcongr

variable {d : AnalyticLFunctionData} {M : ℝ}

/-- Near the height `T`, the height is controlled by the analytic conductor at `iT`:
`|T| + 7 ≤ (7/3 (M + 8) (M + 2)) ^ n 𝔮(iT)`. -/
private theorem abs_add_seven_le_mul_analyticConductorAt (hM : 0 ≤ M)
    (hR : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) (hC : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M) (hn : d.degree ≠ 0) (T : ℝ) :
    |T| + 7 ≤ (7 / 3 * (M + 8) * (M + 2)) ^ d.degree * d.analyticConductorAt (T * I) := by
  have h3 := d.abs_im_add_three_le_mul_analyticConductorAt hM hR hC hn (T * I)
  simp only [mul_I_im, ofReal_re] at h3
  have hW : 7 / 3 * (M + 2) ^ d.degree ≤ (7 / 3 * (M + 8) * (M + 2)) ^ d.degree := by
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 7 / 3) hn
    have h2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ M + 8) (n := d.degree)
    nlinarith
  calc |T| + 7 ≤ 7 / 3 * ((M + 2) ^ d.degree * d.analyticConductorAt (T * I)) := by
        linarith [abs_nonneg T]
    _ = 7 / 3 * (M + 2) ^ d.degree * d.analyticConductorAt (T * I) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (d.analyticConductorAt_pos _).le

/-- On `|Re s| ≤ 6` at heights `|Im s| ≤ |T| + 4`, the analytic conductor is at most
`(7/3 (M + 8) (M + 2)) ^ n 𝔮(iT)`. -/
private theorem analyticConductorAt_le_mul_analyticConductorAt (hM : 0 ≤ M)
    (hR : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) (hC : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M) {T : ℝ} {s : ℂ}
    (hs : |s.re| ≤ 6) (ht : |s.im| ≤ |T| + 4) :
    d.analyticConductorAt s ≤
      (7 / 3 * (M + 8) * (M + 2)) ^ d.degree * d.analyticConductorAt (T * I) := by
  have h2 := d.conductor_mul_height_pow_le hM hR hC (T * I)
  simp only [mul_I_im, ofReal_re] at h2
  set N : ℝ := (d.conductor : ℝ)
  calc d.analyticConductorAt s
      ≤ (6 + M + 2) ^ d.degree * N * (|s.im| + 3) ^ d.degree :=
        d.analyticConductorAt_le (by norm_num) hM hR hC hs
    _ ≤ (6 + M + 2) ^ d.degree * N * (7 / 3 * (|T| + 3)) ^ d.degree := by
        gcongr
        linarith [abs_nonneg T]
    _ = (7 / 3 * (M + 8)) ^ d.degree * (N * (|T| + 3) ^ d.degree) := by
        rw [show (6 + M + 2) = M + 8 by ring]
        simp only [mul_pow]
        ring
    _ ≤ (7 / 3 * (M + 8)) ^ d.degree * ((M + 2) ^ d.degree * d.analyticConductorAt (T * I)) := by
        gcongr
    _ = _ := by simp only [mul_pow]; ring

/-- Above the roots of the polar polynomial and off the poles of `γ`, the entire completion
factors as `‖Λ⁺(s)‖ = ‖P(s)‖ N ^ (Re s / 2) ‖γ(s)‖ ‖L(s)‖`. -/
private theorem norm_entireCompletion_eq_of_le_abs_im (hm : d.HasMeromorphicContinuation)
    {T₀ : ℝ} (hroots : ∀ r ∈ d.polarPolynomial.roots, |r.im| < T₀) {s : ℂ} (hs : T₀ ≤ |s.im|)
    (hγ : d.gammaFactor s ≠ 0) :
    ‖d.entireCompletion s‖ = ‖d.polarPolynomial.eval s‖ * (d.conductor : ℝ) ^ (s.re / 2) *
      ‖d.gammaFactor s‖ * ‖d.continuedL s‖ := by
  have hpolar : d.polarOrder s = 0 := by
    by_contra h
    have hr : s ∈ d.polarPolynomial.roots := by
      rw [mem_roots d.monic_polarPolynomial.ne_zero, IsRoot.def, polarPolynomial_eval_eq_zero_iff]
      exact h
    linarith [hroots s hr]
  rw [hm.entireCompletion_eq hpolar, hm.completed_eq_mul_continuedL hγ, norm_mul, norm_mul,
    norm_mul, norm_natCast_cpow_of_pos d.conductor.pos, div_ofNat_re]
  ring

/-- **Non-vanishing from a Stirling lower bound.** If `‖γ(s)‖` is bounded below by
`C₁ exp (-π n |Im s| / 4) |Im s| ^ A(Re s)` with `C₁ > 0` and `Im s ≠ 0`, then `γ(s) ≠ 0`. -/
private theorem gammaFactor_ne_zero_of_stirling {C₁ : ℝ} (hC₁ : 0 < C₁) {s : ℂ}
    (him : 0 < |s.im|)
    (hlo : C₁ * Real.exp (-(Real.pi * d.degree / 4) * |s.im|) * |s.im| ^ d.gammaLogExponent s.re ≤
      ‖d.gammaFactor s‖) :
    d.gammaFactor s ≠ 0 :=
  norm_pos_iff.1 <| (mul_pos (mul_pos hC₁ (Real.exp_pos _)) (Real.rpow_pos_of_pos him _)).trans_le
    hlo

/-- **The gamma factors on the disc.** Given Stirling bounds for `γ` on `-2 ≤ Re s ≤ 6` above
`Tγ`, every `s ∈ closedBall (2 + iT) 4` with `|T| ≥ max Tγ 1 + 4` is not a pole of `γ`, and
`‖γ(s)‖ ≤ (C₂/C₁) exp (π n) Z ^ A₀ Z ^ A₀ ‖γ(2 + iT)‖` with `A₀ = n (M + 7)`, for every
`Z ≥ |T| + 4`. -/
private theorem norm_gammaFactor_le_mul_of_mem_closedBall (hM : 0 ≤ M)
    (hR : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) (hC : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M) {Tγ C₁ C₂ T Z : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hγ : ∀ s : ℂ, s.re ∈ Icc (-2 : ℝ) 6 → Tγ ≤ |s.im| →
      C₁ * Real.exp (-(Real.pi * d.degree / 4) * |s.im|) * |s.im| ^ d.gammaLogExponent s.re ≤
        ‖d.gammaFactor s‖ ∧
      ‖d.gammaFactor s‖ ≤
        C₂ * Real.exp (-(Real.pi * d.degree / 4) * |s.im|) * |s.im| ^ d.gammaLogExponent s.re)
    (hT : max Tγ 1 + 4 ≤ |T|) (hTZ : |T| + 4 ≤ Z) {s : ℂ} (hs : s ∈ closedBall (2 + T * I) 4) :
    d.gammaFactor s ≠ 0 ∧ ‖d.gammaFactor s‖ ≤ C₂ / C₁ * Real.exp (4 * (Real.pi * d.degree / 4)) *
      Z ^ (d.degree * (6 + M + 1) : ℝ) * Z ^ (d.degree * (6 + M + 1) : ℝ) *
        ‖d.gammaFactor (2 + T * I)‖ := by
  obtain ⟨hσ, hTt, htT⟩ := re_mem_Icc_and_abs_im_of_mem_closedBall hs
  have hγ1 := le_max_left Tγ 1
  have hγ1' := le_max_right Tγ 1
  obtain ⟨hγs_lo, hγs⟩ := hγ s hσ (by linarith)
  have hcre : (2 + T * I).re = 2 := by simp
  have hcim : (2 + T * I).im = T := by simp
  have hγc := (hγ (2 + T * I) (by rw [hcre]; norm_num) (by rw [hcim]; linarith)).1
  rw [hcre, hcim] at hγc
  have hA (σ : ℝ) (hσ' : |σ| ≤ 6) : |d.gammaLogExponent σ| ≤ d.degree * (6 + M + 1) :=
    d.abs_gammaLogExponent_le hM hR hC hσ'
  refine ⟨gammaFactor_ne_zero_of_stirling hC₁ (by linarith) hγs_lo, ?_⟩
  exact le_mul_of_stirling_bounds hC₁ hC₂ (by positivity) hγs hγc (by linarith) (by linarith)
    (by linarith) (by linarith) hTt (hA _ (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩))
    (hA 2 (by norm_num))

/-- **The upper half of the ratio bound, for one record.** Given, for the record `d`, Stirling
bounds for `γ` on `-2 ≤ Re s ≤ 6` above `Tγ`, a bound `‖P(s)‖ ≤ K_P (3 + |Im s|) ^ deg P` on
`|Re s| ≤ 6` and a bound `‖L(s)‖ ≤ K_L 𝔮(s) ^ e` on `Re s ≥ -2` above `T₀`, every
`s ∈ closedBall (2 + iT) 4` with `|T| ≥ max T₀ (max Tγ 1) + 4` satisfies
`‖Λ⁺(s)‖ ≤ K_P K_γ K_L Z ^ E N ‖γ(2 + iT)‖`, with `Z = (7/3 (M + 8) (M + 2)) ^ n 𝔮(iT)`,
`K_γ = (C₂/C₁) exp (π n)` and `E = deg P + 2 + 2 A₀ + e`, `A₀ = n (M + 7)`. -/
private theorem norm_entireCompletion_le_of_mem_closedBall (hm : d.HasMeromorphicContinuation)
    (hM : 0 ≤ M) (hR : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) (hC : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M)
    (hn : d.degree ≠ 0) {T₀ Tγ C₁ C₂ KP KL e T : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (he : 0 ≤ e)
    (hroots : ∀ r ∈ d.polarPolynomial.roots, |r.im| < T₀)
    (hγ : ∀ s : ℂ, s.re ∈ Icc (-2 : ℝ) 6 → Tγ ≤ |s.im| →
      C₁ * Real.exp (-(Real.pi * d.degree / 4) * |s.im|) * |s.im| ^ d.gammaLogExponent s.re ≤
        ‖d.gammaFactor s‖ ∧
      ‖d.gammaFactor s‖ ≤
        C₂ * Real.exp (-(Real.pi * d.degree / 4) * |s.im|) * |s.im| ^ d.gammaLogExponent s.re)
    (hP : ∀ s : ℂ, |s.re| ≤ 6 →
      ‖d.polarPolynomial.eval s‖ ≤ KP * (3 + |s.im|) ^ (d.polarPolynomial.natDegree : ℝ))
    (hL : ∀ s : ℂ, -2 ≤ s.re → T₀ ≤ |s.im| →
      ‖d.continuedL s‖ ≤ KL * d.analyticConductorAt s ^ e)
    (hT : max T₀ (max Tγ 1) + 4 ≤ |T|) {s : ℂ} (hs : s ∈ closedBall (2 + T * I) 4) :
    ‖d.entireCompletion s‖ ≤ KP * (C₂ / C₁ * Real.exp (4 * (Real.pi * d.degree / 4))) * KL *
      ((7 / 3 * (M + 8) * (M + 2)) ^ d.degree * d.analyticConductorAt (T * I)) ^
        ((d.polarPolynomial.natDegree : ℝ) + 2 + d.degree * (6 + M + 1) +
          d.degree * (6 + M + 1) + e) *
      ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖) := by
  set Z := (7 / 3 * (M + 8) * (M + 2)) ^ d.degree * d.analyticConductorAt (T * I)
  set N : ℝ := (d.conductor : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr d.conductor.pos
  obtain ⟨hσ, hTt, htT⟩ := re_mem_Icc_and_abs_im_of_mem_closedBall hs
  have hσ6 : |s.re| ≤ 6 := abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩
  have hTZ : |T| + 7 ≤ Z := abs_add_seven_le_mul_analyticConductorAt hM hR hC hn T
  have hZ0 : 0 < Z := by linarith [abs_nonneg T]
  have hmax := le_max_left T₀ (max Tγ 1)
  have hmax' := le_max_right T₀ (max Tγ 1)
  have ht₀ : T₀ ≤ |s.im| := by linarith
  obtain ⟨hγs0, hγratio⟩ := norm_gammaFactor_le_mul_of_mem_closedBall (Z := Z) hM hR hC hC₁ hC₂
    hγ (by linarith) (by linarith) hs
  have hNs : N ^ (s.re / 2) ≤ Z ^ (2 : ℝ) * N := by
    calc N ^ (s.re / 2) ≤ N ^ ((2 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hN (by linarith [hσ.2])
      _ = N ^ (2 : ℝ) * N := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ Z ^ (2 : ℝ) * N := by
          gcongr
          exact (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))).trans
            ((d.conductor_mul_three_pow_degree_le (T * I)).trans
              (le_mul_of_one_le_left (d.analyticConductorAt_pos _).le
                (one_le_pow₀ (by nlinarith))))
  have hLs : ‖d.continuedL s‖ ≤ KL * Z ^ e := by
    refine (hL s (by linarith [hσ.1]) ht₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (d.analyticConductorAt_pos s).le
        (analyticConductorAt_le_mul_analyticConductorAt hM hR hC hσ6 htT) he) ?_)
    exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (d.analyticConductorAt_pos s) e)).1
      ((norm_nonneg _).trans (hL s (by linarith [hσ.1]) ht₀))
  have h3Z : 3 + |s.im| ≤ Z := by linarith
  have hKP : 0 ≤ KP := (mul_nonneg_iff_of_pos_right (by positivity)).1
    ((norm_nonneg _).trans (hP s hσ6))
  have hPs : ‖d.polarPolynomial.eval s‖ ≤ KP * Z ^ (d.polarPolynomial.natDegree : ℝ) :=
    (hP s hσ6).trans (by gcongr)
  rw [norm_entireCompletion_eq_of_le_abs_im hm hroots ht₀ hγs0, Real.rpow_add hZ0,
    Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0]
  calc ‖d.polarPolynomial.eval s‖ * N ^ (s.re / 2) * ‖d.gammaFactor s‖ * ‖d.continuedL s‖
      ≤ (KP * Z ^ (d.polarPolynomial.natDegree : ℝ)) * (Z ^ (2 : ℝ) * N) *
          (C₂ / C₁ * Real.exp (4 * (Real.pi * d.degree / 4)) * Z ^ (d.degree * (6 + M + 1) : ℝ) *
            Z ^ (d.degree * (6 + M + 1) : ℝ) * ‖d.gammaFactor (2 + T * I)‖) * (KL * Z ^ e) := by
        gcongr
    _ = _ := by ring

/-- **The lower half of the ratio bound, for one record.** At `c = 2 + iT` above the roots of the
polar polynomial, if `γ(c) ≠ 0`, `κ_P ≤ ‖P(c)‖` and `κ ≤ ‖L(c)‖`, then
`κ_P κ N ‖γ(c)‖ ≤ ‖Λ⁺(c)‖`. -/
private theorem mul_le_norm_entireCompletion_two_add (hm : d.HasMeromorphicContinuation)
    {T₀ κP κ T : ℝ} (hroots : ∀ r ∈ d.polarPolynomial.roots, |r.im| < T₀) (hT : T₀ ≤ |T|)
    (hγ : d.gammaFactor (2 + T * I) ≠ 0)
    (hP : κP ≤ ‖d.polarPolynomial.eval (2 + T * I)‖) (hκ : 0 ≤ κ)
    (hL : κ ≤ ‖d.continuedL (2 + T * I)‖) :
    κP * κ * ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖) ≤
      ‖d.entireCompletion (2 + T * I)‖ := by
  have hcim : (2 + T * I).im = T := by simp
  rw [norm_entireCompletion_eq_of_le_abs_im hm hroots (by rwa [hcim]) hγ,
    show (2 + T * I).re / 2 = 1 by simp, Real.rpow_one]
  calc κP * κ * ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖)
      ≤ ‖d.polarPolynomial.eval (2 + T * I)‖ * ‖d.continuedL (2 + T * I)‖ *
        ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖) := by gcongr
    _ = _ := by ring

/-! ### The ratio bound and the local count -/

/-- **The ratio bound at large height, uniformly in the conductor.** Fix a degree `n`, a bound `M`
for the gamma shifts with a margin `ε > 0` (`ε ≤ 3 + Re μ`), a polynomial `P`, a lower bound
`κ > 0` and a bound `S₀`. There are `T₁, K, B > 0` such that for every record `d` with these data,
Dirichlet agreement, meromorphic continuation with exact poles, a functional equation, finite
order, polar polynomial `P` and `∑ ‖a(k)‖ k ^ (-3) ≤ S₀`, and every height `|T| ≥ T₁` at which
`κ ≤ ‖d.continuedL (2 + iT)‖`, the entire completion `Λ⁺` does not vanish at `2 + iT` and
`‖Λ⁺(s)‖ ≤ K 𝔮(iT) ^ B ‖Λ⁺(2 + iT)‖` on `closedBall (2 + iT) 4`. -/
theorem exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_le_abs {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ T₁ > 0, ∃ K > 0, ∃ B > (0 : ℝ), ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 3 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 3 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, T₁ ≤ |T| → κ ≤ ‖d.continuedL (2 + T * I)‖ →
        d.entireCompletion (2 + T * I) ≠ 0 ∧
        ∀ s ∈ closedBall (2 + T * I) 4, ‖d.entireCompletion s‖ ≤
          K * d.analyticConductorAt (T * I) ^ B * ‖d.entireCompletion (2 + T * I)‖ := by
  by_cases hP : P = 0
  · refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun d _ _ _ _ _ _ _ hdP ↦ ?_⟩
    exact absurd (hdP.trans hP) d.monic_polarPolynomial.ne_zero
  -- The constants: the four factors of `Λ⁺` are bounded separately, uniformly in the record.
  obtain ⟨T₀, -, hroots⟩ := P.exists_abs_im_lt_of_mem_roots
  obtain ⟨CL, hCL, hLup⟩ := exists_norm_continuedL_le_analyticConductorAt_rpow_of_le_abs_im
    (δ := 2) two_pos hε n M hP hroots
  obtain ⟨C₁, hC₁, C₂, hC₂, Tγ, -, hγ⟩ := exists_norm_gammaFactor_vertical_bounds_of_norm_le
    (-2) 6 n (max M 0)
  obtain ⟨KP, hKP, hPup⟩ := P.exists_norm_eval_le_mul_three_add_abs_im_rpow 6
  obtain ⟨κP, hκP, hPlow⟩ := Polynomial.exists_pos_le_norm_eval_of_le_abs_im hP hroots
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (P.natDegree : ℝ) + 2 + n * (6 + max M 0 + 1) +
      n * (6 + max M 0 + 1) + ((P.natDegree : ℝ) + 1 / 2 + 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  refine ⟨max T₀ (max Tγ 1) + 4, by positivity, KP * (C₂ / C₁ * Real.exp (4 * (Real.pi * n / 4))) *
    (CL * max S₀ 1) * ((7 / 3 * (max M 0 + 8) * (max M 0 + 2)) ^ n) ^ E / (κP * κ),
    by positivity, E, hE0, ?_⟩
  intro d hd hR hC hD hm hfe hfin hdP hS T hT hκL
  subst hd hdP
  have hR' : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ max M 0 := fun μ hμ ↦ (hR μ hμ).1.trans (le_max_left M 0)
  have hC' : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ max M 0 := fun ν hν ↦ (hC ν hν).1.trans (le_max_left M 0)
  have hSL : (∑' k, ‖LSeries.term d.coeff ((1 + 2 : ℝ) : ℂ) k‖) ≤ max S₀ 1 := by
    rw [show ((1 + 2 : ℝ) : ℂ) = 3 by norm_num]
    exact hS.trans (le_max_left _ _)
  -- The upper bound on the disc.
  have hupper := fun s (hs : s ∈ closedBall (2 + T * I) 4) ↦
    norm_entireCompletion_le_of_mem_closedBall (KL := CL * max S₀ 1) hm (le_max_right M 0) hR'
    hC' hD.degree_pos.ne' hC₁ hC₂ (by positivity) hroots (hγ d rfl hR' hC') hPup
    (fun s hs ht ↦ (hLup d rfl (fun μ hμ ↦ ⟨(hR μ hμ).1, by linarith [(hR μ hμ).2]⟩)
      (fun ν hν ↦ ⟨(hC ν hν).1, by linarith [(hC ν hν).2]⟩) hD hfe hfin
      (fun z _ ↦ by simpa using hm.meromorphicOrderAt_continuedL_add_polarOrder_nonneg z) s hs
      ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSL hCL.le)
        (Real.rpow_nonneg (d.analyticConductorAt_pos s).le _))) hT hs
  -- The lower bound at the base point `c = 2 + iT`.
  have hcim : (2 + T * I).im = T := by simp
  have hmax := le_max_left T₀ (max Tγ 1)
  have hmax' := le_max_right T₀ (max Tγ 1)
  have hγc0 : d.gammaFactor (2 + T * I) ≠ 0 := gammaFactor_ne_zero_of_stirling hC₁
    (by rw [hcim]; linarith [le_max_right Tγ 1])
    (hγ d rfl hR' hC' _ (by norm_num) (by rw [hcim]; linarith [le_max_left Tγ 1])).1
  have hlow := mul_le_norm_entireCompletion_two_add hm hroots (by linarith) hγc0
    (hPlow _ (by rw [hcim]; linarith)) hκ.le hκL
  have hlow0 : 0 < κP * κ * ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖) := by
    have := norm_pos_iff.2 hγc0
    positivity
  refine ⟨norm_pos_iff.1 (hlow0.trans_le hlow), fun s hs ↦ (hupper s hs).trans ?_⟩
  have hq := d.analyticConductorAt_pos (T * I)
  rw [← hE, Real.mul_rpow (by positivity) hq.le]
  calc _ = KP * (C₂ / C₁ * Real.exp (4 * (Real.pi * d.degree / 4))) * (CL * max S₀ 1) *
        ((7 / 3 * (max M 0 + 8) * (max M 0 + 2)) ^ d.degree) ^ E / (κP * κ) *
        d.analyticConductorAt (T * I) ^ E *
        (κP * κ * ((d.conductor : ℝ) * ‖d.gammaFactor (2 + T * I)‖)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Jensen's bound on the discs about `2 + iT`.** If `f` is entire, `f (2 + iT) ≠ 0` and
`‖f(s)‖ ≤ K q ^ B ‖f (2 + iT)‖` on `closedBall (2 + iT) 4`, with `B ≥ 0` and `q ≥ 3`, then `f` has
at most `(log (max K 1) / log 3 + B) / log (4/3) · log q` zeros in `closedBall (1/2 + iT) 1`,
counted with multiplicity. -/
private theorem zeroCount_closedBall_le_mul_log {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    {T K B q : ℝ} (hB : 0 ≤ B) (hq3 : 3 ≤ q) (hc : f (2 + T * I) ≠ 0)
    (hbound : ∀ s ∈ closedBall (2 + T * I) 4, ‖f s‖ ≤ K * q ^ B * ‖f (2 + T * I)‖) :
    (zeroCount f univ (closedBall (1 / 2 + T * I) 1) : ℝ) ≤
      (Real.log (max K 1) / Real.log 3 + B) / Real.log (4 / 3) * Real.log q := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK1 : 0 ≤ Real.log (max K 1) := Real.log_nonneg (le_max_right _ _)
  have hq0 : 0 < q := by linarith
  have hlogq : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) hq3
  -- The disc lies in `closedBall (2 + iT) 3`, so Jensen on the radii `3 < 4` applies.
  have hsub : closedBall (1 / 2 + T * I) 1 ⊆ closedBall (2 + T * I) 3 := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm, show (1 / 2 + T * I) - (2 + T * I) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
    norm_num
  have hcount := AnalyticOnNhd.zeroCount_le_of_forall_norm_le_mul (r := 3) (by norm_num)
    (by norm_num) (one_le_mul_of_one_le_of_one_le (le_max_right K 1)
      (Real.one_le_rpow (by linarith) hB)) (fun z _ ↦ hf z) hc
    (fun z hz ↦ (hbound z (sphere_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 1)
        (Real.rpow_nonneg hq0.le B)) (norm_nonneg _))) univ hsub
  have hK : Real.log (max K 1) ≤ Real.log (max K 1) / Real.log 3 * Real.log q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
    exact mul_le_mul_of_nonneg_left hlogq hK1
  -- Jensen gives `log (K' q ^ B) / log (4/3)` with `K' = max K 1`; compare the numerators.
  have hnum : Real.log (max K 1 * q ^ B) ≤ (Real.log (max K 1) / Real.log 3 + B) * Real.log q := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq0 B).ne', Real.log_rpow hq0, add_mul]
    linarith
  refine hcount.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num)).le

/-- **The local zero count at large height, uniformly in the conductor.** Fix a degree `n`, a
bound `M` for the gamma shifts with a margin `ε > 0` (`ε ≤ 3 + Re μ`), a polynomial `P`, a lower
bound `κ > 0` and a bound `S₀`. There are `T₁, B > 0` such that for every record `d` with these
data, Dirichlet agreement, meromorphic continuation with exact poles, a functional equation, finite
order, polar polynomial `P` and `∑ ‖a(k)‖ k ^ (-3) ≤ S₀`, and every height `|T| ≥ T₁` at which
`κ ≤ ‖d.continuedL (2 + iT)‖`, the entire completion has at most `B log 𝔮(iT)` zeros in
`closedBall (1/2 + iT) 1`, counted with multiplicity. -/
theorem exists_zeroCount_entireCompletion_closedBall_le_mul_log_of_le_abs {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ T₁ > 0, ∃ B > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 3 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 3 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, T₁ ≤ |T| → κ ≤ ‖d.continuedL (2 + T * I)‖ →
        (zeroCount d.entireCompletion univ (closedBall (1 / 2 + T * I) 1) : ℝ) ≤
          B * Real.log (d.analyticConductorAt (T * I)) := by
  obtain ⟨T₁, hT₁, K, -, B, hB, h⟩ :=
    exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_le_abs hε n M P hκ S₀
  refine ⟨T₁, hT₁, (Real.log (max K 1) / Real.log 3 + B) / Real.log (4 / 3),
    div_pos (add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg (le_max_right _ _))
      (Real.log_pos (by norm_num)).le) hB) (Real.log_pos (by norm_num)),
    fun d hd hR hC hD hm hfe hfin hdP hS T hT hκL ↦ ?_⟩
  obtain ⟨hc, hbound⟩ := h d hd hR hC hD hm hfe hfin hdP hS T hT hκL
  exact zeroCount_closedBall_le_mul_log hm.analyticAt_entireCompletion hB.le
    (d.three_le_analyticConductorAt hD.degree_pos.ne' (T * I)) hc hbound

/-! ### Low heights -/

/-- A polynomial without roots on the segment `{2 + iT : |T| ≤ H}` is bounded below there by a
positive constant, chosen before the absence of roots is known. -/
private theorem exists_pos_le_norm_eval_two_add_mul_I (P : ℂ[X]) (H : ℝ) :
    ∃ κP > 0, (∀ T : ℝ, |T| ≤ H → P.eval (2 + T * I) ≠ 0) →
      ∀ T : ℝ, |T| ≤ H → κP ≤ ‖P.eval (2 + T * I)‖ := by
  by_cases hP : ∀ T : ℝ, |T| ≤ H → P.eval (2 + T * I) ≠ 0
  · have hcont : ContinuousOn (fun T : ℝ ↦ (P.eval (2 + T * I))⁻¹) (Icc (-H) H) :=
      (P.continuous.comp (by fun_prop : Continuous fun T : ℝ ↦ (2 : ℂ) + T * I)).continuousOn.inv₀
        fun T hT ↦ hP T (abs_le.2 hT)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨(max B 1)⁻¹, by positivity, fun _ T hT ↦ ?_⟩
    have h := (hB T (abs_le.1 hT)).trans (le_max_left B 1)
    rw [norm_inv] at h
    rwa [inv_le_comm₀ (by positivity) (norm_pos_iff.2 (hP T hT))]
  · exact ⟨1, one_pos, fun h ↦ absurd h hP⟩

/-- At bounded heights in the strip `1/2 ≤ Re s ≤ 3`, the power of the analytic conductor in the
convexity bound with `δ = 2` is at most `Q ^ (5/2) N ^ 3`, with `Q = (M + 8) ^ n (|H| + 3) ^ n`
independent of the conductor. -/
private theorem rpow_analyticConductorAt_le_mul_conductor_pow {d : AnalyticLFunctionData}
    {M H : ℝ} (hM : 0 ≤ M) (hR : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) (hC : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M)
    {s : ℂ} (hs : s.re ∈ Icc (1 / 2 : ℝ) 3) (hH : |s.im| ≤ |H|) :
    d.analyticConductorAt s ^ ((1 / 2 + 2) * (1 + 2 - s.re) / (1 + 2 * 2)) ≤
      ((6 + M + 2) ^ d.degree * (|H| + 3) ^ d.degree) ^ (5 / 2 : ℝ) *
        (d.conductor : ℝ) ^ 3 := by
  set Q : ℝ := (6 + M + 2) ^ d.degree * (|H| + 3) ^ d.degree
  set N : ℝ := (d.conductor : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr d.conductor.pos
  have hq : d.analyticConductorAt s ≤ Q * N := by
    calc d.analyticConductorAt s
        ≤ (6 + M + 2) ^ d.degree * N * (|s.im| + 3) ^ d.degree :=
          d.analyticConductorAt_le (by norm_num) hM hR hC
            (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      _ ≤ (6 + M + 2) ^ d.degree * N * (|H| + 3) ^ d.degree := by gcongr
      _ = Q * N := by ring
  have hexp : (1 / 2 + 2) * (1 + 2 - s.re) / (1 + 2 * 2) ≤ 5 / 2 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [hs.1]
  calc _ ≤ d.analyticConductorAt s ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (d.one_le_analyticConductorAt s) hexp
    _ ≤ (Q * N) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (d.analyticConductorAt_pos s).le hq (by norm_num)
    _ = Q ^ (5 / 2 : ℝ) * N ^ (5 / 2 : ℝ) := Real.mul_rpow (by positivity) (by linarith)
    _ ≤ Q ^ (5 / 2 : ℝ) * N ^ (3 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
    _ = Q ^ (5 / 2 : ℝ) * N ^ 3 := by norm_cast

/-- **Reflection into the right half of the disc.** Under a functional equation, a bound for the
entire completion on the rectangle `1/2 ≤ Re s ≤ 6`, `|Im s| ≤ |T| + 4` holds on all of
`closedBall (2 + iT) 4`: the reflection `s ↦ 1 - conj s` preserves `‖Λ⁺‖` and the height, and
carries the points of the disc with `Re s < 1/2` into `1/2 < Re s ≤ 3`. -/
private theorem norm_entireCompletion_le_of_mem_closedBall_of_le
    (hm : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) {T A : ℝ}
    (hrect : ∀ s : ℂ, s.re ∈ Icc (1 / 2 : ℝ) 6 → |s.im| ≤ |T| + 4 → ‖d.entireCompletion s‖ ≤ A)
    {s : ℂ} (hs : s ∈ closedBall (2 + T * I) 4) : ‖d.entireCompletion s‖ ≤ A := by
  obtain ⟨hσ, -, htT⟩ := re_mem_Icc_and_abs_im_of_mem_closedBall hs
  rcases le_or_gt (1 / 2 : ℝ) s.re with h | h
  · exact hrect s ⟨h, hσ.2⟩ htT
  · rw [← hfe.norm_entireCompletion_one_sub_conj hm s]
    exact hrect _ (by simp only [sub_re, one_re, conj_re, mem_Icc]; constructor <;> linarith [hσ.1])
      (by simpa only [sub_im, one_im, conj_im, zero_sub, neg_neg] using htT)

/-- **The upper half of the ratio bound at low height, for one record.** If `γ(s) ≠ 0`,
`Re s ≤ 6`, `‖γ(s)‖ ≤ G` and `‖(P L)(s)‖ ≤ C N ^ 3` for the continued function cleared by the polar
polynomial, then `‖Λ⁺(s)‖ ≤ G C N ^ 6`, by `Λ⁺(s) = N ^ (s/2) γ(s) (P L)(s)`. -/
private theorem norm_entireCompletion_le_mul_conductor_pow (hm : d.HasMeromorphicContinuation)
    {G C : ℝ} {s : ℂ} (hγ : d.gammaFactor s ≠ 0) (hs : s.re ≤ 6) (hG : ‖d.gammaFactor s‖ ≤ G)
    (hC : ‖d.poleClearedContinuedL d.polarPolynomial s‖ ≤ C * (d.conductor : ℝ) ^ 3) :
    ‖d.entireCompletion s‖ ≤ G * C * (d.conductor : ℝ) ^ 6 := by
  have hN : (1 : ℝ) ≤ d.conductor := Nat.one_le_cast.mpr d.conductor.pos
  rw [hm.entireCompletion_eq_mul_poleClearedContinuedL hγ, norm_mul, norm_mul,
    norm_natCast_cpow_of_pos d.conductor.pos, div_ofNat_re]
  have h1 : (d.conductor : ℝ) ^ (s.re / 2) ≤ (d.conductor : ℝ) ^ 3 := by
    calc (d.conductor : ℝ) ^ (s.re / 2) ≤ (d.conductor : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = (d.conductor : ℝ) ^ 3 := by norm_cast
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  calc (d.conductor : ℝ) ^ (s.re / 2) * ‖d.gammaFactor s‖ *
        ‖d.poleClearedContinuedL d.polarPolynomial s‖
      ≤ (d.conductor : ℝ) ^ 3 * G * (C * (d.conductor : ℝ) ^ 3) := by gcongr
    _ = _ := by ring

/-- **The lower half of the ratio bound at low height, for one record.** At `c = 2 + iT`, if
`γ(c) ≠ 0`, `1 ≤ G ‖γ(c)‖`, `κ_P ≤ ‖P(c)‖` and `κ ≤ ‖L(c)‖`, then `κ_P κ N ≤ G ‖Λ⁺(c)‖`. -/
private theorem mul_le_mul_norm_entireCompletion_two_add (hm : d.HasMeromorphicContinuation)
    (hD : d.HasDirichletAgreement) {G κP κ T : ℝ} (hγ : d.gammaFactor (2 + T * I) ≠ 0)
    (hG : 1 ≤ G * ‖d.gammaFactor (2 + T * I)‖) (hκP : 0 ≤ κP)
    (hP : κP ≤ ‖d.polarPolynomial.eval (2 + T * I)‖) (hκ : 0 ≤ κ)
    (hL : κ ≤ ‖d.continuedL (2 + T * I)‖) :
    κP * κ * (d.conductor : ℝ) ≤ G * ‖d.entireCompletion (2 + T * I)‖ := by
  have hcre : (2 + T * I).re = 2 := by simp
  have hLa : AnalyticAt ℂ d.continuedL (2 + T * I) :=
    hD.analyticAt_continuedL (by rw [hcre]; norm_num)
  rw [hm.entireCompletion_eq_mul_poleClearedContinuedL hγ, poleClearedContinuedL_eq_of_analyticAt
    ((AnalyticOnNhd.eval_polynomial _ _ trivial).mul hLa), norm_mul, norm_mul, norm_mul,
    norm_natCast_cpow_of_pos d.conductor.pos, div_ofNat_re, hcre,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc κP * κ * (d.conductor : ℝ) = (d.conductor : ℝ) * 1 * (κP * κ) := by ring
    _ ≤ (d.conductor : ℝ) * (G * ‖d.gammaFactor (2 + T * I)‖) *
        (‖d.polarPolynomial.eval (2 + T * I)‖ * ‖d.continuedL (2 + T * I)‖) := by gcongr
    _ = _ := by ring

/-- **The pole-cleared continued function on a rectangle.** Fix a degree `n`, a bound `M` for the
gamma shifts with a margin `ε > 0` (`ε ≤ 1/2 + Re μ`), a polynomial `P` and a height `H`. There is
`C > 0` such that for every record `d` with these data, Dirichlet agreement, meromorphic
continuation with exact poles, a functional equation, finite order and polar polynomial `P`,
`‖(P L)(s)‖ ≤ C S N ^ 3` on `1/2 ≤ Re s ≤ 6`, `|Im s| ≤ H`, where `S = ∑ ‖a(k)‖ k ^ (-3)`. On
`Re s ≤ 3` this is the convexity bound, the analytic conductor being at most a constant times `N`
at bounded heights; on `Re s ≥ 3` it is the bound of the Dirichlet series. -/
private theorem exists_norm_poleClearedContinuedL_le_mul_conductor_pow {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (M : ℝ) (P : ℂ[X]) (H : ℝ) :
    ∃ C > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      ∀ s : ℂ, s.re ∈ Icc (1 / 2 : ℝ) 6 → |s.im| ≤ H →
        ‖d.poleClearedContinuedL P s‖ ≤
          C * (∑' k, ‖LSeries.term d.coeff 3 k‖) * (d.conductor : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀, hconv⟩ := exists_norm_poleClearedContinuedL_le_analyticConductorAt_rpow
    (δ := 2) two_pos (ε := 5 / 2) (by norm_num) n M P
  obtain ⟨KP, hKP, hPup⟩ := P.exists_norm_eval_le_mul_three_add_abs_im_rpow 6
  set A : ℝ := C₀ * (1 + |H|) ^ P.natDegree *
    ((6 + max M 0 + 2) ^ n * (|H| + 3) ^ n) ^ (5 / 2 : ℝ)
  set A' : ℝ := KP * (3 + |H|) ^ (P.natDegree : ℝ)
  refine ⟨A + A', by positivity, ?_⟩
  intro d hd hR hC hD hm hfe hfin hdP s hs ht
  subst hd hdP
  set S := ∑' k, ‖LSeries.term d.coeff 3 k‖
  set N : ℝ := (d.conductor : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr d.conductor.pos
  have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN
  have hH : |s.im| ≤ |H| := ht.trans (le_abs_self H)
  have hsre : |s.re| ≤ 6 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hA : 0 ≤ A * S * N ^ 3 := by positivity
  have hA' : 0 ≤ A' * S * N ^ 3 := by positivity
  rcases le_or_gt s.re 3 with hσ | hσ
  · -- Inside the convexity strip `-2 ≤ Re s ≤ 3`.
    have hb := hconv d rfl (fun μ hμ ↦ ⟨(hR μ hμ).1, by linarith [(hR μ hμ).2]⟩)
      (fun ν hν ↦ ⟨(hC ν hν).1, by linarith [(hC ν hν).2]⟩) hD hfe hfin
      (fun z _ ↦ by simpa using hm.meromorphicOrderAt_continuedL_add_polarOrder_nonneg z) s
      ⟨by linarith [hs.1], by linarith⟩
    rw [show ((1 + 2 : ℝ) : ℂ) = 3 by norm_num] at hb
    have hqpow := rpow_analyticConductorAt_le_mul_conductor_pow (le_max_right M 0)
      (fun μ hμ ↦ (hR μ hμ).1.trans (le_max_left M 0))
      (fun ν hν ↦ (hC ν hν).1.trans (le_max_left M 0)) ⟨hs.1, hσ⟩ hH
    calc ‖d.poleClearedContinuedL d.polarPolynomial s‖
        ≤ C₀ * S * (1 + |s.im|) ^ d.polarPolynomial.natDegree *
          d.analyticConductorAt s ^ ((1 / 2 + 2) * (1 + 2 - s.re) / (1 + 2 * 2)) := hb
      _ ≤ C₀ * S * (1 + |H|) ^ d.polarPolynomial.natDegree *
          (((6 + max M 0 + 2) ^ d.degree * (|H| + 3) ^ d.degree) ^ (5 / 2 : ℝ) * N ^ 3) :=
          mul_le_mul (by gcongr) hqpow (Real.rpow_nonneg (d.analyticConductorAt_pos s).le _)
            (by positivity)
      _ = A * S * N ^ 3 := by ring
      _ ≤ _ := by linarith
  · -- To the right of the strip, `(P L)(s) = P(s) L(s)` with `‖L(s)‖ ≤ S`.
    have hL := hD.norm_continuedL_le (σ := 3) (by norm_num) hσ.le
    rw [show ((3 : ℝ) : ℂ) = 3 by norm_num] at hL
    rw [poleClearedContinuedL_eq_of_analyticAt ((AnalyticOnNhd.eval_polynomial _ s trivial).mul
      (hD.analyticAt_continuedL (by linarith))), norm_mul]
    have hP : ‖d.polarPolynomial.eval s‖ ≤ A' :=
      (hPup s hsre).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hKP.le)
    calc ‖d.polarPolynomial.eval s‖ * ‖d.continuedL s‖ ≤ A' * S :=
          mul_le_mul hP hL (norm_nonneg _) (by positivity)
      _ ≤ A' * S * N ^ 3 := le_mul_of_one_le_right (by positivity) hN3
      _ ≤ _ := by linarith

/-- **The ratio bound at low height, uniformly in the conductor.** Fix a degree `n`, a bound `M`
for the gamma shifts with a margin `ε > 0` (`ε ≤ 1/2 + Re μ`, so that `γ` is regular on
`Re s ≥ 1/2`), a polynomial `P`, a lower bound `κ > 0`, a bound `S₀` and a height `T₁`. There are
`K, B > 0` such that for every record `d` with these data, Dirichlet agreement, meromorphic
continuation with exact poles, a functional equation, finite order, polar polynomial `P` and
`∑ ‖a(k)‖ k ^ (-3) ≤ S₀`, and every height `|T| ≤ T₁` at which `κ ≤ ‖d.continuedL (2 + iT)‖`, the
entire completion `Λ⁺` does not vanish at `2 + iT` and
`‖Λ⁺(s)‖ ≤ K 𝔮(iT) ^ B ‖Λ⁺(2 + iT)‖` on `closedBall (2 + iT) 4`.

The disc can meet the poles of `γ` and of `L` at these heights. The functional equation gives
`‖Λ⁺(s)‖ = ‖Λ⁺(1 - conj s)‖`, which carries the part of the disc with `Re s < 1/2` into the
rectangle `1/2 ≤ Re s ≤ 3` at the same heights. On `Re s ≥ 1/2` the factorization
`Λ⁺(s) = N ^ (s/2) γ(s) (P L)(s)` holds with `γ` regular, and each factor is bounded at bounded
heights by a power of `N ≤ 𝔮(iT)`. -/
theorem exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_abs_le {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ T₁ : ℝ) :
    ∃ K > 0, ∃ B > (0 : ℝ), ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, |T| ≤ T₁ → κ ≤ ‖d.continuedL (2 + T * I)‖ →
        d.entireCompletion (2 + T * I) ≠ 0 ∧
        ∀ s ∈ closedBall (2 + T * I) 4, ‖d.entireCompletion s‖ ≤
          K * d.analyticConductorAt (T * I) ^ B * ‖d.entireCompletion (2 + T * I)‖ := by
  obtain ⟨G, hG, hγ⟩ := exists_norm_gammaFactor_le_and_one_le_mul_norm hε n M (1 / 2) 6 (T₁ + 4)
  obtain ⟨C, hC, hPL⟩ := exists_norm_poleClearedContinuedL_le_mul_conductor_pow hε n M P (T₁ + 4)
  obtain ⟨κP, hκP, hPlow⟩ := exists_pos_le_norm_eval_two_add_mul_I P T₁
  refine ⟨G * (C * max S₀ 1) * G / (κP * κ), by positivity, 5, by norm_num, ?_⟩
  intro d hd hR hC' hD hm hfe hfin hdP hS T hT hκL
  subst hdP
  set N : ℝ := (d.conductor : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr d.conductor.pos
  have hγ0 (s : ℂ) (hs : 1 / 2 ≤ s.re) : d.gammaFactor s ≠ 0 :=
    d.gammaFactor_ne_zero_of_forall_re_add_pos (fun μ hμ ↦ by linarith [(hR μ hμ).2])
      (fun ν hν ↦ by linarith [(hC' ν hν).2])
  -- The upper bound on the rectangle `1/2 ≤ Re s ≤ 6`, `|Im s| ≤ |T| + 4`.
  have hrect (s : ℂ) (hs : s.re ∈ Icc (1 / 2 : ℝ) 6) (ht : |s.im| ≤ |T| + 4) :
      ‖d.entireCompletion s‖ ≤ G * (C * max S₀ 1) * N ^ 6 := by
    have ht' : |s.im| ≤ T₁ + 4 := by linarith
    exact norm_entireCompletion_le_mul_conductor_pow hm (hγ0 s hs.1) hs.2
      (hγ d hd hR hC' s hs ht').1 ((hPL d hd hR hC' hD hm hfe hfin rfl s hs ht').trans
        (by gcongr; exact hS.trans (le_max_left _ _)))
  -- The lower bound at the base point `c = 2 + iT`, where `P(c) ≠ 0` as `Λ` has no pole there.
  have hre (T' : ℝ) : (2 + T' * I).re = 2 := by simp
  have hroots (T' : ℝ) (_ : |T'| ≤ T₁) : d.polarPolynomial.eval (2 + T' * I) ≠ 0 := by
    rw [Ne, polarPolynomial_eval_eq_zero_iff, not_not]
    exact hD.polarOrder_eq_zero_of_one_lt_re hm (by rw [hre]; norm_num)
      (hγ0 _ (by rw [hre]; norm_num))
  have him : |(2 + T * I).im| ≤ T₁ + 4 := by
    rw [show (2 + T * I).im = T by simp]
    linarith
  have hlow := mul_le_mul_norm_entireCompletion_two_add hm hD (hγ0 _ (by rw [hre]; norm_num))
    (hγ d hd hR hC' _ (by rw [hre]; norm_num) him).2 hκP.le (hPlow hroots T hT) hκ.le hκL
  have hc : 0 < ‖d.entireCompletion (2 + T * I)‖ :=
    pos_of_mul_pos_right ((by positivity : 0 < κP * κ * N).trans_le hlow) hG.le
  refine ⟨norm_pos_iff.1 hc, fun s hs ↦ ?_⟩
  have hq5 : N ^ 5 ≤ d.analyticConductorAt (T * I) ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) ((le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ (by norm_num))).trans (d.conductor_mul_three_pow_degree_le _)) 5
  have h2 : κP * κ * N / G ≤ ‖d.entireCompletion (2 + T * I)‖ := by
    rw [div_le_iff₀ hG]
    linarith
  calc ‖d.entireCompletion s‖ ≤ G * (C * max S₀ 1) * N ^ 6 :=
        norm_entireCompletion_le_of_mem_closedBall_of_le hm hfe hrect hs
    _ = G * (C * max S₀ 1) * G / (κP * κ) * N ^ 5 * (κP * κ * N / G) := by
        field_simp
    _ ≤ G * (C * max S₀ 1) * G / (κP * κ) * d.analyticConductorAt (T * I) ^ (5 : ℝ) *
        ‖d.entireCompletion (2 + T * I)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq5 (by positivity)) h2 (by positivity)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (d.analyticConductorAt_pos _).le _))

/-- **The local zero count at every height, uniformly in the conductor.** Fix a degree `n`, a
bound `M` for the gamma shifts with a margin `ε > 0` (`ε ≤ 1/2 + Re μ`), a polynomial `P`, a lower
bound `κ > 0` and a bound `S₀`. There is `B > 0` such that for every record `d` with these data,
Dirichlet agreement, meromorphic continuation with exact poles, a functional equation, finite
order, polar polynomial `P` and `∑ ‖a(k)‖ k ^ (-3) ≤ S₀`, and every real height `T` at which
`κ ≤ ‖d.continuedL (2 + iT)‖`, the entire completion has at most `B log 𝔮(iT)` zeros in
`closedBall (1/2 + iT) 1`, counted with multiplicity. -/
theorem exists_zeroCount_entireCompletion_closedBall_le_mul_log {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ B > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, κ ≤ ‖d.continuedL (2 + T * I)‖ →
        (zeroCount d.entireCompletion univ (closedBall (1 / 2 + T * I) 1) : ℝ) ≤
          B * Real.log (d.analyticConductorAt (T * I)) := by
  obtain ⟨T₁, -, B₁, hB₁, hhigh⟩ :=
    exists_zeroCount_entireCompletion_closedBall_le_mul_log_of_le_abs hε n M P hκ S₀
  obtain ⟨K, -, B, hB, hlow⟩ :=
    exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow_of_abs_le hε n M P hκ S₀ T₁
  refine ⟨max B₁ ((Real.log (max K 1) / Real.log 3 + B) / Real.log (4 / 3)),
    lt_max_of_lt_left hB₁, fun d hd hR hC hD hm hfe hfin hdP hS T hκL ↦ ?_⟩
  have hlogq : 0 ≤ Real.log (d.analyticConductorAt (T * I)) :=
    Real.log_nonneg (d.one_le_analyticConductorAt _)
  rcases le_or_gt T₁ |T| with hT | hT
  · refine (hhigh d hd (fun μ hμ ↦ ⟨(hR μ hμ).1, by linarith [(hR μ hμ).2]⟩)
      (fun ν hν ↦ ⟨(hC ν hν).1, by linarith [(hC ν hν).2]⟩) hD hm hfe hfin hdP hS T hT
      hκL).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlogq
  · obtain ⟨hc, hbound⟩ := hlow d hd hR hC hD hm hfe hfin hdP hS T hT.le hκL
    exact (zeroCount_closedBall_le_mul_log hm.analyticAt_entireCompletion hB.le
      (d.three_le_analyticConductorAt hD.degree_pos.ne' (T * I)) hc hbound).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogq)

end TauCeti.LFunctions.AnalyticLFunctionData
