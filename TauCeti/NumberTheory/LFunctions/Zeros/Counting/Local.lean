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
# Local zero counts of entire completions at large height

For an analytic L-function record `d` of degree `n`, with conductor `N`, gamma factor `γ`,
continued function `L = d.continuedL`, polar polynomial `P` and analytic conductor
`𝔮 = d.analyticConductorAt`, the entire completion `Λ⁺ = d.entireCompletion` factors as
`Λ⁺(s) = P(s) N ^ (s/2) γ(s) L(s)` away from the poles of `γ` and the roots of `P`. This file
bounds the number of zeros of `Λ⁺` in the disc `closedBall (1/2 + iT) 1` by `B log 𝔮(iT)` at
every height `|T| ≥ T₁`, with `T₁` and `B` independent of the record within a family.

The family is fixed by the degree `n`, a bound `M` on the gamma shifts with a margin `ε`, the
polar polynomial `P`, a lower bound `κ` for `‖L‖` at the base point `2 + iT` (an Euler product
gives one for the Dedekind zeta functions and Hecke L-functions) and a bound `S₀` for
`∑ ‖a(k)‖ k ^ (-3)`.

* **The ratio bound** (`exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow`): on
  `closedBall (2 + iT) 4`, `‖Λ⁺(s)‖ ≤ K 𝔮(iT) ^ B ‖Λ⁺(2 + iT)‖`, and `Λ⁺(2 + iT) ≠ 0`. The four
  factors are compared separately: the polynomial and `N ^ (s/2)` cost powers of `𝔮(iT)`, the
  two gamma factors are compared by Stirling at the same height range, and `L` is bounded above
  by the wide-strip convexity corollary and below by `κ` at `2 + iT`. Bounding `Λ⁺` alone and
  dividing would leave a factor `exp (π n |T| / 4)`.
* **The local count** (`exists_zeroCount_entireCompletion_closedBall_le_mul_log`): Jensen's bound
  on the discs of radii `3` and `4` about `2 + iT`, which contain `closedBall (1/2 + iT) 1`, turns
  the ratio bound into `B log 𝔮(iT)` zeros, as `𝔮(iT) ≥ 3`.

Low heights are not treated here: there the disc of radius `4` can meet the poles of `γ` and of
`L`, where neither Stirling nor the convexity corollary applies, and the functional equation is
needed to reflect the left half of the disc into the right.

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
theorem exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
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


/-- **The local zero count at large height, uniformly in the conductor.** Fix a degree `n`, a
bound `M` for the gamma shifts with a margin `ε > 0` (`ε ≤ 3 + Re μ`), a polynomial `P`, a lower
bound `κ > 0` and a bound `S₀`. There are `T₁, B > 0` such that for every record `d` with these
data, Dirichlet agreement, meromorphic continuation with exact poles, a functional equation, finite
order, polar polynomial `P` and `∑ ‖a(k)‖ k ^ (-3) ≤ S₀`, and every height `|T| ≥ T₁` at which
`κ ≤ ‖d.continuedL (2 + iT)‖`, the entire completion has at most `B log 𝔮(iT)` zeros in
`closedBall (1/2 + iT) 1`, counted with multiplicity. -/
theorem exists_zeroCount_entireCompletion_closedBall_le_mul_log {ε : ℝ} (hε : 0 < ε)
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
    exists_norm_entireCompletion_le_mul_analyticConductorAt_rpow hε n M P hκ S₀
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK1 : 0 ≤ Real.log (max K 1) := Real.log_nonneg (le_max_right _ _)
  refine ⟨T₁, hT₁, (Real.log (max K 1) / Real.log 3 + B) / Real.log (4 / 3),
    div_pos (add_pos_of_nonneg_of_pos (div_nonneg hK1 hlog3.le) hB) (Real.log_pos (by norm_num)),
    fun d hd hR hC hD hm hfe hfin hdP hS T hT hκL ↦ ?_⟩
  obtain ⟨hc, hbound⟩ := h d hd hR hC hD hm hfe hfin hdP hS T hT hκL
  have hq3 := d.three_le_analyticConductorAt hD.degree_pos.ne' (T * I)
  have hq0 : 0 < d.analyticConductorAt (T * I) := by linarith
  have hlogq : Real.log 3 ≤ Real.log (d.analyticConductorAt (T * I)) :=
    Real.log_le_log (by norm_num) hq3
  -- The disc lies in `closedBall (2 + iT) 3`, so Jensen on the radii `3 < 4` applies.
  have hsub : closedBall (1 / 2 + T * I) 1 ⊆ closedBall (2 + T * I) 3 := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm, show (1 / 2 + T * I) - (2 + T * I) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
    norm_num
  have hcount := AnalyticOnNhd.zeroCount_le_of_forall_norm_le_mul (r := 3) (by norm_num)
    (by norm_num) (one_le_mul_of_one_le_of_one_le (le_max_right K 1)
      (Real.one_le_rpow (by linarith) hB.le)) (fun z _ ↦ hm.analyticAt_entireCompletion z) hc
    (fun z hz ↦ (hbound z (sphere_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 1)
        (Real.rpow_nonneg hq0.le B)) (norm_nonneg _))) univ hsub
  have hK : Real.log (max K 1) ≤ Real.log (max K 1) / Real.log 3 *
      Real.log (d.analyticConductorAt (T * I)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
    exact mul_le_mul_of_nonneg_left hlogq hK1
  -- Jensen gives `log (K' q ^ B) / log (4/3)` with `K' = max K 1`; compare the numerators.
  have hnum : Real.log (max K 1 * d.analyticConductorAt (T * I) ^ B) ≤
      (Real.log (max K 1) / Real.log 3 + B) * Real.log (d.analyticConductorAt (T * I)) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq0 B).ne', Real.log_rpow hq0, add_mul]
    linarith
  refine hcount.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num)).le

end TauCeti.LFunctions.AnalyticLFunctionData
