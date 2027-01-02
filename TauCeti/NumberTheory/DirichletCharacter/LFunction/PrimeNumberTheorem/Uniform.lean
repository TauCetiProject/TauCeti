/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Increment
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.RealCutoff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PerronHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionFree

/-!
# A uniform prime number estimate for nonprincipal Dirichlet characters

The twisted von Mangoldt sum has a uniform error of size
`x (log q)^4 exp (-c log x / (√(log x) + log q))`, where `q` is the modulus.
The contour stays inside the exception-free zero-free region, so no zero term
occurs. For primitive characters the modulus is the conductor.

The estimate is the exception-free version of Iwaniec–Kowalski, *Analytic Number
Theory*, Theorem 5.27. The proof uses a pole-free Perron rectangle and takes its
height small enough that even the length bound on the left edge suffices.

For moduli with `log q ≤ b √(log x)` the error is `O(x exp (-c √(log x)))`, with constants
depending only on `b`
(`TauCeti.exists_norm_sum_mul_vonMangoldt_le_mul_exp_neg_mul_sqrt_log`).
-/

public section

open Complex (I mem_reProdIm)
open Finset Real Set
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

private theorem perron_rectangle_budget {C x A T σ c M : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hσ : 1 / 2 ≤ σ) (hc₂ : c ≤ 2) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (hA₀ : 0 ≤ A) (hA₅ : A ≤ 5 * log x) (hpow : x ^ c ≤ exp 1 * x)
    (hleft : T * x ^ σ ≤ x / T) :
    C * x * A ^ 2 / T + M * (2 * T * x ^ σ / σ + 2 * (c - σ) * x ^ c / T) ≤
      (25 * C * log x ^ 2 + (4 + 4 * exp 1) * M) * (x / T) := by
  have h₁ : 2 * T * x ^ σ / σ ≤ 4 * (x / T) := by
    rw [div_le_iff₀ (by linarith : 0 < σ)]
    nlinarith [mul_nonneg (by positivity : 0 ≤ x / T) (by linarith : 0 ≤ σ - 1 / 2)]
  have h₂ : 2 * (c - σ) * x ^ c / T ≤ 4 * exp 1 * (x / T) := by
    rw [div_le_iff₀ hT, mul_assoc (4 * exp 1), div_mul_cancel₀ _ hT.ne']
    calc
      _ ≤ 2 * 2 * (exp 1 * x) := by
        gcongr
        linarith
      _ = _ := by ring
  have h₃ : C * x * A ^ 2 / T ≤ (25 * C * log x ^ 2) * (x / T) := calc
    _ ≤ C * x * (5 * log x) ^ 2 / T := by gcongr
    _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hM]

private theorem exists_perron_rectangle_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ {x T σ M : ℝ}, 3 ≤ x → 0 < T → T ≤ x → 1 / 2 ≤ σ → σ ≤ 1 →
      T ^ 2 * x ^ σ ≤ x →
      (let c : ℝ := 1 + (1 + log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2)))⁻¹
       DifferentiableOn ℂ (logDeriv χ.LFunction) (Icc σ c ×ℂ Icc (-T) T)) →
      (let c : ℝ := 1 + (1 + log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2)))⁻¹
       ∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖logDeriv χ.LFunction s‖ ≤ M) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤
        (25 * C * log x ^ 2 + (4 + 4 * exp 1) * M) * (x / T) := by
  obtain ⟨C, hC, hperron⟩ := TauCeti.exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le
  refine ⟨C, hC, fun {q} _ χ {x T σ M} hx hT hTx hσ hσ₁ hleft hd hg ↦ ?_⟩
  let A := 1 + log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
  let c := 1 + A⁻¹
  obtain ⟨hA, hA₅, hpow⟩ := perron_midpoint_bounds (show 2 ≤ x by linarith)
  have hc : 1 < c := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hA))
  have hc₂ : c ≤ 2 := by dsimp only [c]; linarith [inv_le_one_of_one_le₀ hA]
  have hx₀ : 0 < x := by linarith
  have hσc : σ ≤ c := hσ₁.trans hc.le
  have hmem : (σ : ℂ) ∈ Set.Icc σ c ×ℂ Set.Icc (-T) T := by
    refine mem_reProdIm.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_re, Set.mem_Icc] using And.intro (le_refl σ) hσc
    · simpa only [Complex.ofReal_im, Set.mem_Icc] using And.intro (neg_nonpos.mpr hT.le) hT.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg _ hmem)
  have htrunc := hperron (fun n ↦ χ n * (Λ n : ℂ))
    (fun n _ ↦ χ.norm_mul_vonMangoldt_le n) (show 1 ≤ x from by linarith) hT hTx
  have hseries (t : ℝ) : LSeries (fun n ↦ χ n * (Λ n : ℂ)) ((c : ℂ) + t * I) =
      -logDeriv χ.LFunction ((c : ℂ) + t * I) := by
    have hre : ((c : ℂ) + t * I).re = c := by simp
    rw [χ.logDeriv_LFunction_eq_neg_LSeries (hre.symm ▸ hc), neg_neg]
    simp only [Pi.mul_def]
  dsimp only [c, A] at hseries
  simp only [← Icc_add_one_left_eq_Ioc (0 : ℕ), hseries] at htrunc
  let P := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
    -logDeriv χ.LFunction ((c : ℂ) + t * I) * TauCeti.perronIntegrand x c t
  let S := ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)
  have hcontour := TauCeti.norm_integral_mul_perronIntegrand_le_of_differentiableOn
    (show 1 ≤ x from by linarith) (show 0 < σ from by linarith) hσc hT hd.neg
    (fun s hs ↦ by simpa only [Pi.neg_apply, norm_neg] using hg s hs)
  have hleft' : T * x ^ σ ≤ x / T := (le_div_iff₀ hT).mpr (by nlinarith)
  have hnorm : ‖(((2 * π : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc
    _ ≤ C * x * A ^ 2 / T +
        M * (2 * T * x ^ σ / σ + 2 * (c - σ) * x ^ c / T) := by
      have hP : ‖P‖ ≤ M * (2 * T * x ^ σ / σ + 2 * (c - σ) * x ^ c / T) := by
        dsimp only [P]
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hcontour
      calc
        ‖S‖ = ‖(P - S) - P‖ := by rw [sub_sub_cancel_left, norm_neg]
        _ ≤ _ := (norm_sub_le ..).trans (add_le_add htrunc hP)
    _ ≤ _ := perron_rectangle_budget hC.le hT hσ hc₂ hM hx₀.le (zero_le_one.trans hA) hA₅
      (by simpa only [mul_comm x (exp 1)] using hpow) hleft'

private theorem perron_box_log_le {q T v t : ℝ} (hq : 3 ≤ q) (hT : 1 ≤ T)
    (hlog : log T ≤ v) (ht : 0 ≤ t) (htQ : t ≤ q + 2 * T) :
    log (q * (t + 3)) ≤ 4 * (v + log q) := by
  have hq₀ : 0 < q := by linarith
  have hT₀ : 0 < T := by linarith
  have hv : 0 ≤ v := (log_nonneg hT).trans hlog
  have hqt : q * (t + 3) ≤ q * (3 * q * T) := by
    gcongr
    nlinarith [mul_nonneg (by linarith : 0 ≤ q - 2) (by linarith : 0 ≤ T - 1)]
  refine (log_le_log (by positivity) hqt).trans ?_
  rw [log_mul hq₀.ne' (by positivity), log_mul (by positivity) hT₀.ne',
    log_mul (by norm_num) hq₀.ne']
  have hqlog := log_nonneg (by linarith : 1 ≤ q)
  linarith [log_le_log (by norm_num : (0 : ℝ) < 3) hq]

/-- At height `T = exp (a * u / 2)`, where `u = log x / (√(log x) + log q)`, the left
abscissa `1 - a / (√(log x) + log q)` gives enough room to use the whole left edge at once. -/
private theorem perron_rectangle_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {b a x : ℝ} (ha : 0 < a) (hab : 8 * a ≤ b)
    (ha₁ : a ≤ 1 / 4) (hx : 3 ≤ x)
    (hz : ∀ ρ : ℂ, χ.LFunction ρ = 0 →
      ρ.re ≤ 1 - b / log (q * (|ρ.im| + 3))) :
    let L := √(log x) + log q
    let u := log x / L
    let T := exp (a * u / 2)
    let Q := (q : ℝ) + 2 * T
    let σ := 1 - a / L
    (1 ≤ L ∧ 0 < T ∧ T ≤ x ∧ 1 / 2 ≤ σ ∧ σ ≤ 1 ∧ T ^ 2 * x ^ σ ≤ x) ∧
      (∀ s : ℂ, 1 - 2 * a / L < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) ∧
      log Q ≤ 4 * L := by
  intro L u T Q σ
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  have hl := log_nonneg (by linarith : 1 ≤ x)
  have hlq := (one_lt_log_of_three_le hq).le
  have hL : 1 ≤ L := by dsimp only [L]; linarith [sqrt_nonneg (log x)]
  have hL₀ : 0 < L := by linarith
  have hu : 0 ≤ u := div_nonneg hl hL₀.le
  have huL : u * L = log x := div_mul_cancel₀ _ hL₀.ne'
  have hs : √(log x) ^ 2 = log x := sq_sqrt (by linarith)
  have hus : u ≤ √(log x) := by
    rw [show u = log x / L from rfl, div_le_iff₀ hL₀]
    dsimp only [L]
    nlinarith [mul_nonneg (sqrt_nonneg (log x)) (show 0 ≤ log q from by linarith)]
  have hT : 1 ≤ T := one_le_exp (by positivity)
  have htlog : log T = a * u / 2 := log_exp _
  have hv : a * u / 2 ≤ u := by nlinarith
  have hh (t : ℝ) (ht : 0 ≤ t) (htQ : t ≤ Q) :
      log (q * (t + 3)) ≤ 4 * L :=
    perron_box_log_le hq hT ((htlog.trans_le hv).trans hus) ht htQ
  refine ⟨⟨hL, exp_pos _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc
      T ≤ exp (log x) := exp_le_exp.mpr (by
        nlinarith [mul_nonneg hu (by linarith : 0 ≤ L - 1)])
      _ = x := exp_log (by linarith)
  · rw [le_sub_iff_add_le]
    have := (div_le_iff₀ hL₀).2 (show a ≤ (1 / 2) * L from by linarith)
    linarith
  · exact sub_le_self _ (by positivity)
  · have hex : T ^ 2 * x ^ (1 - a / L) = x := by
      rw [show T = exp (a * u / 2) from rfl, pow_two, ← exp_add,
        rpow_def_of_pos (show 0 < x from by linarith), ← exp_add]
      convert exp_log (show 0 < x from by linarith) using 1
      congr 1
      dsimp only [u]
      ring
    exact hex.le
  · intro s hs hi hzero
    have hlog : 0 < log ((q : ℝ) * (|s.im| + 3)) := log_pos (by nlinarith [abs_nonneg s.im])
    have hd : 2 * a / L ≤ b / log ((q : ℝ) * (|s.im| + 3)) := by
      rw [div_le_div_iff₀ hL₀ hlog]
      nlinarith [mul_le_mul_of_nonneg_left (hh _ (abs_nonneg _) hi)
        (show 0 ≤ 2 * a from by positivity), mul_le_mul_of_nonneg_right hab hL₀.le]
    linarith [hz s hzero]
  · have hQ : 0 < Q := by dsimp only [Q]; positivity
    have hcomp : Q ≤ q * (Q + 3) := by
      nlinarith [mul_nonneg hQ.le (show 0 ≤ (q : ℝ) - 1 from by linarith)]
    exact (log_le_log hQ hcomp).trans (hh Q hQ.le le_rfl)

private theorem exists_uniform_logDeriv_perron_rectangle :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ {x : ℝ}, 3 ≤ x →
        let L := √(log x) + log q
        let T := exp (a * (log x / L) / 2)
        let σ := 1 - a / L
        (0 < T ∧ T ≤ x ∧ 1 / 2 ≤ σ ∧ σ ≤ 1 ∧ T ^ 2 * x ^ σ ≤ x) ∧
          ∀ s : ℂ, σ ≤ s.re → |s.im| ≤ T →
            AnalyticAt ℂ (logDeriv χ.LFunction) s ∧ ‖logDeriv χ.LFunction s‖ ≤ B * L ^ 3 := by
  obtain ⟨b, hb, hzero⟩ :=
    TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero
  obtain ⟨C, hC, hbox⟩ := TauCeti.exists_norm_logDeriv_LFunction_le_of_zeroFree_box
  let a := min (b / 8) (1 / 4)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha₁ : a ≤ 1 / 4 := min_le_right _ _
  have hab : 8 * a ≤ b := by linarith [min_le_left (b / 8) (1 / 4)]
  refine ⟨a, ha, 4 * C * (1 + 1 / a ^ 2), by positivity, ?_⟩
  intro q _ χ hχ x hx L T σ
  let Q : ℝ := q + 2 * T
  obtain ⟨⟨hL, hT, hTx, hσ, hσ₁, hleft⟩, hfree, hQlog⟩ :=
    perron_rectangle_logDeriv χ hχ ha hab ha₁ hx (hzero q χ hχ)
  have hL₀ : 0 < L := by linarith
  have hδ : 0 < a / L := by positivity
  have hhalf : 1 / 2 ≤ 1 - 2 * a / L := by
    have := (div_le_iff₀ hL₀).2 (show 2 * a ≤ 1 / 2 * L from by linarith)
    linarith
  have hqQ : (q : ℝ) ≤ Q := by dsimp only [Q]; linarith
  refine ⟨⟨hT, hTx, hσ, hσ₁, hleft⟩, fun s hs hi ↦ ?_⟩
  have hiQ : |s.im| ≤ Q / 2 := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hs' : 1 - 2 * a / L + a / L ≤ s.re := by
    dsimp only [σ] at hs
    linear_combination hs
  have hs₀ := (lt_add_of_pos_right (1 - 2 * a / L) hδ).trans_le hs'
  refine ⟨(χ.analyticAt_LFunction (.inr hχ)).logDeriv (hfree s hs₀ (by linarith)), ?_⟩
  refine (hbox χ hχ hqQ hhalf hδ hfree hs' hiQ).trans ?_
  have hfactor : 1 + 1 / (a / L) ^ 2 ≤ (1 + 1 / a ^ 2) * L ^ 2 := by
    rw [div_pow, one_div_div]
    have hh : 1 ≤ L ^ 2 := one_le_pow₀ hL
    calc
      _ ≤ L ^ 2 + L ^ 2 / a ^ 2 := add_le_add_left hh _
      _ = _ := by ring
  calc
    _ ≤ C * ((1 + 1 / a ^ 2) * L ^ 2) * (4 * L) := by
      have hQ₀ : 0 ≤ log Q := log_nonneg (by
        have hq := χ.three_le_level_of_ne_one hχ
        have : (3 : ℝ) ≤ q := by exact_mod_cast hq
        linarith)
      gcongr
    _ = _ := by ring

private theorem perron_polynomial_bounds {v ℓ : ℝ} (hv : 0 ≤ v) (hℓ : 1 ≤ ℓ) :
    let L := √v + ℓ
    let u := v / L
    0 ≤ u ∧ v ^ 2 ≤ (ℓ * (u + 2)) ^ 4 ∧ L ^ 3 ≤ (ℓ * (u + 2)) ^ 4 := by
  intro L u
  have hL : 1 ≤ L := by dsimp only [L]; linarith [sqrt_nonneg (v)]
  have hu : 0 ≤ u := div_nonneg hv (by linarith : 0 ≤ L)
  have hlog : u * L = v := div_mul_cancel₀ _ (by linarith : L ≠ 0)
  have hscale : L ≤ ℓ * (u + 2) := sqrt_add_le_mul_div_add_two hv hℓ
  have hlin : v ^ 2 ≤ (ℓ * (u + 2)) ^ 4 := by
    rw [← hlog, show (4 : ℕ) = 2 * 2 from by norm_num, pow_mul]
    gcongr
    have huk : u ≤ ℓ * (u + 2) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ u + 2) (by linarith : 0 ≤ ℓ - 1)]
    calc
      u * L ≤ (ℓ * (u + 2)) * (ℓ * (u + 2)) :=
        mul_le_mul huk hscale (by linarith) (by positivity)
      _ = _ := by ring
  have hcub : L ^ 3 ≤ (ℓ * (u + 2)) ^ 4 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ L) hscale 3).trans
      (pow_le_pow_right₀ (by nlinarith) (by norm_num))
  exact ⟨hu, hlin, hcub⟩

private theorem exists_perron_decay {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u →
      (u + 2) ^ 4 * exp (-(a / 4 * u)) ≤ D := by
  let b := a / 4
  have hb : 0 < b := by positivity
  refine ⟨((4 : ℕ).factorial * exp b / b ^ 4) * exp b, by positivity, fun u hu ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (one_add_pow_mul_exp_neg_mul_le hb (t := u + 1) (by linarith) 4) (exp_pos b).le
  simpa only [show 1 + (u + 1) = u + 2 by ring, mul_assoc, ← exp_add,
    show -b * (u + 1) + b = -(b * u) by ring] using h

/-- Uniform prime number estimate for nonprincipal Dirichlet characters. The two positive
constants are independent of the character and the modulus. The cutoff is inclusive.
For an imprimitive character, the bound uses the modulus. -/
theorem character_psi_le :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ x : ℝ, 3 ≤ x →
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤
          C * x * log q ^ 4 * exp (-c * (log x / (√(log x) + log q))) := by
  obtain ⟨a, ha, B, hB, hbox⟩ := exists_uniform_logDeriv_perron_rectangle
  obtain ⟨A, hA, hperron⟩ := exists_perron_rectangle_estimate
  obtain ⟨D, hD, hdecay⟩ := exists_perron_decay ha
  let K := 25 * A + (4 + 4 * exp 1) * B
  refine ⟨a / 4, by positivity, K * D, by dsimp only [K]; positivity,
    fun {q} _ χ hχ x hx ↦ ?_⟩
  let L := √(log x) + log q
  let u := log x / L
  let T := exp (a * u / 2)
  let σ := 1 - a / L
  obtain ⟨⟨hT, hTx, hσ, hσ₁, hleft⟩, hG⟩ := hbox χ hχ hx
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  have hlogq := (one_lt_log_of_three_le hq).le
  obtain ⟨hu, hlin, hcub⟩ := perron_polynomial_bounds
    (log_nonneg (by linarith : 1 ≤ x)) hlogq
  have hdec := hdecay u hu
  have he (s : ℂ) (hs : σ ≤ s.re) (hi : s.im ∈ Icc (-T) T) :=
    hG s hs (abs_le.mpr hi)
  have hmain : ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤
      (25 * A * log x ^ 2 + (4 + 4 * exp 1) * (B * L ^ 3)) * (x / T) :=
    hperron χ hx hT hTx hσ hσ₁ hleft
      (fun s hs ↦ (he s (mem_reProdIm.mp hs).1.1
        (mem_reProdIm.mp hs).2).1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (he s (mem_reProdIm.mp hs).1.1 (mem_reProdIm.mp hs).2).2)
  calc
    _ ≤ (K * (log q * (u + 2)) ^ 4) * (x / T) := hmain.trans (by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ 25 * A * (log q * (u + 2)) ^ 4 +
            (4 + 4 * exp 1) * (B * (log q * (u + 2)) ^ 4) := by gcongr
        _ = _ := by dsimp only [K]; ring)
    _ = K * x * log q ^ 4 * ((u + 2) ^ 4 * exp (-(a / 4 * u))) * exp (-(a / 4 * u)) := by
      rw [show T = exp (a * u / 2) from rfl, div_eq_mul_inv, ← exp_neg, mul_pow]
      rw [show -(a * u / 2) = -(a / 4 * u) + -(a / 4 * u) from by ring, exp_add]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec
        (show 0 ≤ K * x * log q ^ 4 from by dsimp only [K]; positivity)) (exp_nonneg (-(a / 4 * u)))
      convert h using 1
      rw [show -(a / 4) * (log x / (√(log x) + log q)) = -(a / 4 * u) from neg_mul _ _]
      ring


/-- **The uniform character estimate for moduli up to `exp (b √(log x))`.** For every `b` there
are `c > 0` and `C > 0` such that `‖∑_{n ≤ x} χ(n) Λ(n)‖ ≤ C x exp (-c √(log x))` for every
nonprincipal Dirichlet character `χ` modulo `q` and every `x ≥ 1` with `log q ≤ b √(log x)`.
The constants depend only on `b`. -/
theorem exists_norm_sum_mul_vonMangoldt_le_mul_exp_neg_mul_sqrt_log (b : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ x : ℝ, 1 ≤ x → log q ≤ b * √(log x) →
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ C * x * exp (-c * √(log x)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, h⟩ := character_psi_le
  set b' := max b 0
  have hb' : 0 ≤ b' := le_max_right _ _
  set a := c₀ / (1 + b')
  have ha : 0 < a := by positivity
  set K : ℝ := (Nat.factorial 4 : ℝ) / (a / 2) ^ 4
  refine ⟨a / 2, by positivity, C₀ * b' ^ 4 * K + (log 4 + 4) * exp (2 * (a / 2)), by positivity,
    fun {q} _ χ hχ x hx hqx ↦ ?_⟩
  have hx₀ : 0 < x := by linarith
  set s := √(log x)
  have hs₀ : 0 ≤ s := sqrt_nonneg _
  have hss : s ^ 2 = log x := sq_sqrt (log_nonneg hx)
  rcases lt_or_ge x 3 with hx₃ | hx₃
  · -- Below `3`, the trivial bound `‖∑ χ(n) Λ(n)‖ ≤ ψ(x) ≤ (log 4 + 4) x` suffices.
    have hs₂ : s ≤ 2 := by nlinarith [log_le_sub_one_of_pos hx₀]
    have hψ : ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)‖ ≤ (log 4 + 4) * x := by
      rw [← zero_add 1, Icc_add_one_left_eq_Ioc]
      exact (χ.norm_sum_mul_vonMangoldt_le_psi x).trans (Chebyshev.psi_le_const_mul_self hx₀.le)
    have he : 1 ≤ exp (2 * (a / 2)) * exp (-(a / 2) * s) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith)
    calc
      _ ≤ (log 4 + 4) * x * (exp (2 * (a / 2)) * exp (-(a / 2) * s)) :=
        hψ.trans (le_mul_of_one_le_right (by positivity) he)
      _ = (log 4 + 4) * exp (2 * (a / 2)) * x * exp (-(a / 2) * s) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · -- From `3` on, `log q ≤ b' s` turns the bound of `character_psi_le` into this one.
    have hlq₀ : 0 ≤ log q := log_natCast_nonneg q
    have hlq : log q ≤ b' * s := hqx.trans (mul_le_mul_of_nonneg_right (le_max_left b 0) hs₀)
    have hsum : 0 < s + log q := by linarith [sqrt_pos.2 (log_pos (by linarith : 1 < x))]
    have hexp : exp (-c₀ * (log x / (s + log q))) ≤ exp (-a * s) := by
      refine exp_le_exp.2 ?_
      rw [neg_mul, neg_mul, neg_le_neg_iff, ← hss, mul_div_assoc', le_div_iff₀ hsum]
      calc
        a * s * (s + log q) ≤ a * s * ((1 + b') * s) := by gcongr; linarith
        _ = c₀ * s ^ 2 := by simp only [a]; field_simp
    have hpow : log q ^ 4 ≤ b' ^ 4 * s ^ 4 := mul_pow b' s 4 ▸ pow_le_pow_left₀ hlq₀ hlq 4
    have hK : s ^ 4 * exp (-(a / 2) * s) ≤ K := pow_mul_exp_neg_mul_le (by positivity) hs₀ 4
    calc
      _ ≤ C₀ * x * log q ^ 4 * exp (-c₀ * (log x / (s + log q))) := h χ hχ x hx₃
      _ ≤ C₀ * x * (b' ^ 4 * s ^ 4) * exp (-a * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hexp (exp_nonneg _)
          (by positivity)
      _ = C₀ * b' ^ 4 * x * (s ^ 4 * exp (-(a / 2) * s)) * exp (-(a / 2) * s) := by
        rw [show -a * s = -(a / 2) * s + -(a / 2) * s by ring, exp_add]
        ring
      _ ≤ C₀ * b' ^ 4 * x * K * exp (-(a / 2) * s) := by gcongr
      _ = C₀ * b' ^ 4 * K * x * exp (-(a / 2) * s) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

end TauCeti
