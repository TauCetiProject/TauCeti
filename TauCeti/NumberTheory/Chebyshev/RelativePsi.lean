/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.CharacterExpansion
import TauCeti.NumberTheory.Chebyshev.LinnikError
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Linnik
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# From primitive explicit formulas to relative Chebyshev errors

In the power range of Linnik's theorem, one must bound the error relative to the main
term *with* the exceptional-zero correction, even when that correction nearly cancels
it. Average the primitive-character error bounds using orthogonality. The ordinary
Perron errors are averaged, but the high zeros are counted collectively so that their
log-free density bound is used without a loss by the number of characters.

For this use of zero density and repulsion see Iwaniec–Kowalski, *Analytic Number
Theory*, Chapter 18, and Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339, §4.
-/

public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace Chebyshev

open Classical in
private theorem abs_psiAP_sub_exceptional_le_of_individual_errors {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) {x : ℝ} (hx : 1 ≤ x) (χ₁ : DirichletCharacter ℂ q)
    (E R : ℝ) (Z : DirichletCharacter ℂ q → ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) -
        ((if χ = 1 then (x : ℂ) else 0) - (if χ = χ₁ then (E : ℂ) else 0))‖ ≤ R + Z χ) :
    |psiAP q a x - (x - (χ₁ a).re * E) / q.totient| ≤
      R + (∑ χ, Z χ) / (q.totient : ℝ) + 2 * log q * log x := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hcard : (#q.primeFactors : ℝ) ≤ 2 * log q := by
    have ht (p : ℕ) (hp : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hsum : (#q.primeFactors : ℝ) * log 2 ≤ log q := calc
      _ = ∑ _p ∈ q.primeFactors, log 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ q.primeFactors, log p :=
        sum_le_sum fun p hp ↦ log_le_log zero_lt_two (ht p hp)
      _ ≤ _ := Nat.sum_primeFactors_log_le q
    have hlog : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (#q.primeFactors))]
  refine (abs_psiAP_sub_exceptional_le_mean_primitiveCharacter_error_add ha x χ₁ E).trans ?_
  rw [max_eq_left hx]
  calc
    _ ≤ (∑ χ, (R + Z χ)) / (q.totient : ℝ) + 2 * log q * log x :=
      add_le_add (div_le_div_of_nonneg_right (sum_le_sum fun χ _ ↦ h χ) hφ.le)
        (mul_le_mul_of_nonneg_right hcard (log_nonneg hx))
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, add_div]
      rw [mul_div_cancel_left₀ _ hφ.ne']

-- The effective real-zero gap pays for the smaller Chebyshev main term, also when the
-- character is imprimitive. The `none` branch uses a zero coefficient, not a zero of L.
private theorem exists_perron_errors_le_relative_of_quadratic_zero :
    ∃ P > (0 : ℝ), ∀ {q : ℕ} [NeZero q] {x : ℝ}, 2 ≤ q → (q : ℝ) ^ (32 : ℝ) ≤ x →
      ∀ (χ₁ : DirichletCharacter ℂ q) (β : Option ℝ),
      (∀ b ∈ β, 1 / 2 ≤ b ∧ χ₁ ≠ 1 ∧ χ₁.IsQuadratic ∧ χ₁.LFunction b = 0) →
      ∀ {a : ℝ}, a ≤ 1 →
      let T := (q : ℝ) ^ 2 * exp (√(log x))
      let B := x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 +
        √x * log x * log (q * (T + 2)) ^ 2
      let M := (x - a * β.elim 0 (fun b ↦ x ^ b / b)) / (q.totient : ℝ)
      1 ≤ x ∧ 0 ≤ B ∧ 0 ≤ M ∧ (∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) ∧
        B + log q * log x ≤ P * exp (-√(log x) / 2) * M := by
  let d := min (log goldenRatio / 512) (1 / 2)
  have hd : 0 < d := lt_min (div_pos (log_pos one_lt_goldenRatio) (by norm_num)) (by norm_num)
  obtain ⟨P, hP, hperron⟩ := TauCeti.exists_perron_errors_le_mul_sub_mul_rpow_div hd
  refine ⟨P, hP, ?_⟩
  intro q _ x hq hqx χ₁ β hb a ha T B M
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hx₀ : exp 16 ≤ x := calc
    _ ≤ exp (32 * log (q : ℝ)) := by gcongr; linarith [log_le_log zero_lt_two hq₂, log_two_gt_d9]
    _ = (q : ℝ) ^ (32 : ℝ) := by rw [rpow_def_of_pos (by positivity), mul_comm]
    _ ≤ _ := hqx
  have hx₁ : 1 ≤ x := (one_le_exp_iff.mpr (by norm_num)).trans hx₀
  have hx₁₆ : (q : ℝ) ^ (16 : ℕ) ≤ x := by
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le hq₁ (by norm_num)).trans hqx
  have hβgap (b : ℝ) (h : b ∈ β) : d / (q : ℝ) ≤ 1 - b :=
    (div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans
      (by simpa only [div_div] using (DirichletCharacter.div_level_le_one_sub_of_LFunction_eq_zero
        (hb b h).2.2.1 (hb b h).2.1 (hb b h).2.2.2))
  have hβ (b : ℝ) (h : b ∈ β) : b ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨(hb b h).1, by linarith [hβgap b h, div_pos hd (by positivity : 0 < (q : ℝ))]⟩
  have hP' : B + log q * log x ≤ P * exp (-√(log x) / 2) * M := by
    cases β with
    | none =>
      simpa [B, M, T] using hperron (q := q) (β := 1 / 2) (a := 0)
        (by omega) hx₀ hx₁₆ le_rfl
        ((div_le_self hd.le hq₁).trans ((min_le_right _ _ : d ≤ (1 / 2 : ℝ)).trans (by norm_num)))
        zero_le_one
    | some b =>
      exact hperron (by omega) hx₀ hx₁₆ (hβ b (by simp)).1 (hβgap b (by simp)) ha
  have hlogx := log_nonneg hx₁
  have hB : 0 ≤ B := by
    have := log_nonneg (one_le_mul_of_one_le_of_one_le hq₁ hx₁)
    dsimp only [B, T]
    positivity
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right
    ((add_nonneg hB (mul_nonneg (log_nonneg hq₁) hlogx)).trans hP') (by positivity)
  exact ⟨hx₁, hB, hM, hβ, hP'⟩

-- Combine the two relative errors at the slower of their two decay rates.
private theorem add_le_relative_of_perron_and_high_zero_bounds {q x c K P D B Z M : ℝ}
    (hq : 1 ≤ q) (hx : 1 ≤ x) (hP : 0 ≤ P) (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hperron : B + log q * log x ≤ P * exp (-√(log x) / 2) * M)
    (hzero : Z ≤ D * (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) * M) :
    let c' := min (c / 20) (1 / 2)
    K * B + Z + 2 * log q * log x ≤ (D + max K 2 * P) *
      (exp (-c' * log x / log q) + exp (-c' * √(log x))) * M := by
  intro c'
  have hlogq := log_nonneg hq
  have hlogx := log_nonneg hx
  have hlog : 0 ≤ log q * log x := mul_nonneg hlogq hlogx
  have herror : K * B + 2 * log q * log x ≤ max K 2 * (B + log q * log x) := by
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right (le_max_left K 2) hB,
      mul_le_mul_of_nonneg_right (le_max_right K 2) hlog]
  have h₁ : exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x)) ≤
      exp (-c' * log x / log q) + exp (-c' * √(log x)) := by
    gcongr <;> exact min_le_left ..
  have h₂ : exp (-√(log x) / 2) ≤ exp (-c' * log x / log q) + exp (-c' * √(log x)) := by
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_right (min_le_right (c / 20) (1 / 2)) (sqrt_nonneg (log x))]
  calc
    _ ≤ Z + max K 2 * (B + log q * log x) := by linarith only [herror]
    _ ≤ _ := by
      rw [add_mul, add_mul]
      refine add_le_add (hzero.trans (by gcongr)) ?_
      calc
        _ ≤ max K 2 * (P * exp (-√(log x) / 2) * M) := by gcongr
        _ = max K 2 * P * exp (-√(log x) / 2) * M := by ring
        _ ≤ _ := by gcongr

open Classical in
/-- Assemble a relative Chebyshev estimate from primitive-character explicit-formula bounds.
`S χ` lists the retained high zeros for the primitive source of `χ`, and `m` gives their
multiplicities. Their gap and cumulative count are hypotheses; the error bound for each
individual character need only include the lower-order Perron terms and the weighted sum
from `S χ`. If `β` is present, it is a real zero of the nonprincipal quadratic character `χ₁`
and is omitted from the high-zero lists used to bound those errors. Taking `β = none` gives
the estimate without an exceptional term. -/
theorem exists_abs_psiAP_sub_exceptional_le_of_primitive_errors
    {A κ c C K : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    ∃ L > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ C' > (0 : ℝ),
      ∀ {q : ℕ} [NeZero q] {a : ZMod q}, 2 ≤ q → IsUnit a →
        ∀ {x : ℝ}, (q : ℝ) ^ L ≤ x →
        ∀ (χ₁ : DirichletCharacter ℂ q) (β : Option ℝ),
        (∀ b ∈ β, 1 / 2 ≤ b ∧ χ₁ ≠ 1 ∧ χ₁.IsQuadratic ∧ χ₁.LFunction b = 0) →
        ∀ (S : DirichletCharacter ℂ q → Finset ℂ) (m : DirichletCharacter ℂ q → ℂ → ℕ),
        let T := (q : ℝ) ^ 2 * exp (√(log x))
        let ℒ := log (q * (T + 2))
        let D := β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)
        let E := β.elim 0 (fun b ↦ x ^ b / b)
        let B := x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 +
          √x * log x * ℒ ^ 2
        (∀ χ, ∀ ρ ∈ S χ, 1 / 2 ≤ ρ.re ∧ max (c / ℒ) (κ / ℒ * log D⁻¹) ≤ 1 - ρ.re) →
        (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, (∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ ↦ σ ≤ ρ.re),
          (m χ ρ : ℝ)) ≤ C * exp (A * ℒ * (1 - σ))) →
        (∀ χ, ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) -
          ((if χ = 1 then (x : ℂ) else 0) - (if χ = χ₁ then (E : ℂ) else 0))‖ ≤
          K * B + ∑ ρ ∈ S χ, (m χ ρ : ℝ) * (4 * x ^ ρ.re)) →
        |psiAP q a x - (x - (χ₁ a).re * E) / q.totient| ≤
          C' * (exp (-c' * log x / log q) + exp (-c' * √(log x))) *
            ((x - (χ₁ a).re * E) / q.totient) := by
  obtain ⟨L₀, _, hzeros⟩ :=
    TauCeti.exists_pos_sum_mul_le_linnik_relative_of_cumulative_le (A := A) hκ
  obtain ⟨P, hP, hperron⟩ := exists_perron_errors_le_relative_of_quadratic_zero
  let c' := min (c / 20) (1 / 2)
  let C' := 32 * max C 0 * max 1 κ⁻¹ + max K 2 * P
  refine ⟨max 32 L₀, by positivity, c', lt_min (by positivity) (by norm_num), C',
    by dsimp [C']; positivity, ?_⟩
  intro q _ a hq ha x hx χ₁ β hb S m T ℒ D E B hgap hcount herr
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by linarith
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have ha₁ : (χ₁ a).re ≤ 1 := (Complex.re_le_norm _).trans (χ₁.norm_le_one a)
  let M := (x - (χ₁ a).re * E) / (q.totient : ℝ)
  obtain ⟨hx₁, hB, hM, hβ, hP'⟩ := hperron hq
    ((rpow_le_rpow_of_exponent_le hq₁ (le_max_left ..)).trans hx) χ₁ β hb ha₁
  have hzsum := hzeros (C := max C 0) hc.le hq₂
    ((rpow_le_rpow_of_exponent_le hq₁ (le_max_right ..)).trans hx)
    (s := univ.sigma S) (fun i ↦ i.2) (fun i ↦ m i.1 i.2) (fun i ↦ 4 * x ^ i.2.re)
    β (fun _ ↦ ha₁) hβ
    (fun i hi ↦ ⟨(hgap i.1 i.2 (mem_sigma.mp hi).2).1, le_rfl⟩)
    (fun i hi ↦ (hgap i.1 i.2 (mem_sigma.mp hi).2).2) ?_
  · rw [sum_sigma] at hzsum
    have hmain : x - β.elim 0 (fun b ↦ (χ₁ a).re * (x ^ b / b)) = M * q.totient := by
      dsimp only [M]
      rw [div_mul_cancel₀ _ hφ.ne']
      cases β <;> simp [E]
    rw [hmain] at hzsum
    have hZ : (∑ χ, ∑ ρ ∈ S χ, (m χ ρ : ℝ) * (4 * x ^ ρ.re)) / q.totient ≤
        32 * max C 0 * max 1 κ⁻¹ *
          (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) * M :=
      (div_le_iff₀ hφ).2 (hzsum.trans_eq (by ring))
    have hψ := abs_psiAP_sub_exceptional_le_of_individual_errors ha hx₁ χ₁ E _ _ herr
    exact hψ.trans (add_le_relative_of_perron_and_high_zero_bounds
      hq₁ hx₁ hP.le (by positivity) hB hM hP' hZ)
  · intro σ hσ
    rw [filter_sigma, sum_sigma]
    exact (hcount σ hσ).trans (by gcongr; exact le_max_left ..)

end Chebyshev
