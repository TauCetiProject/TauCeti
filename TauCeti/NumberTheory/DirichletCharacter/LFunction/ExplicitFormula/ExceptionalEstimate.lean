/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ExplicitFormula.Dyadic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PerronHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.UniformTransfer
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Dirichlet
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionalSplit

/-!
# Uniform exceptional-term estimates from half-interval Dirichlet formulas

A sharp half-interval explicit formula implies a conductor-uniform estimate for the full
character prime sum. Capped reciprocal counting controls both the rounding cost of the dyadic
endpoints and the part of the spectrum in the zero-free region. The possible exceptional term
is selected independently of the summation cutoff, so the resulting bound can be integrated
in partial summation for the Riesz remainder.

The full-range estimate is the form of Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 5.27
that retains the possible real exceptional zero.
-/

public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace DirichletCharacter

private theorem sum_order_le_of_capped_count {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {T : ℝ} (hT : 0 ≤ T) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ.re ∈ Set.Ioo 0 1 ∧ |ρ.im| ≤ T) {B : ℝ}
    (hcount : ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * min 1 ‖ρ‖⁻¹ ≤ B) :
    ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ (T + 1) * B := by
  rw [← div_le_iff₀' (by positivity : 0 < T + 1), sum_div]
  refine (sum_le_sum fun ρ hρ ↦ ?_).trans hcount
  rw [div_eq_mul_inv]
  gcongr
  obtain ⟨hr, hi⟩ := hZ ρ hρ
  apply le_min (inv_le_one_of_one_le₀ (by linarith))
  rcases eq_or_ne ρ 0 with rfl | hn
  · simp at hr
  exact inv_anti₀ (norm_pos_iff.mpr hn) ((Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [abs_of_pos hr.1]
    linarith [hr.2]))

private theorem halving_error_le {q X T C A : ℝ} {J : ℕ}
    (hq : 3 ≤ q) (hT : 2 ≤ T) (hTX : T ≤ X)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hJ : J ≤ Nat.log 2 ⌊X⌋₊) :
    C * (2 * X / T + J) * log (q * X) ^ 2 +
        ((T + 1) * (A * log (q * (T + 2)) ^ 2)) * ((J : ℝ) / 2 + 1) +
        (log 4 + 4) * T ≤
      (2 * C + 18 * A + 6) * (X / T * log (q * X) ^ 2 + T * log (q * X) ^ 3) := by
  have hX : 1 ≤ X := by linarith
  have hqX : 3 ≤ q * X := hq.trans (le_mul_of_one_le_right (by linarith) hX)
  have hL₁ : 1 ≤ log (q * X) := (le_log_iff_exp_le (by linarith)).2
    (exp_one_lt_three.le.trans hqX)
  have hlog2 : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hlog4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hlogX := log_le_log (by linarith : 0 < X)
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ q by linarith))
  have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hJ' : (J : ℝ) ≤ 2 * log (q * X) := by
    have hb := (Nat.cast_le.mpr hJ).trans (natLog_le_logb ⌊X⌋₊ 2)
    rw [logb, Nat.cast_ofNat, le_div_iff₀ (by linarith : 0 < log 2)] at hb
    have hf := log_le_log (by exact_mod_cast (show 0 < ⌊X⌋₊ by omega))
      (Nat.floor_le (by positivity : 0 ≤ X))
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) J)]
  have hlogT : log (q * (T + 2)) ≤ 2 * log (q * X) := by
    have hp : 0 < q * X := by positivity
    calc
      _ ≤ log (2 * (q * X)) := log_le_log (by positivity) (by
        nlinarith [mul_le_mul_of_nonneg_left (show T + 2 ≤ 2 * X by linarith)
          (show 0 ≤ q by linarith)])
      _ ≤ _ := by
        rw [log_mul two_ne_zero hp.ne']
        linarith [log_le_log two_pos (show 2 ≤ q * X by linarith)]
  have hcount : (T + 1) * (A * log (q * (T + 2)) ^ 2) * ((J : ℝ) / 2 + 1) ≤
      18 * A * (T * log (q * X) ^ 3) := by
    calc
      _ ≤ (3 * T / 2) * (A * (2 * log (q * X)) ^ 2) * (3 * log (q * X)) := by
        gcongr <;> try linarith
        exact log_nonneg (by nlinarith)
      _ = _ := by ring
  have hblocks : C * (2 * X / T + J) * log (q * X) ^ 2 ≤
      2 * C * (X / T * log (q * X) ^ 2 + T * log (q * X) ^ 3) := by
    calc
      _ ≤ C * (2 * X / T + 2 * T * log (q * X)) * log (q * X) ^ 2 := by
        gcongr
        exact hJ'.trans (by nlinarith)
      _ = _ := by ring
  have htail : (log 4 + 4) * T ≤ 6 * (T * log (q * X) ^ 3) := by
    calc
      _ ≤ 6 * T := by gcongr; linarith
      _ ≤ _ := by nlinarith [one_le_pow₀ hL₁ (n := 3)]
  have hbudget : T * log (q * X) ^ 3 ≤ X / T * log (q * X) ^ 2 +
      T * log (q * X) ^ 3 := le_add_of_nonneg_left (by positivity)
  exact (add_le_add (add_le_add hblocks (hcount.trans (mul_le_mul_of_nonneg_left hbudget
    (by positivity)))) (htail.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num)))).trans_eq
      (by ring)

/-- At a height above the initial block cutoff, the summed half-interval errors have the
whole-range Perron budget, with analytic multiplicities and a lower endpoint in `[1,T]`. -/
private theorem exists_perron_budget_of_half_interval {N k₀ : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {X T A C : ℝ} (Z : Finset ℂ) (hN : 3 ≤ N)
    (hT : 2 ≤ T) (hk₀ : k₀ ≤ T) (hTX : T ≤ X) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hZ : ∀ ρ ∈ Z, ρ.re ∈ Set.Ioo 0 1 ∧ |ρ.im| ≤ T)
    (hcount : ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * min 1 ‖ρ‖⁻¹ ≤
      A * log (N * (T + 2)) ^ 2)
    (hblock : ∀ k : ℕ, k₀ ≤ k → T ≤ k →
      ‖(∑ n ∈ Ioc (k / 2) k, χ n * (Λ n : ℂ)) +
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (((k : ℂ) ^ ρ - ((k : ℂ) / 2) ^ ρ) / ρ)‖ ≤
        C * ((k : ℝ) / T + 1) * log ((N : ℝ) * k) ^ 2) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ T ∧
      ‖(∑ n ∈ Ioc 0 ⌊X⌋₊, χ n * (Λ n : ℂ)) +
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
        (2 * C + 18 * A + 6) * (X / T * log ((N : ℝ) * X) ^ 2 + T * log ((N : ℝ) * X) ^ 3) := by
  have hK : 2 ≤ max k₀ ⌈T⌉₊ := le_max_of_le_right (by simpa using Nat.ceil_mono hT)
  have hX : 1 ≤ X := by linarith
  obtain ⟨J, hJ, -, hpos, ha, herr⟩ :=
    χ.exists_norm_sum_mul_vonMangoldt_add_sum_mul_cpow_sub_cpow_div_le_of_half_interval Z
      (analyticOrderNatAt χ.LFunction) hX (by linarith) hK hC (fun ρ hρ ↦ (hZ ρ hρ).1.2.le)
      (fun k h₀ hk _ ↦ hblock k h₀ hk)
  rw [max_eq_right hk₀] at ha herr
  refine ⟨(⌊X⌋₊ / 2 ^ J : ℕ), by exact_mod_cast hpos, ha.le, herr.trans ?_⟩
  have horders := sum_order_le_of_capped_count χ (by linarith) Z hZ hcount
  refine le_trans ?_ (halving_error_le (A := A) (C := C) (by exact_mod_cast hN)
    hT hTX hC hA hJ)
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right horders (by positivity : 0 ≤ (J : ℝ) / 2 + 1))) le_rfl

open scoped Classical in
-- Remove the exceptional zero without changing the multiplicities of any other terms.
private theorem exists_remove_exceptional_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {T X a : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (ha : 0 ≤ a) (Z : Finset ℂ)
    (hZ : ∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ ρ.re ∈ Set.Ioo 0 1 ∧ |ρ.im| ≤ T)
    (exc : Option ℝ)
    (he : ∀ β ∈ exc, χ.LFunction β = 0 ∧ 1 / 2 ≤ β ∧ β < 1 ∧
      analyticOrderNatAt χ.LFunction β = 1) :
    ∃ β : ℝ, ∃ e : ℝ, 1 / 2 ≤ β ∧ β ≤ 1 ∧ |e| ≤ 1 ∧
      e * (X ^ β / β) = exc.elim 0 (fun b ↦ X ^ b / b) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        (((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) =
        (∑ ρ ∈ Z.filter (fun ρ ↦ exc.map Complex.ofReal ≠ some ρ),
          (analyticOrderNatAt χ.LFunction ρ : ℂ) * (((X : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) +
        ((e * ((X ^ β - a ^ β) / β) : ℝ) : ℂ) := by
  cases exc with
  | none => exact ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, by simp, by simp⟩
  | some β =>
    obtain ⟨hz, hβ, hβ₁, hm⟩ := he β (by simp)
    have hb : (β : ℂ) ∈ Z := (hZ _).mpr ⟨hz, by
      simpa using And.intro (by linarith : 0 < β) hβ₁, by simpa using hT⟩
    refine ⟨β, 1, hβ, hβ₁.le, by simp, by simp, ?_⟩
    have hf : Z.filter (fun ρ ↦ (some β : Option ℝ).map Complex.ofReal ≠ some ρ) =
        Z.erase (β : ℂ) := by ext ρ; simp [ne_comm, and_comm]
    rw [hf, ← sum_erase_add _ _ hb, hm]
    simp [Complex.ofReal_cpow hX, Complex.ofReal_cpow ha]

-- This cutoff keeps the final dyadic endpoint below the selected Perron height.
private theorem perron_height_above_cutoff {q X : ℝ} (k₀ : ℕ) (hq : exp 1 ≤ q)
    (hX : exp (4 + (k₀ : ℝ) ^ 2) ≤ X) (hqX : q ≤ √X) :
    let T := max (exp (√(log X))) q
    exp 4 ≤ X ∧ (k₀ : ℝ) ≤ T ∧ T ≤ X := by
  intro T
  have hX₀ : exp 4 ≤ X := (exp_le_exp.mpr (by linarith [sq_nonneg (k₀ : ℝ)])).trans hX
  have hl := (le_log_iff_exp_le ((exp_pos _).trans_le hX)).mpr hX
  refine ⟨hX₀, ?_, ?_⟩
  · calc
      _ = √((k₀ : ℝ) ^ 2) := (sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ √(log X) := sqrt_le_sqrt (by linarith)
      _ ≤ exp (√(log X)) := by linarith [add_one_le_exp (√(log X))]
      _ ≤ T := le_max_left ..
  · obtain ⟨_, _, hheight⟩ := TauCeti.exists_perron_height_mem_Icc_and_error_le one_pos
    exact (hheight hq hX₀ hqX).1.2.trans (sqrt_le_self_iff.mpr (Or.inr (by
      linarith [add_one_le_exp (4 : ℝ)])))

/-- The uniform half-interval explicit formula implies a conductor-uniform prime number estimate
with the real exceptional term retained. The input specifies the actual zeros in the open
critical strip, with analytic multiplicity. The exceptional window and its simple real zero,
if present, do not depend on the prime sum cutoff. The initial estimate uses `N ≤ √X`;
the complementary range is covered by the Chebyshev bound. -/
theorem exists_norm_sum_mul_vonMangoldt_add_exceptional_le_of_half_interval
    (k₀ : ℕ) (B : ℝ)
    (hhalf : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
        (∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ ρ.re ∈ Set.Ioo 0 1 ∧ |ρ.im| ≤ T) ∧
        ∀ k : ℕ, k₀ ≤ k → T ≤ k →
          ‖(∑ n ∈ Ioc (k / 2) k, χ n * (Λ n : ℂ)) +
            ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              (((k : ℂ) ^ ρ - ((k : ℂ) / 2) ^ ρ) / ρ)‖ ≤
            B * ((k : ℝ) / T + 1) * log ((N : ℝ) * k) ^ 2) :
    ∃ d : ℝ, 0 < d ∧ ∃ c : ℝ, 0 < c ∧ ∃ C > 0,
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
        ∃ exc : Option ℝ,
          (∀ β, exc = some β ↔ 1 - d / log N < β ∧ χ.LFunction β = 0) ∧
          (∀ β ∈ exc, χ ^ 2 = 1 ∧ 1 / 2 < β ∧ β < 1 ∧
            analyticOrderNatAt χ.LFunction β = 1) ∧
          ∀ X > 1,
            ‖(∑ n ∈ Icc 1 ⌊X⌋₊, χ n * (Λ n : ℂ)) +
              ((exc.elim (0 : ℝ) (fun β ↦ X ^ β / β) : ℝ) : ℂ)‖ ≤
              C * X * log N ^ 4 * exp (-c * (log X / (√(log X) + log N))) := by
  classical
  obtain ⟨d, hd, -, hsplit⟩ := TauCeti.LFunctions.exists_exceptionalZero_split
  obtain ⟨A, hA, hcount⟩ := TauCeti.exists_sum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le
  let D := 2 * max B 0 + 18 * A + 6
  obtain ⟨c, hc, C, _, hperron⟩ := TauCeti.exists_norm_add_exceptionalTerm_le_of_perron_estimate
    hd D
  let X₀ := exp (4 + (k₀ : ℝ) ^ 2)
  obtain ⟨C', hC', hextend⟩ := exists_norm_sum_mul_vonMangoldt_add_rpow_div_le c C X₀
  refine ⟨d, hd, c, hc, C', hC', fun {N} _ χ hp hχ ↦ ?_⟩
  obtain ⟨exc, he, hreal, hregion⟩ := hsplit N χ hχ
  refine ⟨exc, he, fun β hβ ↦ hreal β (by simpa using hβ), ?_⟩
  have hN := three_le_level_of_ne_one hχ
  have hq : exp 1 ≤ (N : ℝ) := exp_one_lt_three.le.trans (by exact_mod_cast hN)
  suffices hlarge : ∀ X ≥ X₀, (N : ℝ) ≤ √X →
      ‖(∑ n ∈ Icc 1 ⌊X⌋₊, χ n * (Λ n : ℂ)) +
          ((exc.elim (0 : ℝ) (fun β ↦ X ^ β / β) : ℝ) : ℂ)‖ ≤
        C * X * log N ^ 4 * exp (-c * (log X / (√(log X) + log N))) by
    cases exc with
    | none =>
      simpa using hextend χ (β := 1 / 2) (e := 0) hq le_rfl (by norm_num) (by simp)
        (fun X _ hX hNX ↦ by simpa using hlarge X hX hNX)
    | some β =>
      obtain ⟨_, hβ, hβ₁, _⟩ := hreal β rfl
      simpa using hextend χ (e := 1) hq hβ.le hβ₁.le (by simp)
        (fun X _ hX hNX ↦ by simpa using hlarge X hX hNX)
  intro X hX hNX
  obtain ⟨hX₀, hk₀, hTX⟩ := perron_height_above_cutoff k₀ hq hX hNX
  let T := max (exp (√(log X))) (N : ℝ)
  have hT : 2 ≤ T := (by exact_mod_cast (show 2 ≤ N by omega) : (2 : ℝ) ≤ N).trans (le_max_right ..)
  obtain ⟨Z, hZ, hb⟩ := hhalf χ hp hχ T hT
  have hstrip (ρ) (hr : ρ ∈ Z) := (hZ ρ).mp hr
  have hcZ := hcount χ hp T Z (fun ρ hr ↦
    ⟨Set.Ioo_subset_Icc_self (hstrip ρ hr).2.1, (hstrip ρ hr).2.2⟩)
  obtain ⟨a, ha, haT, hbound⟩ := χ.exists_perron_budget_of_half_interval Z hN hT hk₀ hTX
    hA.le (le_max_right B 0) (fun ρ hr ↦ (hstrip ρ hr).2) hcZ (fun k hk hkT ↦
      (hb k hk hkT).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity)) (sq_nonneg _)))
  obtain ⟨β, e, hβ, hβ₁, he₁, heterm, hsep⟩ := χ.exists_remove_exceptional_zero
    (T := T) (X := X) (a := a) (by linarith) ((exp_pos _).le.trans hX) (by linarith)
    Z hZ exc (fun β hb ↦ by
      obtain ⟨_, h₁, h₂, h₃⟩ := hreal β (by simpa using hb)
      exact ⟨((he β).mp (by simpa using hb)).2, h₁.le, h₂, h₃⟩)
  rw [hsep, ← add_assoc, ← Icc_add_one_left_eq_Ioc (0 : ℕ)] at hbound
  rw [← heterm]
  refine hperron hq hX₀ hNX _ _ _ a β e ha haT hβ hβ₁ he₁ (fun ρ hρ ↦ ?_) ?_ hbound
  · obtain ⟨hρ, hne⟩ := mem_filter.mp hρ
    exact hregion T ρ (hstrip ρ hρ).2.2 (hstrip ρ hρ).1 hne
  · have hAD : A ≤ D := by dsimp [D]; linarith [le_max_right B (0 : ℝ)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
      (hcZ.trans (mul_le_mul_of_nonneg_right hAD (sq_nonneg _)))

end DirichletCharacter
