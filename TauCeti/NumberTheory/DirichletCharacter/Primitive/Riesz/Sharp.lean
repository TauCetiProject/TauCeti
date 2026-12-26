/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum

/-!
# Sharp character sums from the first Riesz explicit formula

The first Riesz sum is affine on each closed unit interval. Its slope times the left
endpoint, minus its value there, is the inclusive sharp sum. In particular the unknown
linear correction at one drops out. For the principal character the same operation
on `y log y` produces a main term between the two endpoints.

Apply this identity to the completed zero formula for each primitive character. After
removing the smoothing the negative gamma poles cost a constant, and the origin costs
at most one logarithm. What remains to estimate is the completed zero series and its
unit increment at the integer part of the cutoff.
-/

public section

open Complex Set
open scoped ArithmeticFunction

namespace TauCeti

/-- The affine formula on a closed unit interval recovers the inclusive sum at its
left endpoint. The term entering at the right endpoint has weight zero. -/
theorem rieszSum_unit_increment_sub_eq_sum (a : ℕ → ℂ) (n : ℕ) :
    (n : ℂ) * (rieszSum a ((n : ℝ) + 1) - rieszSum a n) - rieszSum a n =
      ∑ k ∈ Finset.Ioc 0 n, a k := by
  have hn : (n : ℝ) ≤ n + 1 := by simp
  rw [rieszSum_eq_sum_mul_sub_sum_of_mem_Icc a (m := n) ⟨hn, le_rfl⟩,
    rieszSum_eq_sum_mul_sub_sum_of_mem_Icc a (m := n) ⟨le_rfl, hn⟩,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, ofReal_add, ofReal_natCast, ofReal_one]
  ring

namespace PrimitiveDirichletCharacter

open LFunctions

-- The main term obtained from the finite difference is between the same two
-- consecutive integers as the original cutoff.
private theorem log_step_mem_Icc {y : ℝ} (hy : 0 < y) :
    y * (y + 1) * (Real.log (y + 1) - Real.log y) ∈ Icc y (y + 1) := by
  have hp : 0 < (y + 1) / y := by positivity
  have h₀ : 0 < y + 1 := by positivity
  have hm := mul_nonneg hy.le h₀.le
  rw [← Real.log_div h₀.ne' hy.ne']
  constructor
  · refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hm)
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hm).trans_eq ?_
    field_simp
    ring

private theorem log_step_sub_le_one {y x : ℝ} (hy : 0 < y) (hx : x ∈ Icc y (y + 1)) :
    ‖((y * (y + 1) * (Real.log (y + 1) - Real.log y) : ℝ) : ℂ) - (x : ℂ)‖ ≤ 1 := by
  obtain ⟨hl, hu⟩ := log_step_mem_Icc hy
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

open Classical in
private theorem sharp_eq_riesz_step (χ : PrimitiveDirichletCharacter) (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, χ.character k * (Λ k : ℂ) =
      (n : ℂ) * (χ.rieszRemainder (n + 1) - χ.rieszRemainder n) - χ.rieszRemainder n +
        if χ = 1 then
          (((n : ℝ) * (n + 1) * (Real.log (n + 1) - Real.log n) : ℝ) : ℂ)
        else 0 := by
  rw [← rieszSum_unit_increment_sub_eq_sum]
  by_cases hχ : χ = 1
  · subst χ
    simp only [character_one_apply, one_mul, rieszRemainder_one, ite_true,
      ofReal_mul, ofReal_add, ofReal_sub, ofReal_natCast, ofReal_one]
    ring
  · rw [ite_eq_right hχ, rieszRemainder_of_ne_one hχ, rieszRemainder_of_ne_one hχ,
      ofReal_add, ofReal_one, ofReal_natCast]
    ring

open Classical in
/-- A unit increment of the first Riesz remainder recovers the sharp twisted sum.
The principal term is evaluated at the real cutoff with an error at most one. -/
theorem norm_sum_mul_vonMangoldt_sub_le_riesz_step (χ : PrimitiveDirichletCharacter)
    {x : ℝ} (hx : 1 ≤ x) :
    let n := (⌊x⌋₊ : ℝ)
    ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ.character k * (Λ k : ℂ)) -
      (if χ = 1 then (x : ℂ) else 0)‖ ≤
        n * ‖χ.rieszRemainder (n + 1) - χ.rieszRemainder n‖ + ‖χ.rieszRemainder n‖ + 1 := by
  intro n
  have hn : (1 : ℝ) ≤ n := by
    have hn' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    unfold n
    exact_mod_cast hn'
  have he :
      ‖(if χ = 1 then ((n * (n + 1) * (Real.log (n + 1) - Real.log n) : ℝ) : ℂ) else 0) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ 1 := by
    by_cases hχ : χ = 1
    · rw [ite_eq_left hχ, ite_eq_left hχ]
      exact log_step_sub_le_one (zero_lt_one.trans_le hn)
        ⟨Nat.floor_le (zero_le_one.trans hx), (Nat.lt_floor_add_one x).le⟩
    · simp [hχ]
  rw [sharp_eq_riesz_step, add_sub_assoc]
  refine norm_add_le_of_le ?_ he
  refine norm_sub_le_of_le ?_ le_rfl
  rw [norm_mul, Complex.norm_natCast]

-- Uniformly in the cutoff, the gamma correction costs a constant after multiplying
-- its increment by the cutoff. The first negative pole is at most -1.
private theorem exists_gamma_step_bound {a : ℝ} (ha : 1 ≤ a) :
    ∃ B ≥ (0 : ℝ), ∀ y ≥ (1 : ℝ),
      y * ‖rieszGammaCorrection a 2 (y + 1) - rieszGammaCorrection a 2 y‖ +
        ‖rieszGammaCorrection a 2 y‖ ≤ B := by
  obtain ⟨A, hA⟩ := exists_norm_rieszGammaCorrection_le (zero_lt_one.trans_le ha) two_pos
  have hA₀ : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 1 le_rfl)
  have hg (u : ℝ) (hu : 1 ≤ u) : u * ‖rieszGammaCorrection a 2 u‖ ≤ A := by
    have hu₀ := zero_lt_one.trans_le hu
    calc
      _ ≤ u * (A * u ^ (-a)) := mul_le_mul_of_nonneg_left (hA u hu) hu₀.le
      _ ≤ u * (A * u ^ (-(1 : ℝ))) := by gcongr
      _ = _ := by rw [Real.rpow_neg hu₀.le, Real.rpow_one]; field_simp
  refine ⟨3 * A, by positivity, fun y hy ↦ ?_⟩
  have h := hg y hy
  have h' := hg (y + 1) (by linarith)
  have he := (le_mul_of_one_le_left (norm_nonneg _) hy).trans h
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (norm_sub_le ..)
    (zero_le_one.trans hy)) _).trans ?_
  linarith [norm_nonneg (rieszGammaCorrection a 2 (y + 1))]

private theorem norm_log_step_le {y : ℝ} (hy : 1 ≤ y) :
    y * ‖((Real.log (y + 1) : ℝ) : ℂ) - Real.log y‖ ≤ 1 := by
  have hy₀ := zero_lt_one.trans_le hy
  have h₀ : 0 < y + 1 := by positivity
  have hm := Real.log_le_log hy₀ (le_add_of_nonneg_right zero_le_one)
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm),
    ← Real.log_div h₀.ne' hy₀.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (y + 1) / y by positivity)) hy₀.le).trans_eq ?_
  field_simp
  ring

private theorem exists_correction_bound {a : ℝ} (ha : 1 ≤ a) (b c : ℂ) :
    let f (t : ℝ) := rieszGammaCorrection a 2 t + (b + c * Real.log t)
    ∃ B ≥ (0 : ℝ), ∀ y ≥ (1 : ℝ),
      y * ‖f (y + 1) - f y‖ + ‖f y‖ ≤ B * (1 + Real.log y) := by
  intro f
  obtain ⟨D, hD, hg⟩ := exists_gamma_step_bound ha
  refine ⟨D + ‖b‖ + ‖c‖, by positivity, fun y hy ↦ ?_⟩
  have hy₀ := zero_le_one.trans hy
  have hl := Real.log_nonneg hy
  have h₁ : y * ‖f (y + 1) - f y‖ ≤
      y * ‖rieszGammaCorrection a 2 (y + 1) - rieszGammaCorrection a 2 y‖ + ‖c‖ := by
    dsimp only [f]
    rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hy₀).trans ?_
    rw [mul_add, norm_mul, mul_left_comm y ‖c‖]
    exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) (norm_log_step_le hy)) _
  have h₂ : ‖f y‖ ≤ ‖rieszGammaCorrection a 2 y‖ + (‖b‖ + ‖c‖ * Real.log y) := by
    refine norm_add_le_of_le le_rfl ((norm_add_le ..).trans ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  linarith [hg y hy, mul_nonneg (add_nonneg hD (norm_nonneg b)) hl]

-- The conductor-one formula has the same shape, with no logarithm at the origin.
private theorem exists_riesz_correction (χ : PrimitiveDirichletCharacter) :
    ∃ (a : ℝ) (b c : ℂ), 1 ≤ a ∧ ∀ y ≥ 1, χ.rieszRemainder y =
      rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion y +
        (rieszGammaCorrection a 2 y + (b + c * Real.log y)) := by
  by_cases hχ : χ = 1
  · subst χ
    refine ⟨2, Real.log (2 * Real.pi), 0, one_le_two, fun y hy ↦ ?_⟩
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide hy, riemannZetaRieszZeroSide_def,
      dirichletData_entireCompletion_eq_zetaEntireCompletion_of_eq_one _ _ character_one,
      zero_mul, add_zero, add_assoc]
  · let m : ℂ := (meromorphicOrderAt χ.character.LFunction 0).untop₀
    refine ⟨χ.character.gammaPoleOffset, logDerivFinitePart χ.character.LFunction 0 + m, m, ?_, ?_⟩
    · rcases χ.character.even_or_odd with he | ho
      · rw [χ.character.gammaPoleOffset_of_even he]
        exact one_le_two
      · rw [χ.character.gammaPoleOffset_of_odd ho]
    · intro y hy
      rw [rieszRemainder_eq_rieszZeroSide χ hχ hy, DirichletCharacter.rieszZeroSide_def]
      dsimp only [m]
      ring

open Classical in
/-- The sharp von Mangoldt sum for a primitive character is controlled by the value
and unit increment of its completed Riesz zero series. The remaining logarithmic term
includes the gamma poles, the origin and rounding the main term at a real cutoff. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_rieszZeroSeries (χ : PrimitiveDirichletCharacter) :
    let Z := rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x →
      let n := (⌊x⌋₊ : ℝ)
      ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ.character k * (Λ k : ℂ)) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤
          n * ‖Z (n + 1) - Z n‖ + ‖Z n‖ + C * Real.log x := by
  intro Z
  obtain ⟨a, b, c, ha, h⟩ := exists_riesz_correction χ
  obtain ⟨B, hB, hb⟩ := exists_correction_bound ha b c
  let E (t : ℝ) := rieszGammaCorrection a 2 t + (b + c * Real.log t)
  refine ⟨3 * B + 2, by positivity, fun {x} hx ↦ ?_⟩
  intro n
  have hx₁ := one_lt_two.le.trans hx
  have hn : 1 ≤ n := by
    have hn' : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx₁)
    unfold n
    exact_mod_cast hn'
  have hn₀ := zero_lt_one.trans_le hn
  have he : n * ‖E (n + 1) - E n‖ + ‖E n‖ + 1 ≤ (3 * B + 2) * Real.log x := by
    have hl := Real.one_half_le_log_of_two_le hx
    have hl' : Real.log n ≤ Real.log x :=
      Real.log_le_log hn₀ (Nat.floor_le (zero_le_one.trans hx₁))
    refine (add_le_add_left (hb n hn) 1).trans ?_
    linarith [mul_le_mul_of_nonneg_left (show 1 + Real.log n ≤ 3 * Real.log x by linarith) hB]
  refine (norm_sum_mul_vonMangoldt_sub_le_riesz_step χ hx₁).trans ?_
  rw [h n hn, h (n + 1) (by linarith), add_sub_add_comm]
  have h₁ := mul_le_mul_of_nonneg_left (norm_add_le (Z (n + 1) - Z n) (E (n + 1) - E n)) hn₀.le
  have h₂ := norm_add_le (Z n) (E n)
  exact (add_le_add_left (add_le_add h₁ h₂) 1).trans (by linarith)

end PrimitiveDirichletCharacter

end TauCeti
