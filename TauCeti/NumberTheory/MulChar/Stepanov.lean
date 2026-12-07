/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.NumberTheory.MulChar.LiftNorm
import TauCeti.FieldTheory.Finite.Stepanov.Kummer
import TauCeti.NumberTheory.MulChar.PolynomialPower
import TauCeti.NumberTheory.MulChar.PowerTwist
import TauCeti.NumberTheory.MulChar.Real

/-!
# Stepanov's estimate for multiplicative character sums

The weighted count of points on the unit twists of a Kummer equation isolates an individual
character sum (`MulChar.norm_sum_le_of_abs_natCard_pow_eq_sub_le`). Applying Stepanov's point
bound (`Polynomial.abs_card_filter_pow_eq_eval_sub_le`) to each twist gives an estimate with
square-root growth in the field size. Extracting scalar powers with
`MulChar.exists_apply_eval_eq_mul_pow_apply_eval` lets us use just the exclusion at the order of the
given character. Norm lifting gives the same estimate over every finite extension, with a constant
depending only on the degree of the original polynomial and the order of the character.
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace MulChar

variable {F K : Type*} [Field F] [RCLike K]

private theorem norm_sum_apply_eval_le_of_forall_ne_C_mul_pow [Fintype F]
    (χ : MulChar F K) (hχ : χ ≠ 1) {f : F[X]}
    (hf : ∀ e : ℕ, e ∣ orderOf χ → 1 < e → ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ e) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ (5 * f.natDegree + 6) * (orderOf χ : ℝ) ^ 2 * √(Nat.card F) := by
  classical
  let d := orderOf χ
  by_cases hq : (2 * d * (f.natDegree + 3)) ^ 2 ≤ Nat.card F
  · -- Multiplication by a unit preserves both the degree and the power exclusions.
    refine norm_sum_le_of_abs_natCard_pow_eq_sub_le χ.orderOf_pos.ne' hχ (pow_orderOf_eq_one χ)
      f.eval fun t ↦ ?_
    let g := C (↑t⁻¹ : F) * f
    have hg : g.natDegree = f.natDegree := natDegree_C_mul t⁻¹.ne_zero
    have hge (a : F) (p : F[X]) (e : ℕ) (he : 1 < e) (hed : e ∣ d) : g ≠ C a * p ^ e := by
      intro h
      apply hf e hed he
      refine ⟨(t : F) * a, p, ?_⟩
      have hscaled := congrArg (C (t : F) * ·) h
      simpa only [g, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul] using hscaled
    have h := Polynomial.abs_card_filter_pow_eq_eval_sub_le χ.orderOf_pos.ne' hge (hg ▸ hq)
    rw [hg] at h
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, g, eval_mul, eval_C,
      Units.val_inv_eq_inv_val] using h
  · -- Below the interpolation threshold the termwise norm bound suffices.
    have hq' : (Nat.card F : ℝ) ≤ (2 * d * (f.natDegree + 3)) ^ 2 := by
      exact_mod_cast (lt_of_not_ge hq).le
    have hr := Real.sqrt_le_iff.mpr ⟨by positivity, hq'⟩
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast χ.orderOf_pos
    calc
      _ ≤ ∑ x : F, ‖χ (f.eval x)‖ := norm_sum_le ..
      _ ≤ ∑ _ : F, (1 : ℝ) := sum_le_sum fun x _ ↦ by
        rcases eq_or_ne (f.eval x) 0 with hx | hx
        · simp [hx]
        · simpa only [Units.val_mk0] using (χ.norm_apply_unit (Units.mk0 _ hx)).le
      _ = Nat.card F := by simp [Nat.card_eq_fintype_card]
      _ = √(Nat.card F) * √(Nat.card F) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ (2 * d * (f.natDegree + 3)) * √(Nat.card F) :=
        mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        calc
          2 * (d : ℝ) * (f.natDegree + 3) = (2 * f.natDegree + 6) * d := by ring
          _ ≤ (5 * f.natDegree + 6) * d ^ 2 := by
            gcongr <;> nlinarith

/-- Stepanov's square-root estimate for the sum of `χ (f.eval x)` over a finite field.
The polynomial must not be a scalar times a power of exponent `orderOf χ`. -/
theorem norm_sum_apply_eval_le_of_not_exists_eq_C_mul_pow [Fintype F]
    (χ : MulChar F K) {f : F[X]} (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ (5 * f.natDegree + 6) * (orderOf χ : ℝ) ^ 2 * √(Nat.card F) := by
  classical
  obtain ⟨r, a, g, hr, _, horder, hdiv, ha, hfg, _, hg, happly⟩ :=
    χ.exists_apply_eval_eq_mul_pow_apply_eval χ.orderOf_pos hf
  have hχ : χ ^ r ≠ 1 := by
    intro h
    simp [h] at horder
  have hdeg : g.natDegree ≤ f.natDegree := by
    rw [hfg, natDegree_C_mul ha, natDegree_pow]
    exact Nat.le_mul_of_pos_left _ hr
  have hord : orderOf (χ ^ r) ≤ orderOf χ := hdiv.trans_le (Nat.div_le_self ..)
  have hnorm : ‖χ a‖ = 1 := by simpa only [Units.val_mk0] using χ.norm_apply_unit (Units.mk0 a ha)
  calc
    ‖∑ x : F, χ (f.eval x)‖ = ‖∑ x : F, (χ ^ r) (g.eval x)‖ := by
      simp only [happly, ← mul_sum, norm_mul, hnorm, one_mul]
    _ ≤ (5 * g.natDegree + 6) * (orderOf (χ ^ r) : ℝ) ^ 2 * √(Nat.card F) :=
      norm_sum_apply_eval_le_of_forall_ne_C_mul_pow _ hχ hg
    _ ≤ _ := by gcongr

/-- The same square-root estimate holds for the norm-lifted character over every finite
extension. The constant depends only on the degree of `f` and the order of `χ` over the base
field. -/
theorem norm_sum_liftNorm_apply_eval_map_le
    (χ : MulChar F K) (E : Type*) [Field E] [Fintype E] [Algebra F E] {f : F[X]}
    (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ orderOf χ) :
    ‖∑ x : E, χ.liftNorm E ((f.map (algebraMap F E)).eval x)‖ ≤
      (5 * f.natDegree + 6) * (orderOf χ : ℝ) ^ 2 * √(Nat.card E) := by
  let : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hm : ¬ ∃ a : E, ∃ g : E[X], f.map (algebraMap F E) = C a * g ^ orderOf (χ.liftNorm E) := by
    rw [orderOf_liftNorm]
    exact fun h ↦ hf ((TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff E).mp h)
  simpa only [natDegree_map, orderOf_liftNorm] using
    (χ.liftNorm E).norm_sum_apply_eval_le_of_not_exists_eq_C_mul_pow hm

end MulChar
