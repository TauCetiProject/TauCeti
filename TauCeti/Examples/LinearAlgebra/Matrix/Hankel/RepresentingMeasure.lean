/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Support

/-!
# Examples: the ranks of moment sections

The rank formula `TauCeti.RepresentsUpTo.rank_hankelMatrix_eq_min` says that the Hankel section of
size `n + 1` of the moments of `μ` has rank `min (n + 1) |supp μ|`. Here it is checked on the
moments of `δ₀`, `δ₀ + δ₁`, `(δ₋₁ + δ₁) / 2`, the zero measure and Lebesgue measure on `[0, 1]`,
and the Cauchy law shows that the integrability clause of `TauCeti.RepresentsUpTo` cannot be
dropped from it.
-/

open MeasureTheory

namespace TauCeti

/-- The moments `1, 0, 0, …` of `δ₀`: every Hankel section is `diag(1, 0, …, 0)`, of rank
`min n 1`. -/
example (n : ℕ) :
    hankelMatrix (fun k => (0 : ℝ) ^ k) n =
        Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (1 : ℝ) else 0) ∧
      (hankelMatrix (fun k => (0 : ℝ) ^ k) n).rank = min n 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [hankelMatrix_apply, Matrix.diagonal_apply_eq, ← two_mul]
      split_ifs with hi <;> simp [hi]
    · have : (i : ℕ) = 0 → (j : ℕ) ≠ 0 := fun hi hj => hij (Fin.ext (hi.trans hj.symm))
      simpa [hankelMatrix_apply, hij] using this
  · convert rank_hankelMatrix_sum_mul_pow (s := {0}) (w := fun _ => 1) (by simp) n using 3 <;>
      simp

/-- The moments `2, 1, 1, …` of `δ₀ + δ₁`: the Hankel sections of sizes `0, 1, 2` have
determinants `1, 2, 1`, and every larger section is singular, since its rank is `2`. -/
example :
    let m := (fun k : ℕ => (0 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k
    hankelDet m 0 = 1 ∧ hankelDet m 1 = 2 ∧ hankelDet m 2 = 1 ∧ ∀ n, 3 ≤ n → hankelDet m n = 0 := by
  intro m
  refine ⟨hankelDet_zero m, by norm_num [m, hankelDet_one], by norm_num [m, hankelDet_two], ?_⟩
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hr := (((represents_dirac 0).add (represents_dirac 1)).representsUpTo
    (2 * n)).rank_hankelMatrix_eq_min
  simp only [Measure.support_add, Measure.support_dirac, closure_singleton, Set.singleton_union,
    Set.encard_pair zero_ne_one] at hr
  rw [← det_hankelMatrix]
  by_contra hdet
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr
  have : ((n + 1 : ℕ) : ℕ∞) ≤ 2 := hr.symm ▸ min_le_right _ _
  norm_cast at this
  omega

/-- The moments `1, 0, 1, 0, …` of `(δ₋₁ + δ₁) / 2`: the Hankel section of size `n` has rank
`min n 2`, so the ranks of the sections of sizes `0, 1, 2, 3, …` are `0, 1, 2, 2, …`. -/
example (n : ℕ) :
    Represents ((2⁻¹ : ENNReal) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1))
        (fun k => if Even k then 1 else 0) ∧
      (hankelMatrix (fun k => if Even k then (1 : ℝ) else 0) n).rank = min n 2 := by
  have hm (k : ℕ) : (if Even k then (1 : ℝ) else 0) = 2⁻¹ * (-1) ^ k + 2⁻¹ * 1 ^ k := by
    rcases Nat.even_or_odd k with hk | hk
    · simp only [hk, ↓reduceIte, hk.neg_one_pow]
      norm_num
    · simp only [Nat.not_even_iff_odd.mpr hk, ↓reduceIte, hk.neg_one_pow]
      norm_num
  refine ⟨?_, ?_⟩
  · convert ((represents_dirac (-1)).add (represents_dirac 1)).smul
      (c := 2⁻¹) (by simp) using 1
    ext k
    simp [hm k, mul_add]
  · convert rank_hankelMatrix_sum_mul_pow (s := {-1, 1}) (w := fun _ => 2⁻¹) (by norm_num) n
      using 3
    · ext k
      rw [Finset.sum_pair (by norm_num), hm k]
    · rw [Finset.card_pair (by norm_num)]

/-- The zero measure represents the zero sequence, every Hankel section of which has rank `0`; the
support is empty. -/
example (n : ℕ) :
    Represents (0 : Measure ℝ) 0 ∧ (hankelMatrix (0 : ℕ → ℝ) n).rank = 0 ∧
      (0 : Measure ℝ).support = ∅ := by
  refine ⟨represents_zero, ?_, Measure.support_zero⟩
  have : hankelMatrix (0 : ℕ → ℝ) n = 0 := by
    ext i j
    simp [hankelMatrix_apply]
  rw [this, Matrix.rank_zero]

/-- Lebesgue measure on `[0, 1]` represents `1 / (k + 1)`, and every Hankel section of these
moments, a Hilbert matrix, has full rank, since the support `[0, 1]` is infinite. -/
example (n : ℕ) :
    Represents (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun k => 1 / (k + 1)) ∧
      (hankelMatrix (fun k : ℕ => (1 : ℝ) / (k + 1)) n).rank = n := by
  have h : Represents (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun k => 1 / (k + 1)) :=
    represents_iff.mpr fun k => ⟨(continuous_pow k).integrableOn_Icc, by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      simp⟩
  refine ⟨h, ?_⟩
  have hinf : (volume.restrict (Set.Icc (0 : ℝ) 1)).support.Infinite := by
    refine (Set.Ioo_infinite (zero_lt_one' ℝ)).mono ?_
    simpa [interior_Icc, Measure.support_eq_univ] using
      Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) 1)
  cases n with
  | zero => simpa using Matrix.rank_le_width (hankelMatrix (fun k : ℕ => (1 : ℝ) / (k + 1)) 0)
  | succ n =>
    have hr := (h.representsUpTo (2 * n)).rank_hankelMatrix_eq_min
    rw [hinf.encard_eq, min_top_right] at hr
    exact_mod_cast hr

open ProbabilityTheory Probability in
/-- The integrability clause of `TauCeti.RepresentsUpTo` is needed. The standard Cauchy law has
`∫ x ^ k = 1, 0, 0` for `k = 0, 1, 2`, the moments of `δ₀`, because the Bochner integral of the
non-integrable functions `x` and `x ^ 2` is `0`. But the Hankel section of size `2` of these
moments has rank `1`, while the support of the Cauchy law is all of `ℝ`: so the Cauchy law does not
represent them up to degree `2`. -/
example :
    (∀ k ≤ 2, ∫ x, x ^ k ∂cauchyMeasure 0 1 = (0 : ℝ) ^ k) ∧
      (hankelMatrix (fun k => (0 : ℝ) ^ k) 2).rank = 1 ∧
      (cauchyMeasure 0 1).support = Set.univ ∧
      ¬ RepresentsUpTo (cauchyMeasure 0 1) (fun k => (0 : ℝ) ^ k) 2 := by
  have hx : ¬ Integrable (fun x : ℝ => x ^ 1) (cauchyMeasure 0 1) :=
    fun h => not_integrable_id_cauchyMeasure 0 one_ne_zero (by simpa only [pow_one] using h :
      Integrable (fun x : ℝ => x) (cauchyMeasure 0 1))
  have hx2 : ¬ Integrable (fun x : ℝ => x ^ 2) (cauchyMeasure 0 1) :=
    fun h => hx (integrable_pow_of_integrable_pow_two_mul (k := 1) (by norm_num) h)
  have hr : (hankelMatrix (fun k => (0 : ℝ) ^ k) 2).rank = 1 := by
    have := ((represents_dirac (0 : ℝ)).representsUpTo (2 * 1)).rank_hankelMatrix_eq_min
    simp only [Measure.support_dirac, closure_singleton, Set.encard_singleton] at this
    norm_num at this
    exact_mod_cast this
  have hsupp : (cauchyMeasure 0 1).support = Set.univ := by simp
  refine ⟨fun k hk => ?_, hr, hsupp, fun h => ?_⟩
  · interval_cases k
    · simp
    · rw [integral_undef hx]
      simp
    · rw [integral_undef hx2]
      simp
  · have := h.rank_hankelMatrix_eq_min (n := 1)
    rw [hr, hsupp, Set.encard_univ, ENat.card_eq_top_of_infinite] at this
    norm_num at this

end TauCeti
