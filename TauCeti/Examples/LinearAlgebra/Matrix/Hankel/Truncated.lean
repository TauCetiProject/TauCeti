/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Hankel.Truncated

/-!
# Examples for the truncated Hamburger moment problem

The truncated problem asks for a measure `μ` on `ℝ` with `∫ xʲ dμ = m j` for `j ≤ 2k`. By
`TauCeti.exists_representsUpTo_iff` one exists if and only if the Hankel section of size `k + 1` is
positive semidefinite and either positive definite or of the same rank as its leading section. The
examples below exercise both alternatives, and how one sequence passes from the first to the
second as the degree grows.

* `m = 1, 0, 1, 0, 1`: the section of size `3` is singular and *flat*, of the same rank `2` as its
  leading section, and `(δ₋₁ + δ₁) / 2` is the only measure representing `m` up to degree `4`.
* The moments `1 / (k + 1)` of Lebesgue measure on `[0, 1]` up to degree `4`: the section of size
  `3` is a Hilbert matrix, positive definite of rank `3`. The three-point Gauss–Legendre measure
  with nodes `1/2 - √15/10`, `1/2`, `1/2 + √15/10` and weights `5/18`, `4/9`, `5/18` represents the
  same moments, up to degree `5`, but has sixth moment `57/400 ≠ 1/7`. So infinitely many measures
  represent these moments up to degree `4`, among them one with exactly `rank = 3` atoms, as
  `TauCeti.RepresentsUpTo.exists_atomic` predicts.
* The moments `6, 9, 33, 75, 261, …` of `δ₋₂ + 2 δ₁ + 3 δ₃`: the sections of sizes `1, 2, 3` are
  positive definite, and from size `4` on every section is singular, of rank `3` like its leading
  section.

The sequence `1, 0, 0, 0, 1`, whose section of size `3` is positive semidefinite but not flat and
which no measure represents up to degree `4`, is a check in
`TauCeti.LinearAlgebra.Matrix.Hankel.Truncated`.

## References

* A. Zalar, *The strong truncated Hamburger moment problem with and without gaps*,
  arXiv:2101.00486, Theorem 2.4, pp. 6–7.
-/

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

/-! ### A flat singular section: `1, 0, 1, 0, 1` -/

/-- For `m = 1, 0, 1, 0, 1, …` the section of size `3` and its leading section both have rank `2`,
and `(δ₋₁ + δ₁) / 2` is the only measure representing `m` up to degree `4`. -/
example :
    let m : ℕ → ℝ := fun j => if Even j then 1 else 0
    (hankelMatrix m 3).rank = 2 ∧ (hankelMatrix m 2).rank = 2 ∧
      ∀ μ : Measure ℝ, RepresentsUpTo μ m 4 ↔
        μ = (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1) + Measure.dirac 1) := by
  intro m
  have hm : m = fun k => ∑ x ∈ ({-1, 1} : Finset ℝ), 2⁻¹ * x ^ k := by
    ext k
    rw [Finset.sum_pair (by norm_num)]
    rcases Nat.even_or_odd k with hk | hk
    · simp only [m, hk, ite_true, hk.neg_one_pow, one_pow]
      norm_num
    · simp [m, Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]
  have hw : ∀ x ∈ ({-1, 1} : Finset ℝ), (0 : ℝ) < 2⁻¹ := fun _ _ => by norm_num
  have hcard : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  have hrep : RepresentsUpTo ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1) + Measure.dirac 1)) m 4 := by
    have h := represents_sum_smul_dirac ({-1, 1} : Finset ℝ) fun x hx => (hw x hx).le
    rw [Finset.sum_pair (by norm_num), ← smul_add, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, ← hm] at h
    exact h.representsUpTo 4
  refine ⟨?_, ?_, fun μ => ⟨fun h => ?_, fun h => h ▸ hrep⟩⟩
  · rw [hm, rank_hankelMatrix_sum_mul_pow hw, hcard]
    rfl
  · rw [hm, rank_hankelMatrix_sum_mul_pow hw, hcard]
    rfl
  · refine eq_of_representsUpTo_of_not_posDef (k := 2) (fun hpd => ?_) h hrep
    rw [hm, posDef_hankelMatrix_sum_mul_pow_iff hw, hcard] at hpd
    omega

/-! ### A positive definite section: Lebesgue measure on `[0, 1]` up to degree `4` -/

/-- The moments `1 / (k + 1)` of Lebesgue measure on `[0, 1]`: the Hankel sections of sizes `1`,
`2`, `3` are Hilbert matrices with determinants `1, 1/12, 1/2160`, so the section of size `3` is
positive definite, of rank `3`. -/
example :
    let m : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    hankelDet m 1 = 1 ∧ hankelDet m 2 = 1 / 12 ∧ hankelDet m 3 = 1 / 2160 ∧
      (hankelMatrix m 3).PosDef ∧ (hankelMatrix m 3).rank = 3 := by
  intro m
  have h₁ : hankelDet m 1 = 1 := by norm_num [m]
  have h₂ : hankelDet m 2 = 1 / 12 := by norm_num [m, hankelDet_two]
  have h₃ : hankelDet m 3 = 1 / 2160 := by
    rw [← det_hankelMatrix, det_fin_three]
    norm_num [m, hankelMatrix_apply]
  have hpd : (hankelMatrix m 3).PosDef := posDef_hankelMatrix_iff_forall_hankelDet_pos.mpr
    fun k hk => by interval_cases k <;> norm_num [h₁, h₂, h₃]
  exact ⟨h₁, h₂, h₃, hpd, by rw [rank_of_isUnit _ hpd.isUnit, Fintype.card_fin]⟩

/-- The three-point Gauss–Legendre measure `G`, with nodes `1/2 - √15/10`, `1/2`, `1/2 + √15/10`
and weights `5/18`, `4/9`, `5/18`, represents the moments `1 / (k + 1)` of Lebesgue measure on
`[0, 1]` up to degree `5`, but its sixth moment is `57/400`, not `1/7`. So the mixtures
`(1 - c) λ + c G` of `G` and Lebesgue measure `λ` on `[0, 1]`, for `c ∈ [0, 1]`, are infinitely
many distinct measures representing these moments up to degree `4`, although the section of size
`3` is positive definite. -/
example :
    let m : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let G : Measure ℝ := ∑ x ∈ ({1 / 2 - √15 / 10, 1 / 2, 1 / 2 + √15 / 10} : Finset ℝ),
      ENNReal.ofReal (if x = 1 / 2 then 4 / 9 else 5 / 18) • Measure.dirac x
    RepresentsUpTo G m 5 ∧ ∫ x, x ^ 6 ∂G = 57 / 400 ∧
      {μ : Measure ℝ | RepresentsUpTo μ m 4}.Infinite := by
  intro m G
  set s : Finset ℝ := {1 / 2 - √15 / 10, 1 / 2, 1 / 2 + √15 / 10}
  set w : ℝ → ℝ := fun x => if x = 1 / 2 then 4 / 9 else 5 / 18
  have h15 : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  -- the moments of `G`, exact for `k ≤ 5` and `57/400` for `k = 6`
  have hsum (k : ℕ) : ∑ x ∈ s, w x * x ^ k =
      5 / 18 * (1 / 2 - √15 / 10) ^ k +
        (4 / 9 * (1 / 2) ^ k + 5 / 18 * (1 / 2 + √15 / 10) ^ k) := by
    have hs : 1 / 2 - √15 / 10 ∉ ({1 / 2, 1 / 2 + √15 / 10} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> linarith
    rw [Finset.sum_insert hs, Finset.sum_pair (by linarith)]
    simp only [w, show (1 / 2 - √15 / 10 : ℝ) ≠ 1 / 2 by linarith,
      show (1 / 2 + √15 / 10 : ℝ) ≠ 1 / 2 by linarith, ite_true, ite_false]
  have hle {k : ℕ} (hk : k ≤ 5) : ∑ x ∈ s, w x * x ^ k = m k := by
    rw [hsum]
    interval_cases k
    · ring
    · ring
    · linear_combination 1 / 180 * hsq
    · linear_combination 1 / 120 * hsq
    · linear_combination (11 / 1200 + 1 / 18000 * √15 ^ 2) * hsq
    · linear_combination (13 / 1440 + 1 / 7200 * √15 ^ 2) * hsq
  have hsix : ∑ x ∈ s, w x * x ^ 6 = 57 / 400 := by
    rw [hsum]
    linear_combination (203 / 24000 + 13 / 60000 * √15 ^ 2 + 1 / 1800000 * √15 ^ 4) * hsq
  have hG : Represents G fun k => ∑ x ∈ s, w x * x ^ k :=
    represents_sum_smul_dirac s fun x _ => by split_ifs <;> norm_num
  refine ⟨representsUpTo_iff.mpr fun k hk => ⟨hG.integrable_pow k, by rw [hG.integral_pow, hle hk]⟩,
    (hG.integral_pow 6).trans hsix, ?_⟩
  -- the mixtures `(1 - c) λ + c G` represent `m` up to degree `5` and have distinct sixth moments
  have hL : Represents (volume.restrict (Set.Icc 0 1)) m := represents_iff.mpr fun k =>
    ⟨(continuous_pow k).integrableOn_Icc, by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      norm_num [m]⟩
  let f : ℝ → Measure ℝ := fun c =>
    ENNReal.ofReal (1 - c) • volume.restrict (Set.Icc 0 1) + ENNReal.ofReal c • G
  have hmix {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
      Represents (f c) fun k => (1 - c) * m k + c * ∑ x ∈ s, w x * x ^ k := by
    convert (hL.smul ENNReal.ofReal_ne_top).add (hG.smul ENNReal.ofReal_ne_top) using 1
    ext k
    simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2), ENNReal.toReal_ofReal hc.1]
  refine Set.infinite_of_injOn_mapsTo (fun c hc c' hc' hcc' => ?_)
    (fun c hc => representsUpTo_iff.mpr fun k hk => ⟨(hmix hc).integrable_pow k, by
      rw [(hmix hc).integral_pow, hle (by omega)]; ring⟩) (Set.Icc_infinite zero_lt_one)
  have h6 := (hmix hc).integral_pow 6
  rw [show f c = f c' from hcc', (hmix hc').integral_pow, hsix] at h6
  norm_num [m] at h6
  linarith

/-! ### Sections that become singular: `δ₋₂ + 2 δ₁ + 3 δ₃` -/

/-- For the moments `6, 9, 33, 75, 261, …` of `δ₋₂ + 2 δ₁ + 3 δ₃`, the sections of sizes `1, 2, 3`
are positive definite, and for `k ≥ 3` the section of size `k + 1` is singular and has rank `3`,
like its leading section. -/
example :
    let m : ℕ → ℝ := fun k => (-2) ^ k + 2 + 3 * 3 ^ k
    (m 0 = 6 ∧ m 1 = 9 ∧ m 2 = 33 ∧ m 3 = 75 ∧ m 4 = 261) ∧
      (∀ k ≤ 2, (hankelMatrix m (k + 1)).PosDef) ∧
      ∀ k ≥ 3, ¬ (hankelMatrix m (k + 1)).PosDef ∧ (hankelMatrix m (k + 1)).rank = 3 ∧
        (hankelMatrix m k).rank = 3 := by
  intro m
  set s : Finset ℝ := {-2, 1, 3}
  set w : ℝ → ℝ := fun x => if x = -2 then 1 else if x = 1 then 2 else 3
  have hw : ∀ x ∈ s, 0 < w x := fun x _ => by
    simp only [w]
    split_ifs <;> norm_num
  have hcard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have hm : m = fun k => ∑ x ∈ s, w x * x ^ k := by
    ext k
    rw [Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)]
    norm_num [m, w]
    ring
  refine ⟨by norm_num [m], fun k hk => ?_, fun k hk => ⟨fun h => ?_, ?_, ?_⟩⟩
  · rw [hm, posDef_hankelMatrix_sum_mul_pow_iff hw, hcard]
    omega
  · rw [hm, posDef_hankelMatrix_sum_mul_pow_iff hw, hcard] at h
    omega
  · rw [hm, rank_hankelMatrix_sum_mul_pow hw, hcard]
    omega
  · rw [hm, rank_hankelMatrix_sum_mul_pow hw, hcard]
    omega

end TauCeti
