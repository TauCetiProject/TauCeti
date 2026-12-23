/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Correlation
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.PartitionFunction

/-!
# Checks: correlations of torus tilings

The formula `(2Z)⁻¹ ∑_{ab} ε_{ab} (∏ i, κ_{ab}(e i)) c_{ab}` on small tori with type weights:

* On the `1 × 1` torus the type-3 lozenge has `κ_{ab} = w₃` and `c_{ab} = 1`, and its probability is
  `w₃ (1 + 1 + 1 - 1) / (2Z) = w₃ / (w₁ + w₂ + w₃)`. With the entry of `K_{ab}`, the sum of three
  signed weights, in place of `κ_{ab}` the formula would give `1` at unit weights.
* On the `1 × 1` torus the lozenges of types 1 and 3 share both faces, so `c_{ab} = 0` and the
  probability is `0`.
* On the `2 × 2` torus the type-3 lozenge at the white face of `(0, 0)` has
  `c_{ab} = w₃³ - (-1)^b w₁² w₃ - (-1)^a w₂² w₃`. At unit weights these are `-1, 1, 1, 3` and the
  probability is `(1 + 1 + 1 + 3) / 18 = 1/3`.
* At type weights `(2, 3, 5)` on the `2 × 2` torus `det K₀₀ = 0` while `c₀₀ = 60`, so `c₀₀` cannot
  be read off an inverse of `K₀₀`. The partition function is `1444` and the probability is
  `5 (-60 + 100 + 150 + 190) / 2888 = 25/38`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti.Examples.TorusCorrelationChecks

open TauCeti.Examples.TorusKasteleynChecks TauCeti.Examples.TorusPartitionFunctionChecks

theorem typeWeight_vadd (w₁ w₂ w₃ : ℝ) (v : ℤ × ℤ) (e : TriEdge) :
    typeWeight w₁ w₂ w₃ (v +ᵥ e) = typeWeight w₁ w₂ w₃ e := by
  simp [typeWeight_def]

theorem typeWeight_nonneg {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (e : TriEdge) :
    0 ≤ typeWeight w₁ w₂ w₃ e := by
  obtain ⟨v, k⟩ := e
  fin_cases k <;> simpa [typeWeight_def]

/-- **One type-3 lozenge.** The probability of the type-3 lozenge at the white face of `(0, 0)` in
terms of the cofactors of the four Kasteleyn matrices. -/
theorem torusBoltzmannMeasure_real_apply_zero_two {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) :
    (torusBoltzmannMeasure n₁ n₂ (typeWeight w₁ w₂ w₃)).real {ω | ω ⟨0, 2⟩ = true} =
      (∑ a, ∑ b, torusDetSign n₁ n₂ a b *
        (w₃ * (twistedKasteleyn n₁ n₂ (typeWeight w₁ w₂ w₃) a b).adjugate 0 0)) /
        (2 * torusPartitionFunction n₁ n₂ (typeWeight w₁ w₂ w₃)) := by
  have h := torusBoltzmannMeasure_real_forall_eq (n₁ := n₁) (n₂ := n₂)
    (fun _ _ => typeWeight_vadd w₁ w₂ w₃ _) (typeWeight_nonneg h₁ h₂ h₃)
    (fun _ : Unit => ⟨0, 2⟩) (Function.injective_of_subsingleton _)
  simpa [restrictedLeibnizSum_of_unique, torusTwist_def, typeWeight_def] using h

/-! ### The `1 × 1` torus -/

/-- On the `1 × 1` torus the type-3 lozenge has probability `w₃ / (w₁ + w₂ + w₃)`. -/
example {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) :
    (torusBoltzmannMeasure 1 1 (typeWeight w₁ w₂ w₃)).real {ω | ω ⟨0, 2⟩ = true} =
      w₃ / (w₁ + w₂ + w₃) := by
  rw [torusBoltzmannMeasure_real_apply_zero_two h₁ h₂ h₃, torusPartitionFunction_one_one]
  simp +decide only [adjugate_subsingleton, one_apply_eq, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  rw [← mul_div_mul_left w₃ _ two_ne_zero]
  simp [typeWeight_def]
  ring

/-- With the entry of `K_{ab}` in place of the signed weight of the lozenge, the formula would give
the probability `1` at unit weights. -/
example : (∑ a, ∑ b, torusDetSign 1 1 a b *
    (twistedKasteleyn 1 1 (typeWeight 1 1 1) a b 0 0 *
      (twistedKasteleyn 1 1 (typeWeight 1 1 1) a b).adjugate 0 0)) /
    (2 * torusPartitionFunction 1 1 (typeWeight 1 1 1)) = 1 := by
  rw [torusPartitionFunction_one_one]
  simp +decide only [twistedKasteleyn_one_one, adjugate_subsingleton, one_apply_eq,
    torusDetSign_of_modEq, torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num [typeWeight_def]

/-- On the `1 × 1` torus the lozenges of types 1 and 3 share their faces, so the restricted Leibniz
sums vanish and the two lozenges never occur together. -/
example {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) :
    (torusBoltzmannMeasure 1 1 (typeWeight w₁ w₂ w₃)).real
      {ω | ∀ i, ω ((![⟨0, 0⟩, ⟨0, 2⟩] : Fin 2 → TriEdge) i) = true} = 0 := by
  rw [torusBoltzmannMeasure_real_forall_eq (fun _ _ => typeWeight_vadd w₁ w₂ w₃ _)
    (typeWeight_nonneg h₁ h₂ h₃) _ fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all]
  have hinj : ¬Function.Injective fun i =>
      torusIndex 1 1 ((![⟨0, 0⟩, ⟨0, 2⟩] : Fin 2 → TriEdge) i).whiteFace.v :=
    fun h => zero_ne_one (h (Subsingleton.elim _ _))
  simp [restrictedLeibnizSum_of_not_injective_left _ hinj]

/-! ### The `2 × 2` torus -/

/-- The determinants of the four matrices of the `2 × 2` torus for type weights. -/
theorem det_twistedKasteleyn_two_two (w₁ w₂ w₃ : ℝ) (a b : Fin 2) :
    (twistedKasteleyn 2 2 (typeWeight w₁ w₂ w₃) a b).det =
      (w₃ ^ 2 + (-1) ^ (b : ℕ) * w₁ ^ 2 - (-1) ^ (a : ℕ) * w₂ ^ 2) ^ 2 -
        4 * (-1) ^ (b : ℕ) * w₁ ^ 2 * w₃ ^ 2 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  fin_cases a <;> fin_cases b <;>
    simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv,
      typeWeight_def] <;>
    ring

/-- The cofactors at `(0, 0)` of the four matrices of the `2 × 2` torus for type weights, the
restricted Leibniz sums of the type-3 lozenge there. -/
theorem adjugate_twistedKasteleyn_two_two (w₁ w₂ w₃ : ℝ) (a b : Fin 2) :
    (twistedKasteleyn 2 2 (typeWeight w₁ w₂ w₃) a b).adjugate 0 0 =
      w₃ ^ 3 - (-1) ^ (b : ℕ) * w₁ ^ 2 * w₃ - (-1) ^ (a : ℕ) * w₂ ^ 2 * w₃ := by
  rw [adjugate_apply,
    ← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  fin_cases a <;> fin_cases b <;>
    simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv,
      typeWeight_def, updateRow_apply, Pi.single_apply] <;>
    ring

/-- The probability of the type-3 lozenge at the white face of `(0, 0)` of the `2 × 2` torus. -/
theorem torusBoltzmannMeasure_two_two_real_apply_zero_two {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁)
    (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) :
    (torusBoltzmannMeasure 2 2 (typeWeight w₁ w₂ w₃)).real {ω | ω ⟨0, 2⟩ = true} =
      w₃ * (w₃ ^ 3 + w₁ ^ 2 * w₃ + w₂ ^ 2 * w₃) /
        torusPartitionFunction 2 2 (typeWeight w₁ w₂ w₃) := by
  rw [torusBoltzmannMeasure_real_apply_zero_two h₁ h₂ h₃, ← mul_div_mul_left _ _ two_ne_zero]
  simp +decide only [adjugate_twistedKasteleyn_two_two, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num
  ring

/-- At unit weights the four restricted Leibniz sums are `-1, 1, 1, 3`. -/
example : (twistedKasteleyn 2 2 (typeWeight 1 1 1) 0 0).adjugate 0 0 = -1 ∧
    (twistedKasteleyn 2 2 (typeWeight 1 1 1) 0 1).adjugate 0 0 = 1 ∧
    (twistedKasteleyn 2 2 (typeWeight 1 1 1) 1 0).adjugate 0 0 = 1 ∧
    (twistedKasteleyn 2 2 (typeWeight 1 1 1) 1 1).adjugate 0 0 = 3 := by
  norm_num [adjugate_twistedKasteleyn_two_two]

/-- At unit weights the type-3 lozenge has probability `1/3` on the `2 × 2` torus. -/
example : (torusBoltzmannMeasure 2 2 (typeWeight 1 1 1)).real {ω | ω ⟨0, 2⟩ = true} = 1 / 3 := by
  rw [torusBoltzmannMeasure_two_two_real_apply_zero_two zero_le_one zero_le_one zero_le_one,
    torusPartitionFunction_eq_sum_torusDetSign_mul_det fun _ _ => typeWeight_vadd _ _ _ _]
  simp +decide only [det_twistedKasteleyn_two_two, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num

/-- At type weights `(2, 3, 5)` the matrix `K₀₀` of the `2 × 2` torus is singular, and its
restricted Leibniz sum is `60`. -/
example : (twistedKasteleyn 2 2 (typeWeight 2 3 5) 0 0).det = 0 ∧
    (twistedKasteleyn 2 2 (typeWeight 2 3 5) 0 0).adjugate 0 0 = 60 := by
  norm_num [det_twistedKasteleyn_two_two, adjugate_twistedKasteleyn_two_two]

/-- At type weights `(2, 3, 5)` the partition function of the `2 × 2` torus is `1444`. -/
theorem torusPartitionFunction_two_two_two_three_five :
    torusPartitionFunction 2 2 (typeWeight 2 3 5) = 1444 := by
  rw [torusPartitionFunction_eq_sum_torusDetSign_mul_det fun _ _ => typeWeight_vadd _ _ _ _]
  simp +decide only [det_twistedKasteleyn_two_two, torusDetSign_of_modEq,
    torusDetSign_of_not_modEq, Fin.sum_univ_two]
  norm_num

/-- At type weights `(2, 3, 5)` the type-3 lozenge has probability `25/38` on the `2 × 2` torus. -/
example : (torusBoltzmannMeasure 2 2 (typeWeight 2 3 5)).real {ω | ω ⟨0, 2⟩ = true} =
    25 / 38 := by
  rw [torusBoltzmannMeasure_two_two_real_apply_zero_two (by norm_num) (by norm_num) (by norm_num),
    torusPartitionFunction_two_two_two_three_five]
  norm_num

end TauCeti.Examples.TorusCorrelationChecks
