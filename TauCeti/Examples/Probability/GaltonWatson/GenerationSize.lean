/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Data.ENNReal.Inv

/-!
# Examples: generation sizes of the Bienaymé–Galton–Watson tree

Worked values for the generation sizes `Z n` of the Bienaymé–Galton–Watson (BGW) tree and for the
probability that the tree is finite, both read off the BGW process of the generation sizes.

* `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`, of mean `5/4`: the tree is finite with probability `½`, the least root
  in `[0, 1]` of `¼ + ¼ s + ½ s² = s`, and `Z 1 = 2` with probability `½`.
* `ν = δ₁`: almost surely every generation has one vertex, and the tree is finite with
  probability `0`, although the mean is `1`.
* The expected size of generation `n` is the `n`-th power of the offspring mean.
* `Z n` counts vertices by their depth: for the tree `node [node [leaf], leaf]` it takes the values
  `1, 2, 1`. Counting vertices by the height of their fringe subtree gives `2, 1, 1` instead.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability TauCeti.PlaneTree
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonGenerationSize

/-! ### A supercritical law -/

section Supercritical

/-- The offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`. -/
noncomputable def offspringLaw : Measure ℕ :=
  (4 : ℝ≥0∞)⁻¹ • dirac 0 + (4 : ℝ≥0∞)⁻¹ • dirac 1 + (2 : ℝ≥0∞)⁻¹ • dirac 2

/-- The defining formula of `offspringLaw`. -/
theorem offspringLaw_def : offspringLaw =
    (4 : ℝ≥0∞)⁻¹ • dirac 0 + (4 : ℝ≥0∞)⁻¹ • dirac 1 + (2 : ℝ≥0∞)⁻¹ • dirac 2 := by
  rw [offspringLaw]

instance : IsProbabilityMeasure offspringLaw := by
  constructor
  simp [offspringLaw_def, ENNReal.inv_four_add_inv_four, ENNReal.inv_two_add_inv_two]

/-- The mean of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `5 / 4`. -/
theorem offspringMean_offspringLaw : offspringLaw.offspringMean = 5 / 4 := by
  simp only [offspringLaw_def, offspringMean_add, offspringMean_smul, offspringMean_dirac,
    smul_eq_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, mul_one]
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.eq_div_iff (by simp)
    (by simp), mul_add, ENNReal.mul_inv_cancel (by simp) (by simp)]
  norm_num

/-- The generating function of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `¼ + ¼ s + ½ s²`. -/
theorem pgf_offspringLaw (s : ℝ) : pgf id offspringLaw s = 1 / 4 + s / 4 + s ^ 2 / 2 := by
  have h (k : ℕ) : Integrable (fun n : ℕ ↦ s ^ n) (dirac k) := integrable_dirac (by simp)
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  rw [pgf_def, offspringLaw_def]
  simp only [id_eq]
  rw [integral_add_measure (((h 0).smul_measure h4).add_measure ((h 1).smul_measure h4))
    ((h 2).smul_measure h2), integral_add_measure ((h 0).smul_measure h4) ((h 1).smul_measure h4)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- The extinction probability of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `½`. -/
theorem extinctionProb_offspringLaw : offspringLaw.extinctionProb = 1 / 2 := by
  refine (eq_extinctionProb_of_pgf_eq_self ?_ (by norm_num) (by norm_num) ?_).symm
  · simp [offspringLaw_def]
  · rw [pgf_offspringLaw]
    norm_num

/-- The BGW tree of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is finite with probability `½`. -/
example : (bgwLaw offspringLaw).real {T : LocallyFiniteTree | T.IsFinite} = 1 / 2 := by
  rw [bgwLaw_isFinite, extinctionProb_offspringLaw]

/-- The first generation of the BGW tree of `¼ δ₀ + ¼ δ₁ + ½ δ₂` has two vertices with
probability `½`. -/
example : bgwLaw offspringLaw {T : LocallyFiniteTree | T.generationSize 1 = 2} = 2⁻¹ := by
  have h := ((isGaltonWatson_generationSize offspringLaw).hasLaw 1).measure_eq (p := (· = 2))
    (measurableSet_singleton 2)
  rw [h, pow_one, gwKernel_one]
  simp [offspringLaw_def]

end Supercritical

/-! ### One child at every vertex -/

/-- With offspring law `δ₁`, almost surely every generation has exactly one vertex. -/
example : ∀ᵐ T ∂bgwLaw (dirac 1), ∀ n, T.generationSize n = 1 := by
  simp [ae_dirac_eq]

/-- With offspring law `δ₁`, the tree is finite with probability `0 = extinctionProb δ₁`. -/
example : (bgwLaw (dirac 1)).real {T : LocallyFiniteTree | T.IsFinite} = 0 := by
  rw [bgwLaw_isFinite, extinctionProb_dirac_one]

/-! ### Expected generation sizes -/

/-- The expected size of generation `n` is the `n`-th power of the offspring mean, in `[0, ∞]`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂bgwLaw ν = ν.offspringMean ^ n :=
  (isGaltonWatson_generationSize ν).lintegral_eq_pow n

/-! ### Depth against height -/

/-- The tree `node [node [leaf], leaf]` has `1`, `2` and `1` vertices at depths `0`, `1` and `2`. -/
example :
    (List.range 3).map (node () [node () [node () []], node () []]).toLocallyFinite.generationSize =
      [1, 2, 1] := by
  simp [List.range_succ]

/-- The tree `node [node [leaf], leaf]` has `2`, `1` and `1` vertices whose fringe subtree has
height `0`, `1` and `2`: these are not the generation sizes. -/
example :
    (List.range 3).map (fun h ↦ (node () [node () [node () []], node () []]).vertices.countP
      fun u ↦ ((node () [node () [node () []], node () []]).fringe? u).map height = some h) =
      [2, 1, 1] := by
  simp [List.range_succ]

end TauCeti.Examples.GaltonWatsonGenerationSize
