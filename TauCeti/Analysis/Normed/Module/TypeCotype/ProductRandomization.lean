/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.Probability.RandomSums.Norm.Comparison

/-!
# Independent entries versus products of independent families

A finite array `x : Fin k × Fin l → E` can be randomized in two ways with a coefficient law `ν`:
with one independent coefficient for each entry, giving the random norm
`MeasureTheory.Measure.lawNorm ν s x`, or with the product `εᵢ ε'ⱼ` of a row coefficient and a
column coefficient taken from two independent families, giving
`MeasureTheory.Measure.doubleNorm ν s x`.

* `TauCeti.TypeCotype.alphaPlus E ν s` is the constant `αₛ⁺`, the supremum over all array sizes
  of the ratios `lawNorm ν s x / doubleNorm ν s x`;
* `TauCeti.TypeCotype.alphaMinus E ν s` is the constant `αₛ⁻`, the supremum over all array sizes
  of the ratios `doubleNorm ν s x / lawNorm ν s x`.

Both are suprema of ratios in `ℝ≥0∞`, so they may be infinite. For a sign-symmetric unimodular
law, such as real signs or complex phases, both random norms of a nonzero array are finite and
nonzero at nonzero moments, so these constants are the optimal multipliers in
`lawNorm ν s x ≤ αₛ⁺ * doubleNorm ν s x` and `doubleNorm ν s x ≤ αₛ⁻ * lawNorm ν s x`. They are
admissible (`TauCeti.TypeCotype.lawNorm_le_alphaPlus_mul`,
`TauCeti.TypeCotype.doubleNorm_le_alphaMinus_mul`) and they are characterized by the finite
tests (`TauCeti.TypeCotype.alphaPlus_le_iff`, `TauCeti.TypeCotype.alphaMinus_le_iff`).

For an arbitrary law every finite constant strictly above `αₛ⁺` or `αₛ⁻` is still an admissible
multiplier (`TauCeti.TypeCotype.lawNorm_le_mul_of_alphaPlus_lt`,
`TauCeti.TypeCotype.doubleNorm_le_mul_of_alphaMinus_lt`). Suppose that the random norms of single
sums for two laws `μ` and `ν` are comparable, with multiplier `A` from `ν` to `μ` and `B` from `μ`
to `ν`. Then `αₛ⁺` for `μ` is at most `A B²` times `αₛ⁺` for `ν`, and `αₛ⁻` for `μ` is at most
`A² B` times `αₛ⁻` for `ν` (`TauCeti.TypeCotype.alphaPlus_le_mul_of_lawNorm_le`,
`TauCeti.TypeCotype.alphaMinus_le_mul_of_lawNorm_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Proposition 7.5.4, pp. 131–132.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The constant `αₛ⁺`: the supremum, over arrays of every size, of the ratio of the random norm
with independent entry coefficients to the random norm with products of independent row and
column coefficients. For a sign-symmetric unimodular law it is the optimal multiplier bounding the
former by the latter (`TauCeti.TypeCotype.alphaPlus_le_iff`). -/
def alphaPlus (ν : Measure 𝕜) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (l : ℕ) (x : Fin k × Fin l → E), lawNorm ν s x / doubleNorm ν s x

/-- The constant `αₛ⁻`: the supremum, over arrays of every size, of the ratio of the random norm
with products of independent row and column coefficients to the random norm with independent entry
coefficients. For a sign-symmetric unimodular law it is the optimal multiplier bounding the former
by the latter (`TauCeti.TypeCotype.alphaMinus_le_iff`). -/
def alphaMinus (ν : Measure 𝕜) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (l : ℕ) (x : Fin k × Fin l → E), doubleNorm ν s x / lawNorm ν s x

variable {E} {ν : Measure 𝕜} {s : ℝ≥0∞} {k l : ℕ}

/-- The ratio formula for `αₛ⁺`. -/
theorem alphaPlus_def : alphaPlus E ν s =
    ⨆ (k : ℕ) (l : ℕ) (x : Fin k × Fin l → E), lawNorm ν s x / doubleNorm ν s x := (rfl)

/-- The ratio formula for `αₛ⁻`. -/
theorem alphaMinus_def : alphaMinus E ν s =
    ⨆ (k : ℕ) (l : ℕ) (x : Fin k × Fin l → E), doubleNorm ν s x / lawNorm ν s x := (rfl)

/-- Every array's ratio bounds `αₛ⁺` from below. -/
theorem div_le_alphaPlus (x : Fin k × Fin l → E) :
    lawNorm ν s x / doubleNorm ν s x ≤ alphaPlus E ν s := by
  rw [alphaPlus_def]
  exact le_iSup_of_le k <| le_iSup_of_le l <| le_iSup_of_le x le_rfl

/-- Every array's ratio bounds `αₛ⁻` from below. -/
theorem div_le_alphaMinus (x : Fin k × Fin l → E) :
    doubleNorm ν s x / lawNorm ν s x ≤ alphaMinus E ν s := by
  rw [alphaMinus_def]
  exact le_iSup_of_le k <| le_iSup_of_le l <| le_iSup_of_le x le_rfl

/-- A constant passing every finite test bounds `αₛ⁺`. -/
theorem alphaPlus_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k l : ℕ) (x : Fin k × Fin l → E), lawNorm ν s x ≤ C * doubleNorm ν s x) :
    alphaPlus E ν s ≤ C := by
  rw [alphaPlus_def]
  exact iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun x ↦ ENNReal.div_le_of_le_mul (h k l x)

/-- A constant passing every finite test bounds `αₛ⁻`. -/
theorem alphaMinus_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k l : ℕ) (x : Fin k × Fin l → E), doubleNorm ν s x ≤ C * lawNorm ν s x) :
    alphaMinus E ν s ≤ C := by
  rw [alphaMinus_def]
  exact iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun x ↦ ENNReal.div_le_of_le_mul (h k l x)

/-- For every coefficient law, each finite constant strictly above `αₛ⁺` is an admissible
multiplier. The strict inequality covers arrays for which both random norms vanish or are
infinite, where the ratio carries no information. -/
theorem lawNorm_le_mul_of_alphaPlus_lt {C : ℝ≥0∞} (h : alphaPlus E ν s < C) (hC : C ≠ ∞)
    (x : Fin k × Fin l → E) : lawNorm ν s x ≤ C * doubleNorm ν s x :=
  (ENNReal.div_le_iff_le_mul (.inr hC) (.inr h.bot_lt.ne')).1 ((div_le_alphaPlus x).trans h.le)

/-- For every coefficient law, each finite constant strictly above `αₛ⁻` is an admissible
multiplier. The strict inequality covers arrays for which both random norms vanish or are
infinite, where the ratio carries no information. -/
theorem doubleNorm_le_mul_of_alphaMinus_lt {C : ℝ≥0∞} (h : alphaMinus E ν s < C) (hC : C ≠ ∞)
    (x : Fin k × Fin l → E) : doubleNorm ν s x ≤ C * lawNorm ν s x :=
  (ENNReal.div_le_iff_le_mul (.inr hC) (.inr h.bot_lt.ne')).1 ((div_le_alphaMinus x).trans h.le)

end NormedField

section ChangeLaw

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ ν : Measure 𝕜} [SigmaFinite μ] [SigmaFinite ν] {s : ℝ≥0∞} {A B : ℝ≥0}

/-- **Changing the law in `αₛ⁺`.** If on single random sums the norm for `μ` is at most `A` times
the norm for `ν`, and the norm for `ν` is at most `B` times the norm for `μ`, then `αₛ⁺` for `μ`
is at most `A B²` times `αₛ⁺` for `ν`. -/
theorem alphaPlus_le_mul_of_lawNorm_le
    (hμν : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ s x ≤ A * lawNorm ν s x)
    (hνμ : ∀ (n : ℕ) (x : Fin n → E), lawNorm ν s x ≤ B * lawNorm μ s x) :
    alphaPlus E μ s ≤ A * B ^ 2 * alphaPlus E ν s := by
  rw [alphaPlus_def]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun x ↦ ?_
  have hx := lawNorm_le_mul_of_forall_fin hμν x
  rcases eq_or_ne B 0 with rfl | hB
  · have h0 : lawNorm ν s x = 0 := by simpa using lawNorm_le_mul_of_forall_fin hνμ x
    have h1 : lawNorm μ s x = 0 := by simpa [h0] using hx
    simp [h1]
  have hB₀ : (B : ℝ≥0∞) ^ 2 ≠ 0 := by simpa using hB
  calc lawNorm μ s x / doubleNorm μ s x
      ≤ A * lawNorm ν s x / doubleNorm μ s x := ENNReal.div_le_div_right hx _
    _ = A * B ^ 2 * (lawNorm ν s x / (B ^ 2 * doubleNorm μ s x)) := by
        rw [mul_div_assoc, ← ENNReal.mul_div_mul_left _ _ hB₀ (by finiteness), mul_div_assoc,
          mul_assoc]
    _ ≤ A * B ^ 2 * (lawNorm ν s x / doubleNorm ν s x) := by
        gcongr
        exact doubleNorm_le_sq_mul_of_lawNorm_le hνμ le_rfl x
    _ ≤ A * B ^ 2 * alphaPlus E ν s := by
        gcongr
        exact div_le_alphaPlus x

/-- **Changing the law in `αₛ⁻`.** If on single random sums the norm for `μ` is at most `A` times
the norm for `ν`, and the norm for `ν` is at most `B` times the norm for `μ`, then `αₛ⁻` for `μ`
is at most `A² B` times `αₛ⁻` for `ν`. -/
theorem alphaMinus_le_mul_of_lawNorm_le
    (hμν : ∀ (n : ℕ) (x : Fin n → E), lawNorm μ s x ≤ A * lawNorm ν s x)
    (hνμ : ∀ (n : ℕ) (x : Fin n → E), lawNorm ν s x ≤ B * lawNorm μ s x) :
    alphaMinus E μ s ≤ A ^ 2 * B * alphaMinus E ν s := by
  rw [alphaMinus_def]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun x ↦ ?_
  have hx := doubleNorm_le_sq_mul_of_lawNorm_le hμν le_rfl x
  rcases eq_or_ne B 0 with rfl | hB
  · have h0 : doubleNorm ν s x = 0 := by
      simpa using doubleNorm_le_sq_mul_of_lawNorm_le hνμ le_rfl x
    have h1 : doubleNorm μ s x = 0 := by simpa [h0] using hx
    simp [h1]
  have hB₀ : (B : ℝ≥0∞) ≠ 0 := by simpa using hB
  calc doubleNorm μ s x / lawNorm μ s x
      ≤ A ^ 2 * doubleNorm ν s x / lawNorm μ s x := ENNReal.div_le_div_right hx _
    _ = A ^ 2 * B * (doubleNorm ν s x / (B * lawNorm μ s x)) := by
        rw [mul_div_assoc, ← ENNReal.mul_div_mul_left _ _ hB₀ (by finiteness), mul_div_assoc,
          mul_assoc]
    _ ≤ A ^ 2 * B * (doubleNorm ν s x / lawNorm ν s x) := by
        gcongr
        exact lawNorm_le_mul_of_forall_fin hνμ x
    _ ≤ A ^ 2 * B * alphaMinus E ν s := by
        gcongr
        exact div_le_alphaMinus x

end ChangeLaw

section UnitLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {s C : ℝ≥0∞} {k l : ℕ}

/-- For a sign-symmetric unimodular law, `αₛ⁺` is an admissible multiplier: the random norm with
independent entry coefficients is at most `αₛ⁺` times the random norm with products of row and
column coefficients. This holds at every moment, including infinity. -/
theorem lawNorm_le_alphaPlus_mul (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : Fin k × Fin l → E) :
    lawNorm ν s x ≤ alphaPlus E ν s * doubleNorm ν s x := by
  rcases eq_or_ne (doubleNorm ν s x) 0 with h0 | h0
  · -- A vanishing double norm forces the array, or the exponent, to vanish.
    rcases eq_or_ne s 0 with rfl | hs
    · rw [lawNorm_def, eLpNorm_exponent_zero (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i))]
      exact zero_le
    · rw [(doubleNorm_eq_zero_iff_of_ae_norm_eq_one hν hs).1 h0, lawNorm_zero]
      exact zero_le
  exact (ENNReal.div_le_iff_le_mul (.inl h0)
    (.inl (doubleNorm_ne_top_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le) x))).1
    (div_le_alphaPlus x)

/-- For a sign-symmetric unimodular law, `αₛ⁻` is an admissible multiplier: the random norm with
products of row and column coefficients is at most `αₛ⁻` times the random norm with independent
entry coefficients. This holds at every moment, including infinity. -/
theorem doubleNorm_le_alphaMinus_mul (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : Fin k × Fin l → E) :
    doubleNorm ν s x ≤ alphaMinus E ν s * lawNorm ν s x := by
  rcases eq_or_ne (lawNorm ν s x) 0 with h0 | h0
  · -- A vanishing random norm forces the array, or the exponent, to vanish.
    rcases eq_or_ne s 0 with rfl | hs
    · rw [doubleNorm_exponent_zero]
      exact zero_le
    · rw [lawNorm_def, eLpNorm_eq_zero_iff hs] at h0
      rw [eq_zero_of_ae_sum_smul_eq_zero hν h0, doubleNorm_zero]
      exact zero_le
  have htop : lawNorm ν s x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lawNorm_le_sum_norm_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le) x)
  exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).1 (div_le_alphaMinus x)

/-- For a sign-symmetric unimodular law, a constant bounds `αₛ⁺` exactly when it passes every
finite test comparing independent entry coefficients with products of row and column
coefficients. -/
theorem alphaPlus_le_iff (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : alphaPlus E ν s ≤ C ↔
    ∀ (k l : ℕ) (x : Fin k × Fin l → E), lawNorm ν s x ≤ C * doubleNorm ν s x :=
  ⟨fun h _ _ x ↦ (lawNorm_le_alphaPlus_mul hν x).trans (mul_le_mul_left h _),
    alphaPlus_le_of_forall⟩

/-- For a sign-symmetric unimodular law, a constant bounds `αₛ⁻` exactly when it passes every
finite test comparing products of row and column coefficients with independent entry
coefficients. -/
theorem alphaMinus_le_iff (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : alphaMinus E ν s ≤ C ↔
    ∀ (k l : ℕ) (x : Fin k × Fin l → E), doubleNorm ν s x ≤ C * lawNorm ν s x :=
  ⟨fun h _ _ x ↦ (doubleNorm_le_alphaMinus_mul hν x).trans (mul_le_mul_left h _),
    alphaMinus_le_of_forall⟩

end UnitLaw

end TauCeti.TypeCotype
