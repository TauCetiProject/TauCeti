/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.Probability.RandomSums.Norm.Index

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

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Proposition 7.5.4, pp. 131–132.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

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

end NormedField

section UnitLaw

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s C : ℝ≥0∞}

/-- For a sign-symmetric unimodular law, `αₛ⁺` is an admissible multiplier: the random norm with
independent entry coefficients is at most `αₛ⁺` times the random norm with products of row and
column coefficients, for arrays indexed by any finite types. This holds at every moment,
including infinity. -/
theorem lawNorm_le_alphaPlus_mul (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : ι × κ → E) :
    lawNorm ν s x ≤ alphaPlus E ν s * doubleNorm ν s x := by
  -- Relabel the rows and the columns by initial segments of `ℕ`.
  obtain ⟨x, rfl⟩ : ∃ y, x = y ∘ (Fintype.equivFin ι).prodCongr (Fintype.equivFin κ) :=
    ⟨_, (Equiv.comp_symm_eq _ _ x).1 rfl⟩
  rw [lawNorm_comp_equiv, Equiv.prodCongr_apply, doubleNorm_comp_prodMap]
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
entry coefficients, for arrays indexed by any finite types. This holds at every moment,
including infinity. -/
theorem doubleNorm_le_alphaMinus_mul (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : ι × κ → E) :
    doubleNorm ν s x ≤ alphaMinus E ν s * lawNorm ν s x := by
  -- Relabel the rows and the columns by initial segments of `ℕ`.
  obtain ⟨x, rfl⟩ : ∃ y, x = y ∘ (Fintype.equivFin ι).prodCongr (Fintype.equivFin κ) :=
    ⟨_, (Equiv.comp_symm_eq _ _ x).1 rfl⟩
  rw [lawNorm_comp_equiv, Equiv.prodCongr_apply, doubleNorm_comp_prodMap]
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
