/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Correlation
import TauCeti.MeasureTheory.Measure.WithDensity.Fibre

/-!
# The diagonal Bessel amplitude at the identity

The identity block of a Bessel Poincaré compression is computed by summing correlations
of a class cutoff against an orthonormal family of Bessel coordinates. On the lattice
subgroup the phase is trivial; in the real unipotent integral it cancels between a coordinate
and its conjugate. The remaining fibre integral of the cutoff contributes the covolume.

The amplitude normalization is that of `New.Filling.amplitudeSum_besselS_one_eq_ite` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean).
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti.Bessel

/-- The diagonal class block at the identity, after identifying its terms with `Γ`, is the
covolume `c` times the identity in Bessel coordinates. Here `m` computes quotient integrals
for the action of `H`, `ν` is the measure in the unipotent direction, and `β` is the class
cutoff. The coordinate functions have one common unit phase, trivial on `Γ`. -/
theorem hasSum_identityAmplitude {H X ι : Type*} [Group H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
    {Γ : Subgroup H} [Countable Γ] {μ m : Measure X} {ν : Measure H} [SFinite ν]
    (hunfold : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) (m.prod ν) μ)
    {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure Γ) β) {c : ℝ≥0}
    (hc : ∀ᵐ x ∂m, ∫⁻ u, β (u • x) ∂ν = c)
    {W : ι → X → ℂ} (i j : ι) [Decidable (i = j)] {χ : H → Circle}
    (hχ : ∀ g ∈ Γ, χ g = 1)
    (hi : ∀ u x, W i (u • x) = (χ u : ℂ) * W i x)
    (hj : ∀ u x, W j (u • x) = (χ u : ℂ) * W j x)
    (hFm : Measurable (fun x ↦ W i x * star (W j x)))
    (hij : Integrable (fun x ↦ W i x * star (W j x)) m)
    (hgram : ∫ x, W i x * star (W j x) ∂m = if i = j then 1 else 0) :
    HasSum (fun g : Γ ↦ ∫ x, (β x * β (g⁻¹ • x)).toReal •
      (W i x * star (W j (g⁻¹ • x))) ∂μ) (if i = j then (c : ℂ) else 0) := by
  let F : X → ℂ := fun x ↦ W i x * star (W j x)
  -- On the continuous orbit the common phase disappears in the Gram integrand.
  have hFinv (u : H) (x : X) : F (u • x) = F x := by
    have hunit : (χ u : ℂ) * star (χ u : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
    calc
      F (u • x) = F x * ((χ u : ℂ) * star (χ u : ℂ)) := by
        simp only [F, hi, hj, star_mul]
        ac_rfl
      _ = F x := by rw [hunit, mul_one]
  have hdist := hunfold.identDistrib_withDensity_of_lintegral_const hβ.measurable hc hFm hFm
    (ae_of_all _ fun p ↦ hFinv p.2 p.1)
  have hFint := hdist.integrable_iff.mpr (hij.smul_measure_nnreal (c := c))
  have hFval : (∫ x, F x ∂μ.withDensity β) = if i = j then (c : ℂ) else 0 := by
    rw [hdist.integral_eq, integral_smul_measure]
    simp only [ENNReal.coe_toReal, hgram, smul_ite, smul_zero, Complex.real_smul, mul_one]
  -- An individual coordinate is fixed on the lattice orbit, so only the cutoff is translated.
  have hlattice (g : Γ) (x : X) : W j (g⁻¹ • x) = W j x := by
    simpa only [Subgroup.smul_def, hχ _ (g⁻¹).property, Circle.coe_one, one_mul] using
      hj (g⁻¹ : Γ) x
  simpa only [hlattice, F, hFval] using hβ.hasSum_integral_mul_inv_smul hFint

end TauCeti.Bessel
