/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.OrbitCutoff.TranslatedCutoff
import TauCeti.MeasureTheory.Measure.WithDensity.Fibre

/-!
# Translated-cutoff correlations of functions with a common phase

Under a product unfolding with constant cutoff fibre mass, the translated-cutoff
correlations of two functions with a common unit phase sum to the fibre mass times
their Gram entry. The phase cancels along the fibres and is trivial on the counting subgroup.

In the Bessel application, `H` is the real unipotent group, `Γ` is the class unipotent
lattice, `χ` is the Bessel character, and `u` and `v` are coordinate functions of the full
Bessel function. Once the rational terms at identity reduction in a fixed class are
identified with `Γ`, the sum over `Γ` gives that diagonal class block. When the cutoff
fibre mass is the unipotent covolume, the block is that covolume times the quotient
Gram matrix. The theorem takes the indexing subgroup and fibre mass as inputs.

The Bessel identity-block formula is due to `New.Filling.amplitudeSum_besselS_one_eq_ite`
in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace MeasureTheory.MeasurePreserving

/-- Under a product unfolding of `μ` from `m × ν`, suppose the counting cutoff `β` for `Γ`
has constant fibre mass `c` along the `H`-action. For two functions `u` and `v` with the same
unit phase, trivial on `Γ`, their translated-cutoff correlations over `Γ` sum to `c` times
their Gram entry under `m`. -/
theorem hasSum_integral_mul_star_inv_smul {H X : Type*} [Group H] [MeasurableSpace H]
    [MeasurableSpace X] [MulAction H X] {Γ : Subgroup H} [MeasurableSingletonClass Γ]
    [Countable Γ] {μ m : Measure X} {ν : Measure H} [SFinite ν]
    (hunfold : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) (m.prod ν) μ)
    {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure Γ) β) {c : ℝ≥0}
    (hc : ∀ᵐ x ∂m, ∫⁻ h, β (h • x) ∂ν = c)
    {u v : X → ℂ} {χ : H → Circle}
    (hχ : ∀ g ∈ Γ, χ g = 1)
    (hu : ∀ h x, u (h • x) = (χ h : ℂ) * u x)
    (hv : ∀ h x, v (h • x) = (χ h : ℂ) * v x)
    (hFm : Measurable (fun x ↦ u x * star (v x)))
    (hF : Integrable (fun x ↦ u x * star (v x)) m) :
    HasSum (fun g : Γ ↦ ∫ x, (β x * β (g⁻¹ • x)).toReal •
      (u x * star (v (g⁻¹ • x))) ∂μ) ((c : ℂ) * ∫ x, u x * star (v x) ∂m) := by
  let F : X → ℂ := fun x ↦ u x * star (v x)
  -- Along an `H`-orbit the common phase disappears in the Gram integrand.
  have hFinv (h : H) (x : X) : F (h • x) = F x := by
    have hunit : (χ h : ℂ) * star (χ h : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
      simp
    calc
      F (h • x) = F x * ((χ h : ℂ) * star (χ h : ℂ)) := by
        simp only [F, hu, hv, star_mul]
        ac_rfl
      _ = F x := by rw [hunit, mul_one]
  have hdist := hunfold.identDistrib_withDensity_of_lintegral_const hβ.measurable hc hFm hFm
    (ae_of_all _ fun p ↦ hFinv p.2 p.1)
  have hFint := hdist.integrable_iff.mpr (hF.smul_measure_nnreal (c := c))
  have hFval : (∫ x, F x ∂μ.withDensity β) = (c : ℂ) * ∫ x, F x ∂m := by
    rw [hdist.integral_eq, integral_smul_measure]
    simp only [ENNReal.coe_toReal, Complex.real_smul, F]
  -- The second function is fixed on the lattice orbit, so only the cutoff is translated.
  have hlattice (g : Γ) (x : X) : v (g⁻¹ • x) = v x := by
    simpa only [Subgroup.smul_def, hχ _ (g⁻¹).property, Circle.coe_one, one_mul] using
      hv (g⁻¹ : Γ) x
  -- The unfolding is the action map with its arguments swapped. Mathlib then supplies
  -- the measurability of constant translations by elements of the subgroup.
  have : MeasurableSMul₂ H X := by
    refine ⟨?_⟩
    unfold Function.uncurry
    exact hunfold.measurable.comp measurable_swap
  simpa only [hlattice, F, hFval] using hβ.hasSum_integral_mul_inv_smul hFint

end MeasureTheory.MeasurePreserving
