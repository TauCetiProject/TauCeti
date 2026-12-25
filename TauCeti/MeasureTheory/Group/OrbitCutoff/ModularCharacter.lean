/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter.RightInvariant

/-!
# Unfolding an orbit cutoff along a measure scaled by the modular character

Let a second countable locally compact group `H` with a right invariant measure `ν` act on a
measure space `(X, μ)`, and suppose that `H` scales `μ` as it scales `ν` under left translation:
the image of `μ` under `x ↦ h • x` is `Δ(h⁻¹) μ`, for the modular character `Δ` of `H`
(Mathlib's `MeasureTheory.Measure.modularCharacter`). Then for an orbit cutoff `β`
(`MeasureTheory.IsOrbitCutoff`) the map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`.

If `ν` is also left invariant then `Δ = 1`, and this is
`MeasureTheory.IsOrbitCutoff.measurePreserving_smul`.

## Main results

* `MeasureTheory.IsOrbitCutoff.measurePreserving_smul_of_map_smul_eq`: unfolding.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure

open scoped ENNReal

namespace MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
  [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
  {X : Type*} [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
  {μ : Measure X} [SFinite μ] {β : X → ℝ≥0∞}

/-- **Unfolding.** Let `ν` be a right invariant measure on `H`, and let `H` scale the measure `μ`
on `X` by the modular character: the image of `μ` under `x ↦ h • x` is `Δ(h⁻¹) μ`, just as the
image of `ν` under left translation by `h` is `Δ(h⁻¹) ν`. For an orbit cutoff `β`, the map
`(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`. -/
theorem IsOrbitCutoff.measurePreserving_smul_of_map_smul_eq (hβ : IsOrbitCutoff ν β)
    (hμ : ∀ h : H, μ.map (h • ·) = modularCharacter h⁻¹ • μ) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  have hβm := hβ.measurable
  have h_smul : Measurable fun p : X × H ↦ p.2 • p.1 := by fun_prop
  refine ⟨h_smul, ext_of_lintegral _ fun f hf ↦ ?_⟩
  -- For fixed `h` substitute `x ↦ h⁻¹ • x`, which scales `μ` by `Δ(h⁻¹)`.
  have h_slice (h : H) : ∫⁻ x, β x * f (h • x) ∂μ =
      ∫⁻ x, modularCharacter h⁻¹ * β (h⁻¹ • x) * f x ∂μ := by
    have h_map := lintegral_map (μ := μ) (f := fun x ↦ β (h⁻¹ • x) * f x) (g := (h • ·))
      (by fun_prop) (by fun_prop)
    simp only [inv_smul_smul] at h_map
    rw [← h_map, hμ, ← coe_nnreal_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ (by fun_prop)]
    simp only [mul_assoc]
  have : Measurable fun h : H ↦ (modularCharacter h⁻¹ : ℝ≥0∞) :=
    (TauCeti.continuous_modularCharacter.comp continuous_inv).measurable.coe_nnreal_ennreal
  calc ∫⁻ y, f y ∂((μ.withDensity β).prod ν).map (fun p : X × H ↦ p.2 • p.1)
      = ∫⁻ h, ∫⁻ x, β x * f (h • x) ∂μ ∂ν := by
        rw [lintegral_map hf h_smul, lintegral_prod_symm' _ (by fun_prop)]
        refine lintegral_congr fun h ↦ ?_
        rw [lintegral_withDensity_eq_lintegral_mul _ hβm (by fun_prop)]
        simp only [Pi.mul_apply]
    _ = ∫⁻ x, ∫⁻ h, modularCharacter h⁻¹ * β (h⁻¹ • x) * f x ∂ν ∂μ := by
        simp only [h_slice]
        exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, f x ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_mul_const _ (by fun_prop),
          lintegral_modularCharacter_inv_mul_inv (ν := ν) (fun h ↦ β (h • x)), hβ.lintegral_smul,
          one_mul]

end MeasureTheory
