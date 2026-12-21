/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.SphereFibres
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Sphere-fibre disintegration at the complex hermitian place

Reparametrizes the sphere-fibre disintegration kernel `Matrix.unitaryGroupOf.sphereKernel` on `ℂ^κ`
by the skew-adjoint scalars `β ∈ iℝ` via `β ↦ 2 * Im β`, matching `TauCeti.HermitianPlace.complex`
where `δ⁻¹ β = 2 * Im β`.

For `1 < Fintype.card κ` and a right-invariant probability measure `μ` on `U(κ)` equipped with an
opens-measurable σ-algebra, the rescaled kernel `μ.complexSphereKernel k` satisfies
`TauCeti.HermitianPlace.complex.IsDisintegration 1 volume` and gives every sup-norm closed ball
centered at zero of radius `R` mass at most `2 π ^ #κ (#κ R²) ^ (#κ - 1) / (#κ - 1)! * μ univ`.
Taking `μ` to be the Haar probability measure on `U(κ)` yields
`TauCeti.HermitianPlace.exists_isDisintegration_complex_one`.

## Main definitions and results

* `MeasureTheory.Measure.complexSphereKernel`: reparametrization of `2 • sphereKernel μ k` by
  `skewAdjoint ℂ` (`β ↦ 2 * Im β`).
* `MeasureTheory.Measure.complexSphereKernel_closedBall_le`: upper bound on the mass of a sup-norm
  closed ball centered at zero under `μ.complexSphereKernel k β`, proportional to `μ univ`.
* `MeasureTheory.Measure.isDisintegration_complexSphereKernel`: for `1 < Fintype.card κ` and a
  right-invariant probability measure `μ` on `U(κ)` equipped with an opens-measurable σ-algebra,
  `μ.complexSphereKernel k` disintegrates Lebesgue measure on `ℂ^κ` along `1` at
  `TauCeti.HermitianPlace.complex`.
* `TauCeti.HermitianPlace.exists_isDisintegration_complex_one`: existence of an s-finite kernel
  disintegrating Lebesgue measure on `ℂ^κ` (`#κ ≥ 2`) along `1` at `TauCeti.HermitianPlace.complex`
  with the box mass bound `2 π ^ #κ (#κ R²) ^ (#κ - 1) / (#κ - 1)!`.

## Provenance

Adapted from `New.Floors.exists_isDisintegration_le_sphereDensity` in
`src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), built directly on `Matrix.unitaryGroupOf.sphereKernel` and generalized to any right-invariant
probability measure on `U(κ)` equipped with an opens-measurable σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Nat NNReal ENNReal

namespace MeasureTheory.Measure

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Reparametrization of `2 • sphereKernel μ k` by the skew-adjoint scalars `β ∈ iℝ` via
`β ↦ 2 * Im β`, matching `TauCeti.HermitianPlace.complex` where `δ⁻¹ β = 2 * Im β`. -/
noncomputable def complexSphereKernel [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    Kernel (skewAdjoint ℂ) (κ → ℂ) :=
  ((Matrix.unitaryGroupOf.sphereKernel μ k).comap (fun β : skewAdjoint ℂ ↦ 2 * (β : ℂ).im)
    (by fun_prop)).withDensity fun _ _ ↦ 2

instance isSFiniteKernel_complexSphereKernel
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    IsSFiniteKernel (μ.complexSphereKernel k) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofNat_ne_top

/-- Evaluation of `μ.complexSphereKernel k` at `β ∈ iℝ`: it is
`2 • Matrix.unitaryGroupOf.sphereKernel μ k (2 * Im β)`. -/
@[simp]
theorem complexSphereKernel_apply [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) (β : skewAdjoint ℂ) :
    μ.complexSphereKernel k β =
      (2 : ℝ≥0∞) • Matrix.unitaryGroupOf.sphereKernel μ k (2 * (β : ℂ).im) := by
  rw [complexSphereKernel, Kernel.withDensity_apply _ measurable_const, withDensity_const,
    Kernel.comap_apply]

/-- **Closed-ball mass bound for `complexSphereKernel`.** For any measure `μ` on `U(κ)`, every
fibre `μ.complexSphereKernel k β` gives the sup-norm closed ball centered at zero of radius `R`
mass at most `2 π ^ m (m R²) ^ (m - 1) / (m - 1)! * μ univ`, where `m = Fintype.card κ`. -/
theorem complexSphereKernel_closedBall_le
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) (β : skewAdjoint ℂ) (R : ℝ) :
    μ.complexSphereKernel k β (Metric.closedBall 0 R) ≤
      ENNReal.ofReal (2 * π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!) * μ univ := by
  rw [complexSphereKernel_apply, smul_apply, smul_eq_mul, mul_assoc (2 : ℝ),
    mul_div_assoc (2 : ℝ), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  gcongr
  exact Matrix.unitaryGroupOf.sphereKernel_closedBall_le μ k (2 * (β : ℂ).im) R

/-- **Sphere-fibre disintegration at `TauCeti.HermitianPlace.complex`.** For `1 < Fintype.card κ`
and a right-invariant probability measure `μ` on `U(κ)` equipped with an opens-measurable
σ-algebra, `μ.complexSphereKernel k` disintegrates Lebesgue measure on `ℂ^κ` along the standard
hermitian form `1` at the complex place. -/
theorem isDisintegration_complexSphereKernel
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    [OpensMeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (hκ : 1 < Fintype.card κ) (k : κ) :
    TauCeti.HermitianPlace.complex.IsDisintegration (1 : Matrix κ κ ℂ) volume
      (μ.complexSphereKernel k) := by
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · have : IsFiniteMeasure (Matrix.unitaryGroupOf.sphereKernel μ k (2 * (β : ℂ).im)) := by
      rw [Matrix.unitaryGroupOf.sphereKernel_apply]
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (μ.complexSphereKernel k β) := by
      rw [complexSphereKernel_apply]
      exact Measure.smul_finite _ ENNReal.ofNat_ne_top
    exact BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f.toBoundedContinuousFunction
  · simp_rw [complexSphereKernel_apply, lintegral_smul_measure, smul_eq_mul]
    exact (ENNReal.continuous_const_mul ENNReal.ofNat_ne_top).comp
      ((Matrix.unitaryGroupOf.continuous_lintegral_sphereKernel μ k f.continuous).comp
        (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)))
  · have hform (x : κ → ℂ) :
        star x ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    simp_rw [hform]
    have hemb : MeasurableEmbedding TauCeti.HermitianPlace.imaginaryAxisEquiv :=
      TauCeti.HermitianPlace.imaginaryAxisEquiv.toHomeomorph.measurableEmbedding
    rw [Matrix.unitaryGroupOf.lintegral_eq_lintegral_sphereKernel μ hκ k
        (F := fun p : ℝ × (κ → ℂ) ↦ f ((p.1 : ℂ), p.2))
        (hf.comp (Complex.continuous_ofReal.measurable.prodMap measurable_id)),
      TauCeti.HermitianPlace.complex_ν, hemb.lintegral_map]
    have hmul : ∫⁻ r : ℝ, ∫⁻ x, f ((r : ℂ), x) ∂Matrix.unitaryGroupOf.sphereKernel μ k r =
        2 * ∫⁻ t : ℝ, ∫⁻ x, f (((2 * t : ℝ) : ℂ), x)
          ∂Matrix.unitaryGroupOf.sphereKernel μ k (2 * t) := by
      simpa [smul_eq_mul, mul_inv_cancel_left₀ (two_ne_zero (α := ℝ))] using
        Measure.lintegral_comp_inv_smul (volume : Measure ℝ)
          (fun t : ℝ ↦ ∫⁻ x, f (((2 * t : ℝ) : ℂ), x)
            ∂Matrix.unitaryGroupOf.sphereKernel μ k (2 * t)) two_ne_zero
    rw [hmul, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun t ↦ ?_
    have hδ : (↑TauCeti.HermitianPlace.complex.δ⁻¹ : ℂ) *
        (TauCeti.HermitianPlace.imaginaryAxisEquiv t : ℂ) = ((2 * t : ℝ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, TauCeti.HermitianPlace.coe_complex_δ,
        TauCeti.HermitianPlace.coe_imaginaryAxisEquiv]
      field_simp [Complex.I_ne_zero]
      simp
    have him : (TauCeti.HermitianPlace.imaginaryAxisEquiv t : ℂ).im = t := by
      simp [TauCeti.HermitianPlace.coe_imaginaryAxisEquiv]
    rw [complexSphereKernel_apply, lintegral_smul_measure, smul_eq_mul, hδ, him]

end MeasureTheory.Measure

namespace TauCeti.HermitianPlace

/-- **Existence of the sphere-fibre disintegration with box bound over `ℂ`.** For `1 < #κ`,
there exists an s-finite kernel `l : Kernel (skewAdjoint ℂ) (κ → ℂ)` disintegrating Lebesgue
measure on `ℂ^κ` along `1` at `TauCeti.HermitianPlace.complex` such that every fibre `l β` assigns
to the box `{y | ∀ i, ‖y i‖ ≤ R}` mass at most `2 π ^ #κ (#κ R²) ^ (#κ - 1) / (#κ - 1)!`. -/
theorem exists_isDisintegration_complex_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 1 < Fintype.card κ) :
    ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complex.IsDisintegration (1 : Matrix κ κ ℂ) volume l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (2 * π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (zero_lt_one.trans hκ)
  let k : κ := Classical.arbitrary κ
  let _ : MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := borel _
  have : BorelSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := ⟨rfl⟩
  have : CompactSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) :=
    isCompact_iff_compactSpace.mp (Matrix.unitaryGroupOf_one (n := κ) (R := ℂ) ▸
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup)
  let μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_haarMeasure_top
  have : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  refine ⟨μ.complexSphereKernel k, inferInstance,
    μ.isDisintegration_complexSphereKernel hκ k, fun β R ↦ ?_⟩
  have hbox : {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} = Metric.closedBall (0 : κ → ℂ) R := by
    ext y; simp [closedBall_pi']
  rw [hbox]
  simpa only [measure_univ, mul_one] using μ.complexSphereKernel_closedBall_le k β R

end TauCeti.HermitianPlace
