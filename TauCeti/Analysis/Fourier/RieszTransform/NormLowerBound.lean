/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Regularized
public import TauCeti.Analysis.Fourier.Multiplier.Prod
public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Directional Hilbert bounds from Riesz bounds

Stretching frequency space in a unit direction makes the Riesz symbol converge to the
directional Hilbert symbol. Every stretch is invertible, so affine invariance and lower
semicontinuity transfer the original Fourier multiplier bound without changing its constant.
The statements concern full-core multipliers on arbitrary complex Banach fibres; they do not
require a Hilbert structure, reflexivity, or a UMD assumption on the fibre.

High-frequency dilations also pass a regularized Riesz bound to the homogeneous symbol.
Thus a regularized Riesz bound controls the directional Hilbert multiplier as well.
The directional Hilbert norm equals the line Hilbert norm, giving the line Hilbert norm
as a lower bound for both homogeneous and regularized unit-direction Riesz norms.

The same limits apply to every power of these symbols. Since an odd power of the line Hilbert
symbol `-i sgn t` is that symbol up to sign (`TauCeti.rieszSymbol_one_pow_of_odd`), the line
Hilbert norm is also a lower bound for the multiplier norms of odd powers of homogeneous and
regularized unit-direction Riesz symbols
(`TauCeti.fourierMultiplierNorm_hilbert_le_regularizedRiesz_pow`). Odd powers arise as the
symbols of `∂_v^k J^{-k}`, which compare Sobolev and Bessel-potential norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (the lower bound for Riesz transform norms).
-/

public noncomputable section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Stretching frequencies in a unit direction has the directional Hilbert symbol as its
pointwise limit, including on the hyperplane orthogonal to that direction. -/
theorem tendsto_rieszSymbol_add_natCast_inner_smul {v : V} (hv : ‖v‖ = 1) (ξ : V) :
    Tendsto (fun n : ℕ ↦ rieszSymbol v (ξ + (n : ℝ) • (⟪ξ, v⟫ • v))) atTop
      (𝓝 (rieszSymbol (1 : ℝ) ⟪ξ, v⟫)) := by
  by_cases hξ : ⟪ξ, v⟫ = 0
  · simp [hξ, rieszSymbol_apply]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hlim : Tendsto (fun n : ℕ ↦
      (1 / ((n : ℝ) + 1)) • ξ + ((n : ℝ) / (n + 1)) • (⟪ξ, v⟫ • v)) atTop
      (𝓝 (⟪ξ, v⟫ • v)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ξ).add
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).smul_const (⟪ξ, v⟫ • v))
  have hc : ContinuousAt (rieszSymbol v) (⟪ξ, v⟫ • v) :=
    (contDiffOn_rieszSymbol v).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds (by simpa using smul_ne_zero hξ hv0))
  have he : rieszSymbol v (⟪ξ, v⟫ • v) = rieszSymbol (1 : ℝ) ⟪ξ, v⟫ := by
    rw [rieszSymbol_apply, rieszSymbol_apply]
    simp [real_inner_smul_left, norm_smul, hv]
  rw [← he]
  apply (hc.tendsto.comp hlim).congr
  intro n
  have he : (1 / ((n : ℝ) + 1)) • ξ + ((n : ℝ) / (n + 1)) • (⟪ξ, v⟫ • v) =
      (1 / ((n : ℝ) + 1)) • (ξ + (n : ℝ) • (⟪ξ, v⟫ • v)) := by
    simp [smul_add, smul_smul, div_eq_mul_inv, mul_comm, mul_assoc]
  simp only [Function.comp_apply]
  rw [he]
  exact rieszSymbol_smul_right (by positivity) _ _

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A multiplier bound for a power of a regularized Riesz symbol passes to the same power of the
homogeneous symbol with no loss of constant, by high-frequency dilation. This holds at every
nonzero exponent. -/
theorem FourierMultiplierBound.riesz_pow_of_regularizedRiesz_pow (hp : p ≠ 0) (a : ℝ≥0)
    (v : V) (k : ℕ)
    (h : FourierMultiplierBound p
      (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ ^ k • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ ^ k • ContinuousLinearMap.id ℂ X) C := by
  apply FourierMultiplierBound.of_ae_tendsto hp
    (M := fun n ξ ↦ NNReal.regularizedRieszSymbol a v (((n : ℝ) + 1) • ξ) ^ k •
      ContinuousLinearMap.id ℂ X)
  · intro n
    exact (((NNReal.measurable_regularizedRieszSymbol a v).comp
      (measurable_const.smul measurable_id)).pow_const k).aestronglyMeasurable.smul
        aestronglyMeasurable_const
  · intro n
    let e : V ≃L[ℝ] V :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 ((n : ℝ) + 1) (by positivity))
    have he (ξ : V) : e ξ = ((n : ℝ) + 1) • ξ := by simp [e, Units.smul_def]
    simpa only [he, add_zero] using h.comp_affine e 0
  · filter_upwards with ξ x
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
      ((NNReal.tendsto_regularizedRieszSymbol_natCast_smul a v ξ).pow k).smul_const x

/-- A regularized Riesz multiplier bound passes to the homogeneous Riesz symbol with no loss
of constant, by high-frequency dilation. This holds at every nonzero exponent. -/
theorem FourierMultiplierBound.riesz_of_regularizedRiesz (hp : p ≠ 0) (a : ℝ≥0) (v : V)
    (h : FourierMultiplierBound p
      (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) C := by
  simpa using FourierMultiplierBound.riesz_pow_of_regularizedRiesz_pow (k := 1) hp a v
    (by simpa using h)

/-- Regularization cannot decrease the optimal Riesz multiplier norm, allowing infinite
norms and arbitrary complex Banach fibres. -/
theorem fourierMultiplierNorm_riesz_le_regularizedRiesz (hp : p ≠ 0) (a : ℝ≥0) (v : V) :
    fourierMultiplierNorm p (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X) := by
  apply le_fourierMultiplierNorm_iff.mpr
  intro C hC
  exact (hC.riesz_of_regularizedRiesz hp a v).norm_le

/-- A multiplier bound for a power of the Riesz symbol in a unit direction implies the bound for
the same power of the directional Hilbert symbol, with the same constant. This conclusion holds
at every nonzero exponent. -/
theorem FourierMultiplierBound.directionalHilbert_pow_of_riesz_pow (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1) (k : ℕ)
    (h : FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ ^ k • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ ^ k • ContinuousLinearMap.id ℂ X) C := by
  have hunit (n : ℕ) :
      IsUnit (1 + ((n : ℝ) • (InnerProductSpace.toDual ℝ V v).toLinearMap) v) := by
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow,
      smul_eq_mul, mul_one, isUnit_iff_ne_zero]
    positivity
  let e (n : ℕ) : V ≃L[ℝ] V := (LinearEquiv.dilatransvection (hunit n)).toContinuousLinearEquiv
  have he (n : ℕ) (ξ : V) : e n ξ = ξ + (n : ℝ) • (⟪ξ, v⟫ • v) := by
    simp [e, LinearEquiv.dilatransvection.apply, real_inner_comm, smul_smul]
  apply FourierMultiplierBound.of_ae_tendsto hp
    (M := fun n ξ ↦ rieszSymbol v (e n ξ) ^ k • ContinuousLinearMap.id ℂ X)
  · intro n
    exact (((measurable_rieszSymbol v).comp (e n).continuous.measurable).pow_const k
      ).aestronglyMeasurable.smul aestronglyMeasurable_const
  · intro n
    simpa using h.comp_affine (e n) 0
  · filter_upwards with ξ x
    simpa only [he, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply] using
      ((tendsto_rieszSymbol_add_natCast_inner_smul hv ξ).pow k).smul_const x

/-- A Riesz multiplier bound in a unit direction implies the directional Hilbert multiplier
bound with the same constant. This conclusion holds at every nonzero exponent. -/
theorem FourierMultiplierBound.directionalHilbert_of_riesz (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1)
    (h : FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) C := by
  simpa using FourierMultiplierBound.directionalHilbert_pow_of_riesz_pow (k := 1) hp hv
    (by simpa using h)

/-- **Odd powers of a Riesz symbol control the Hilbert symbol.** For odd `k`, a multiplier bound
for the `k`-th power of the Riesz symbol in a unit direction implies the directional Hilbert
multiplier bound with the same constant: the limiting symbol `(-i sgn ⟪ξ, v⟫) ^ k` is
`± (-i sgn ⟪ξ, v⟫)`. This conclusion holds at every nonzero exponent. -/
theorem FourierMultiplierBound.directionalHilbert_of_riesz_pow (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1) {k : ℕ} (hk : Odd k)
    (h : FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol v ξ ^ k • ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) C := by
  have hc : ‖((-1 : ℂ) ^ (k / 2))‖₊ = 1 := by simp
  have h' := (h.directionalHilbert_pow_of_riesz_pow hp hv k).smul ((-1 : ℂ) ^ (k / 2))
  rw [hc, one_mul] at h'
  refine h'.congr (.of_forall fun ξ ↦ ?_)
  rw [Pi.smul_apply, smul_smul, rieszSymbol_one_pow_of_odd hk, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The directional Hilbert multiplier norm is no larger than the Riesz multiplier norm
in the same unit direction, allowing infinite norms. -/
theorem fourierMultiplierNorm_directionalHilbert_le_riesz (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
      (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) ≤
    fourierMultiplierNorm p (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) := by
  apply le_fourierMultiplierNorm_iff.mpr
  intro C hC
  exact (hC.directionalHilbert_of_riesz hp hv).norm_le

/-- The line Hilbert multiplier norm is no larger than the multiplier norm of any odd power of a
unit-direction Riesz symbol on a Euclidean space, for arbitrary complex Banach fibres. -/
theorem fourierMultiplierNorm_hilbert_le_riesz_pow (hp : p ≠ 0) {v : V} (hv : ‖v‖ = 1)
    {k : ℕ} (hk : Odd k) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun ξ : V ↦ rieszSymbol v ξ ^ k • ContinuousLinearMap.id ℂ X) := by
  rw [← fourierMultiplierNorm_comp_inner hp hv]
  apply le_fourierMultiplierNorm_iff.mpr
  intro C hC
  exact (hC.directionalHilbert_of_riesz_pow hp hv hk).norm_le

/-- The line Hilbert multiplier norm is no larger than any unit-direction Riesz multiplier
norm on a Euclidean space, for arbitrary complex Banach fibres. -/
theorem fourierMultiplierNorm_hilbert_le_riesz (hp : p ≠ 0) {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) := by
  simpa using fourierMultiplierNorm_hilbert_le_riesz_pow (X := X) hp hv odd_one

/-- The line Hilbert multiplier norm is no larger than the multiplier norm of any odd power of a
regularized unit-direction Riesz symbol, for every nonnegative regularization. -/
theorem fourierMultiplierNorm_hilbert_le_regularizedRiesz_pow (hp : p ≠ 0) (a : ℝ≥0)
    {v : V} (hv : ‖v‖ = 1) {k : ℕ} (hk : Odd k) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ ^ k • ContinuousLinearMap.id ℂ X) := by
  refine (fourierMultiplierNorm_hilbert_le_riesz_pow hp hv hk).trans ?_
  apply le_fourierMultiplierNorm_iff.mpr
  intro C hC
  exact (hC.riesz_pow_of_regularizedRiesz_pow hp a v k).norm_le

/-- Nonnegative regularization of a unit-direction Riesz symbol cannot lower its multiplier
norm below the line Hilbert norm. -/
theorem fourierMultiplierNorm_hilbert_le_regularizedRiesz (hp : p ≠ 0) (a : ℝ≥0)
    {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X) := by
  simpa using fourierMultiplierNorm_hilbert_le_regularizedRiesz_pow (X := X) hp a hv odd_one

end TauCeti
