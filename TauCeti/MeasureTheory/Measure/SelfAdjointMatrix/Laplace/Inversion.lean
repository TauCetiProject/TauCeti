/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Laplace.Basic
import TauCeti.Analysis.Fourier.AngularInversion

/-!
# Laplace inversion on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`, `d = finrank ℝ 𝕜`, and let `Ω` be the open cone of positive definite matrices
in the real space of self-adjoint `m × m` matrices over `𝕜`, whose dimension is
`n = m + d m (m - 1) / 2`. For a function `f` and self-adjoint `S`, `T`, the Laplace integral of `f`
at the point `S + iT` is

`𝓛f(S + iT) = ∫_Ω exp (-tr ((S + iT) Y)) f(Y) dY`,

with the coordinate measure `dY` (`TauCeti.SelfAdjointMatrix.coordVolume`); this is
`TauCeti.SelfAdjointMatrix.laplace f` at `TauCeti.SelfAdjointMatrix.tubePoint S T`. If it converges
absolutely (`TauCeti.SelfAdjointMatrix.Damped f S`) and `T ↦ 𝓛f(S + iT)` is integrable, then at
every point `X` of `Ω` where `f` is continuous

`f(X) = 2 ^ (n - m) / (2π) ^ n * ∫ exp (tr ((S + iT) X)) 𝓛f(S + iT) dT`.

The function `T ↦ 𝓛f(S + iT)` is the Fourier integral, for the Frobenius pairing `Re tr (T Y)`, of
`exp (-Re tr (S Y)) f(Y)` extended by zero off `Ω`. The formula is Fourier inversion in angular
frequency for the Frobenius volume. The factor `2 ^ (n - m)` arises because the Frobenius volume is
`2 ^ ((n - m) / 2)` times the coordinate measure, which enters twice. The values of `f` off `Ω` play
no role, and `S` need not be positive definite.

## Main results

* `TauCeti.SelfAdjointMatrix.laplace_inversion`: the inversion formula.

## References

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 1999,
  Definition 1.4.1 and (1.4.3), p. 18.
* C. S. Herz, *Bessel functions of matrix argument*, Ann. of Math. 61 (1955), 474–523, p. 479.
* A. Terras, *Harmonic Analysis on Symmetric Spaces and Applications II*, Springer, 1988,
  Exercise 1.2.2, p. 46 (the real case).

The proof for real matrices in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/MatrixArgument/GammaBeta/LaplaceTransform.lean`, `matrixLaplaceTransform_inversion`,
takes the same route.
-/

public section

noncomputable section

open Complex MeasureTheory Module
open scoped Real RealInnerProductSpace TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The Laplace integral at `S + iT` is the Fourier integral of the damped function, extended by
zero off the cone, for the Frobenius volume, up to the normalization of the coordinate measure. -/
private theorem laplace_tubePoint_eq_smul_integral
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ)
    (S T : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    laplace f (tubePoint S T) =
      (2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4)) : ℝ) •
        ∫ Y, cexp (-(⟪Y, T⟫ * I)) •
          (posCone 𝕜 (Fin m)).indicator (fun Y ↦ (Real.exp (-⟪Y, S⟫) : ℂ) * f Y) Y := by
  rw [laplace_def, coordVolume_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), ← integral_indicator isOpen_posCone.measurableSet]
  congr 2 with Y
  classical
  rw [Set.indicator_apply, Set.indicator_apply, smul_eq_mul, mul_ite, mul_zero]
  congr 1
  have htr : (tubePoint S T * (Y : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace =
    ⟪Y, S⟫ + ⟪Y, T⟫ * I := trace_tubePoint_mul_toComplex S T Y
  rw [htr, neg_add_rev, exp_add, ofReal_exp, ofReal_neg, mul_assoc]

/-- **Laplace inversion on the cone of positive definite matrices.** Let the Laplace integral
`𝓛f(S + iT) = ∫_Ω exp (-tr ((S + iT) Y)) f(Y) dY` converge absolutely, and let `T ↦ 𝓛f(S + iT)` be
integrable. At every positive definite `X` where `f` is continuous,
`f(X) = 2 ^ (n - m) / (2π) ^ n * ∫ exp (tr ((S + iT) X)) 𝓛f(S + iT) dT`, where `d = finrank ℝ 𝕜`,
`n - m = d m (m - 1) / 2`, and `dT`, `dY` are the coordinate measure. -/
theorem laplace_inversion {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    {S X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} (hf : Damped f S)
    (hslice : Integrable (fun T ↦ laplace f (tubePoint S T)) (coordVolume 𝕜 m))
    (hX : X ∈ posCone 𝕜 (Fin m)) (hcont : ContinuousAt f X) :
    f X = ((2 ^ (finrank ℝ 𝕜 * m.choose 2) / (2 * π) ^ (m + finrank ℝ 𝕜 * m.choose 2) : ℝ) : ℂ) *
      ∫ T, cexp (tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace *
        laplace f (tubePoint S T) ∂coordVolume 𝕜 m := by
  set c : ℝ := 2 ^ (-(finrank ℝ 𝕜 * (m : ℝ) * ((m : ℝ) - 1) / 4)) with hc
  have hc0 : 0 < c := by positivity
  set g := (posCone 𝕜 (Fin m)).indicator (fun Y ↦ (Real.exp (-⟪Y, S⟫) : ℂ) * f Y)
  -- Integrability for `coordVolume` is integrability for the Frobenius volume.
  have hvol {h : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ} :
      Integrable h (coordVolume 𝕜 m) ↔ Integrable h := by
    rw [coordVolume_def]
    exact integrable_smul_measure (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top
  have hg : Integrable g :=
    hvol.1 ((integrable_indicator_iff isOpen_posCone.measurableSet).2 ((damped_iff S f).1 hf))
  simp only [laplace_tubePoint_eq_smul_integral] at hslice ⊢
  have hG : Integrable fun T ↦ ∫ Y, cexp (-(⟪Y, T⟫ * I)) • g Y :=
    (integrable_smul_iff hc0.ne' _).1 (hvol.1 hslice)
  have hgX : g =ᶠ[nhds X] fun Y ↦ (Real.exp (-⟪Y, S⟫) : ℂ) * f Y :=
    Filter.eventuallyEq_of_mem (isOpen_posCone.mem_nhds hX) Set.eqOn_indicator
  have hgc : ContinuousAt g X := (ContinuousAt.mul (by fun_prop) hcont).congr hgX.symm
  have hinv := hg.integral_cexp_inner_smul_integral_cexp_neg_inner hG hgc
  rw [finrank_selfAdjointMatrix, hgX.eq_of_nhds, inv_smul_eq_iff₀ (by positivity)] at hinv
  -- The outer integral is `c ^ 2 exp ⟪X, S⟫` times the integral in `hinv`.
  have hint : ∫ T, cexp (tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace *
      (c • ∫ Y, cexp (-(⟪Y, T⟫ * I)) • g Y) ∂coordVolume 𝕜 m =
      (c : ℂ) ^ 2 * cexp ⟪X, S⟫ *
        ∫ T, cexp (⟪X, T⟫ * I) • ∫ Y, cexp (-(⟪Y, T⟫ * I)) • g Y := by
    rw [coordVolume_def, integral_smul_measure, ENNReal.toReal_ofReal hc0.le, real_smul,
      ← integral_const_mul, ← integral_const_mul]
    congr 1 with T
    have htr : (tubePoint S T * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace =
      ⟪X, S⟫ + ⟪X, T⟫ * I := trace_tubePoint_mul_toComplex S T X
    rw [htr, exp_add, real_smul, smul_eq_mul]
    ring
  have hc2 : c ^ 2 * 2 ^ (finrank ℝ 𝕜 * m.choose 2) = 1 := by
    rw [hc, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
      Nat.cast_mul, Nat.cast_choose_two, Nat.cast_ofNat]
    convert Real.rpow_zero 2 using 2
    ring
  have hexp : cexp ⟪X, S⟫ * Real.exp (-⟪X, S⟫) = 1 := by
    rw [ofReal_exp, ← exp_add, ofReal_neg, add_neg_cancel, exp_zero]
  have hπ : ((2 * π) ^ (m + finrank ℝ 𝕜 * m.choose 2) : ℂ) ≠ 0 := by positivity
  rw [hint, hinv, real_smul]
  have hc2' := congrArg ((↑) : ℝ → ℂ) hc2
  push_cast at hc2' hexp ⊢
  field_simp
  linear_combination (-f X) * hexp - f X * cexp ⟪X, S⟫ * cexp (-⟪X, S⟫) * hc2'

end TauCeti.SelfAdjointMatrix
