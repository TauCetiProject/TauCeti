/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Regularized
public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regularizing Riesz symbols by an extra frequency

The Riesz symbol in direction `(v, 0)` on the Euclidean product `V × ℝ`, evaluated at
`(ξ, sqrt(a) + ε s)`, converges to the regularized symbol on `V` as `ε` tends to zero.
The limit is independent of the last frequency. Invertible affine changes of frequency
and lower semicontinuity therefore transfer a homogeneous Riesz multiplier bound to the
lifted regularized symbol with the same constant. This is the dimension-lifting step in
the comparison of homogeneous and regularized Riesz transforms.

The results concern full-core multipliers on arbitrary complex Banach fibres. No UMD
or reflexivity hypothesis is needed, and the zero regularization parameter is included.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (the dimension-lifting argument for regularized Riesz transforms).
-/

public noncomputable section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A homogeneous Riesz bound in one higher dimension passes, with the same constant,
to the regularized symbol lifted independently of the last frequency. This holds at every
nonzero exponent, including infinity. -/
theorem FourierMultiplierBound.regularizedRiesz_prod_fst_of_riesz (hp : p ≠ 0)
    (a : ℝ≥0) (v : V)
    (h : FourierMultiplierBound p
      (fun z : WithLp 2 (V × ℝ) ↦ rieszSymbol (WithLp.toLp 2 (v, (0 : ℝ))) z •
        ContinuousLinearMap.id ℂ X) C) :
    FourierMultiplierBound p
      (fun z : WithLp 2 (V × ℝ) ↦ NNReal.regularizedRieszSymbol a v z.fst •
        ContinuousLinearMap.id ℂ X) C := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ
  let A (n : ℕ) : WithLp 2 (V × ℝ) ≃L[ℝ] WithLp 2 (V × ℝ) :=
    e.trans (((ContinuousLinearEquiv.refl ℝ V).prodCongr
      (ContinuousLinearEquiv.smulLeft
        (Units.mk0 (1 / ((n : ℝ) + 1)) (by positivity)))).trans e.symm)
  have he (n : ℕ) (z : WithLp 2 (V × ℝ)) :
      A n z + WithLp.toLp 2 (0, Real.sqrt (a : ℝ)) =
        WithLp.toLp 2 (z.fst, Real.sqrt (a : ℝ) + (1 / ((n : ℝ) + 1)) * z.snd) := by
    simp [A, e, Units.smul_def, ← WithLp.toLp_add, add_comm]
  apply FourierMultiplierBound.of_ae_tendsto hp
    (M := fun n z ↦ rieszSymbol (WithLp.toLp 2 (v, (0 : ℝ)))
      (A n z + WithLp.toLp 2 (0, Real.sqrt (a : ℝ))) • ContinuousLinearMap.id ℂ X)
  · intro n
    exact ((measurable_rieszSymbol _).comp
      ((A n).continuous.measurable.add measurable_const)).aestronglyMeasurable.smul
        aestronglyMeasurable_const
  · intro n
    exact h.comp_affine (A n) _
  · filter_upwards with z x
    simpa only [he, Function.comp_def, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply] using
      (((NNReal.tendsto_rieszSymbol_prod_sqrt_add_mul a v z.fst z.snd).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const x)

/-- The lifted regularized Riesz multiplier norm is bounded by the homogeneous norm in
one higher dimension. Both norms may be infinite. -/
theorem fourierMultiplierNorm_regularizedRiesz_prod_fst_le_riesz
    (hp : p ≠ 0) (a : ℝ≥0) (v : V) :
    fourierMultiplierNorm p
      (fun z : WithLp 2 (V × ℝ) ↦ NNReal.regularizedRieszSymbol a v z.fst •
        ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun z : WithLp 2 (V × ℝ) ↦ rieszSymbol (WithLp.toLp 2 (v, (0 : ℝ))) z •
          ContinuousLinearMap.id ℂ X) := by
  apply le_fourierMultiplierNorm_iff.mpr
  intro C hC
  exact (hC.regularizedRiesz_prod_fst_of_riesz hp a v).norm_le

end TauCeti
