/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Laplace.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.Probability.Moments.LaplaceDeterminacy.VectorValued

/-!
# Holomorphy and uniqueness of the Laplace transform on the positive definite cone

Let `𝕜` be `ℝ` or `ℂ`, and let `Ω` be the open cone of positive definite matrices in the real space
of self-adjoint `m × m` matrices over `𝕜`. The Laplace transform of a function `f` on `Ω` at a
complex matrix `Z` (`TauCeti.SelfAdjointMatrix.laplace`) is

`𝓛f(Z) = ∫_Ω exp (-tr (Z X)) f(X) dX`,

with the coordinate measure `dX` (`TauCeti.SelfAdjointMatrix.coordVolume`). This file proves two
properties of functions whose Laplace integral converges absolutely
(`TauCeti.SelfAdjointMatrix.Damped`) at every `S` in `Ω`:

* `𝓛f` is holomorphic on the tube `{S + iT : S ∈ Ω}`, in linear coordinates: for self-adjoint
  matrices `b₁, …, b_N`, the function `w ↦ 𝓛f(∑ₖ wₖ bₖ)` of `w ∈ ℂ^N` is analytic where
  `∑ₖ (Re wₖ) bₖ` is positive definite. When the `bₖ` are a real basis, this is the whole tube;
* `f` is determined almost everywhere on `Ω` by the values of `𝓛f` on `Ω`. For this it is enough
  that the integrals converge absolutely and agree near one self-adjoint matrix, which need not be
  positive definite.

For the holomorphy, near a point with real part `S₀` the integrand is dominated by its absolute
value at `S₀ / 2`, since `tr (P X) ≥ 0` for positive semidefinite `P` and `X`. The uniqueness is
that of the Laplace transform on a real inner product space, for the Frobenius inner product
`Re tr (S X)`.

## Main results

* `TauCeti.SelfAdjointMatrix.analyticOnNhd_laplace`: holomorphy of the transform.
* `TauCeti.SelfAdjointMatrix.ae_eq_of_eventually_laplace_eq`: uniqueness from the values near one
  self-adjoint matrix.
* `TauCeti.SelfAdjointMatrix.ae_eq_of_laplace_eq`: uniqueness from the values on the cone.

## References

* C. S. Herz, *Bessel functions of matrix argument*, Ann. of Math. 61 (1955), 474–523, p. 479.
* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 1999,
  Definition 1.4.1, p. 18.

B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/MatrixArgument/GammaBeta/LaplaceTransform.lean`,
`matrixLaplaceTransform_integrableOn_analyticOnNhd`, proves holomorphy for real matrices and
exponentially bounded functions, also by dominated integration.
-/

public section

noncomputable section

open Complex Filter MeasureTheory
open scoped ComplexOrder RealInnerProductSpace TauCeti.SelfAdjointMatrix Topology

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- The trace in the exponent of the Laplace integral at a self-adjoint matrix `S` is the Frobenius
inner product. -/
private theorem trace_toComplex_mul_toComplex_eq_inner
    (S X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ((S : Matrix (Fin m) (Fin m) 𝕜).toComplex * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace =
      (⟪X, S⟫ : ℂ) := by
  have h : (tubePoint S 0 * (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace =
    ⟪X, S⟫ + ⟪X, 0⟫ * I := trace_tubePoint_mul_toComplex S 0 X
  rwa [tubePoint_zero_right, inner_zero_right, ofReal_zero, zero_mul, add_zero] at h

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- A function whose Laplace integral converges absolutely at one self-adjoint matrix is almost
everywhere strongly measurable on the cone. -/
private theorem Damped.aestronglyMeasurable
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} (hf : Damped f S) :
    AEStronglyMeasurable f ((coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))) := by
  refine ((by fun_prop : Continuous fun X ↦ cexp ⟪X, S⟫).aestronglyMeasurable.mul
    ((damped_iff _ _).1 hf).aestronglyMeasurable).congr (.of_forall fun X ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ofReal_exp, ← exp_add, ofReal_neg, add_neg_cancel, exp_zero, one_mul]

/-- **Holomorphy of the Laplace transform on the tube over the positive definite cone.** Let the
Laplace integral of `f` over the cone converge absolutely at every positive definite `S`. For
self-adjoint matrices `b k`, the function `w ↦ 𝓛f(∑ k, w k • b k)` is analytic on the set of the `w`
for which `∑ k, (w k).re • b k` is positive definite. -/
theorem analyticOnNhd_laplace {ι : Type*} [Fintype ι]
    (b : ι → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    (hf : ∀ S ∈ posCone 𝕜 (Fin m), Damped f S) :
    AnalyticOnNhd ℂ
      (fun w : ι → ℂ ↦ laplace f (∑ k, w k • (b k : Matrix (Fin m) (Fin m) 𝕜).toComplex))
      {w | ∑ k, (w k).re • b k ∈ posCone 𝕜 (Fin m)} := by
  set R : (ι → ℂ) → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
    fun w ↦ ∑ k, (w k).re • b k with hR
  have hRc : Continuous R := by fun_prop
  have hopen : IsOpen (posCone 𝕜 (Fin m)) := isOpen_posCone
  have hfm := (hf ⟨1, .one _⟩ ((mem_posCone _).2 Matrix.PosDef.one)).aestronglyMeasurable
  have htr (w : ι → ℂ) (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      ((∑ k, w k • (b k : Matrix (Fin m) (Fin m) 𝕜).toComplex) *
        (X : Matrix (Fin m) (Fin m) 𝕜).toComplex).trace = ∑ k, w k * (⟪X, b k⟫ : ℂ) := by
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_toComplex_mul_toComplex_eq_inner]
  have hnorm (w : ι → ℂ) (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      ‖cexp (-∑ k, w k * (⟪X, b k⟫ : ℂ)) * f X‖ = Real.exp (-⟪X, R w⟫) * ‖f X‖ := by
    rw [norm_mul, norm_exp, neg_re, re_sum, hR, inner_sum]
    simp only [re_mul_ofReal, real_inner_smul_right]
  simp only [laplace_def, htr]
  refine analyticOnNhd_integral_of_dominated (hopen.preimage hRc) (fun w _ ↦ ?_) (fun w hw ↦ ?_)
    (.of_forall fun X ↦ ?_)
  · exact (by fun_prop : Continuous fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      cexp (-∑ k, w k * (⟪X, b k⟫ : ℂ))).aestronglyMeasurable.mul hfm
  · -- Near `w` the integrand is dominated by its absolute value at half the real part `R w`.
    set S₁ := (1 / 2 : ℝ) • R w with hS₁
    have hS₁pos : S₁ ∈ posCone 𝕜 (Fin m) :=
      (mem_posCone _).2 (((mem_posCone _).1 hw).smul one_half_pos)
    have hlt : R w - S₁ ∈ posCone 𝕜 (Fin m) := by
      rwa [show R w - S₁ = S₁ by
        rw [hS₁, sub_eq_iff_eq_add, ← add_smul, add_halves, one_smul]]
    refine ⟨{v | R v - S₁ ∈ posCone 𝕜 (Fin m)},
      (hopen.preimage (hRc.sub continuous_const)).mem_nhds hlt,
      fun X ↦ Real.exp (-⟪X, S₁⟫) * ‖f X‖, ?_, ?_⟩
    · simpa only [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp] using
        ((damped_iff _ _).1 (hf S₁ hS₁pos)).norm
    · filter_upwards [ae_restrict_mem hopen.measurableSet] with X hX v hv
      rw [hnorm]
      gcongr
      have hv' := (mem_posCone _).1 hv
      have h : 0 ≤ ⟪X, R v - S₁⟫ :=
        (hv'.isHermitian.posSemidef_iff_forall_re_trace_mul_nonneg.1 hv'.posSemidef _
          ((mem_posCone X).1 hX).posSemidef).trans_eq
            (selfAdjoint.inner_eq_rclike_re_trace_mul X _).symm
      rw [inner_sub_right] at h
      linarith
  · exact (by fun_prop : Differentiable ℂ fun w : ι → ℂ ↦
      cexp (-∑ k, w k * (⟪X, b k⟫ : ℂ)) * f X).differentiableOn

/-- **Uniqueness of the Laplace transform from its values near one point.** If the Laplace
integrals of `f` and `g` over the positive definite cone converge absolutely and agree at all
self-adjoint `S` near `S₀`, then `f = g` almost everywhere on the cone. The matrix `S₀` need not be
positive definite. -/
theorem ae_eq_of_eventually_laplace_eq
    {f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    {S₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hf : ∀ᶠ S in 𝓝 S₀, Damped f S) (hg : ∀ᶠ S in 𝓝 S₀, Damped g S)
    (h : ∀ᶠ S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) in 𝓝 S₀,
      laplace f (S : Matrix (Fin m) (Fin m) 𝕜).toComplex =
        laplace g (S : Matrix (Fin m) (Fin m) 𝕜).toComplex) :
    f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] g := by
  have hneg : Tendsto (fun S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ -S)
      (𝓝 (-S₀)) (𝓝 S₀) := by
    simpa using (continuous_neg.tendsto (-S₀))
  have hinner (S X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      -⟪X, -S⟫ = ⟪S, X⟫ := by
    rw [inner_neg_right, neg_neg, real_inner_comm]
  refine ae_eq_of_integral_exp_inner_smul_eq (u₀ := -S₀) ?_ ?_ ?_
  · filter_upwards [hneg.eventually hf] with S hS
    simpa only [damped_iff, hinner, IntegrableOn, real_smul] using hS
  · filter_upwards [hneg.eventually hg] with S hS
    simpa only [damped_iff, hinner, IntegrableOn, real_smul] using hS
  · filter_upwards [hneg.eventually h] with S hS
    simpa only [laplace_def, trace_toComplex_mul_toComplex_eq_inner, ← ofReal_neg, hinner,
      real_smul, ofReal_exp] using hS

/-- **Uniqueness of the Laplace transform on the positive definite cone.** If the Laplace integrals
of `f` and `g` over the cone converge absolutely and agree at every positive definite `S`, then
`f = g` almost everywhere on the cone. -/
theorem ae_eq_of_laplace_eq
    {f g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℂ}
    (hf : ∀ S ∈ posCone 𝕜 (Fin m), Damped f S) (hg : ∀ S ∈ posCone 𝕜 (Fin m), Damped g S)
    (h : ∀ S ∈ posCone 𝕜 (Fin m),
      laplace f (S : Matrix (Fin m) (Fin m) 𝕜).toComplex =
        laplace g (S : Matrix (Fin m) (Fin m) 𝕜).toComplex) :
    f =ᵐ[(coordVolume 𝕜 m).restrict (posCone 𝕜 (Fin m))] g := by
  have hone : ∀ᶠ S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) in 𝓝 ⟨1, .one _⟩,
      S ∈ posCone 𝕜 (Fin m) :=
    isOpen_posCone.mem_nhds ((mem_posCone _).2 Matrix.PosDef.one)
  exact ae_eq_of_eventually_laplace_eq (hone.mono hf) (hone.mono hg) (hone.mono h)

end TauCeti.SelfAdjointMatrix
