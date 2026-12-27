/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Complex
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Multiplication by a smooth function on the complex Sobolev space `W^{1,2}(Ω; ℂ)`

Let `ψ` be a smooth real function which, together with its gradient, is bounded by `M` on an open
subset `Ω` of a finite-dimensional real inner product space. Multiplication by `ψ` is a continuous
complex-linear operator `TauCeti.ComplexW12.contDiffSMulL` on `W^{1,2}(Ω; ℂ)`, of norm at most
`2 M`: the complexification of the operator `TauCeti.W1p.contDiffSMulL` on the real space. The
value of the product is `ψ` times the value of `u` and, on an open subset of `ℝ^ι`, its weak
gradient is `ψ ∇u + u ∇ψ`, both almost everywhere on `Ω`.

## Main declarations

* `TauCeti.ComplexW12.contDiffSMulL`: multiplication by `ψ` on `W^{1,2}(Ω; ℂ)`.
* `TauCeti.ComplexW12.ofLp_contDiffSMulL_re`, `TauCeti.ComplexW12.ofLp_contDiffSMulL_im`: it acts
  on the real and the imaginary part of `u` by `TauCeti.W1p.contDiffSMul`.
* `TauCeti.ComplexW12.norm_contDiffSMulL_le`: its norm is at most `2 M`.
* `TauCeti.ComplexW12.value_contDiffSMulL_ae`: the value of the product is `ψ` times the value
  of `u`.
* `TauCeti.ComplexW12.gradient_contDiffSMulL_ae`: the Leibniz rule.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Gradient

namespace TauCeti.ComplexW12

section General

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {ψ : E → ℝ} {M : ℝ}

/-- **Multiplication by a smooth function on `W^{1,2}(Ω; ℂ)`**, as a continuous complex-linear
operator, for a smooth real function `ψ` with `|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on `Ω`. -/
def contDiffSMulL (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    ComplexW12 μ Ω →L[ℂ] ComplexW12 μ Ω :=
  (W1p.contDiffSMulL ψ hψ hM hψM hgradM).complexifyL2

/-- The real part of the product of `u ∈ W^{1,2}(Ω; ℂ)` with a smooth real function `ψ` with
`|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on `Ω` is the product of `ψ` with the real part of `u`. -/
@[simp]
theorem ofLp_contDiffSMulL_re (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : ComplexW12 μ Ω) :
    (contDiffSMulL ψ hψ hM hψM hgradM u).ofLp.re =
      W1p.contDiffSMul ψ hψ hM hψM hgradM u.ofLp.re := by
  simp only [contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, W1p.contDiffSMulL_apply]

/-- The imaginary part of the product of `u ∈ W^{1,2}(Ω; ℂ)` with a smooth real function `ψ` with
`|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on `Ω` is the product of `ψ` with the imaginary part of `u`. -/
@[simp]
theorem ofLp_contDiffSMulL_im (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : ComplexW12 μ Ω) :
    (contDiffSMulL ψ hψ hM hψM hgradM u).ofLp.im =
      W1p.contDiffSMul ψ hψ hM hψM hgradM u.ofLp.im := by
  simp only [contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, W1p.contDiffSMulL_apply]

/-- Multiplication by a smooth real function `ψ` with `|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on `Ω` has norm at
most `2 M` on `W^{1,2}(Ω; ℂ)`. -/
theorem norm_contDiffSMulL_le (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    ‖contDiffSMulL (μ := μ) ψ hψ hM hψM hgradM‖ ≤ 2 * M :=
  (ContinuousLinearMap.norm_complexifyL2 _).trans_le
    (W1p.norm_contDiffSMulL_le hψ hM hψM hgradM)

/-- The value of the product of `u ∈ W^{1,2}(Ω; ℂ)` with a smooth real function `ψ` with `|ψ| ≤ M`
and `‖∇ψ‖ ≤ M` on `Ω` is `ψ` times the value of `u`, almost everywhere on `Ω`. -/
theorem value_contDiffSMulL_ae (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      value (contDiffSMulL ψ hψ hM hψM hgradM u) x = (ψ x : ℂ) * value u x := by
  filter_upwards [value_apply_ae u, value_apply_ae (contDiffSMulL ψ hψ hM hψM hgradM u),
    W1p.value_contDiffSMul_ae hψ hM hψM hgradM u.ofLp.re,
    W1p.value_contDiffSMul_ae hψ hM hψM hgradM u.ofLp.im] with x hu hψu hre him
  simp only [ofLp_contDiffSMulL_re, ofLp_contDiffSMulL_im, hre, him] at hψu
  simp only [hψu, hu, smul_eq_mul, Complex.ofReal_mul]
  ring

end General

section Euclidean

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {ψ : EuclideanSpace ℝ ι → ℝ} {M : ℝ}

/-- **The Leibniz rule in `W^{1,2}(Ω; ℂ)`**: for an open subset `Ω` of `ℝ^ι` and a smooth real
function `ψ` with `|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on `Ω`, the weak gradient of `ψ u` is `ψ ∇u + u ∇ψ`
almost everywhere on `Ω`. -/
theorem gradient_contDiffSMulL_ae (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient (contDiffSMulL ψ hψ hM hψM hgradM u) x =
        (ψ x : ℂ) • gradient u x + value u x • EuclideanSpace.ofRealCLM (∇ ψ x) := by
  filter_upwards [value_apply_ae u, gradient_apply_ae u,
    gradient_apply_ae (contDiffSMulL ψ hψ hM hψM hgradM u),
    W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM u.ofLp.re,
    W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM u.ofLp.im] with x hu hgu hψu hre him
  simp only [ofLp_contDiffSMulL_re, ofLp_contDiffSMulL_im, hre, him] at hψu
  rw [hψu, hgu, hu]
  ext i
  apply Complex.ext <;> simp

end Euclidean

end TauCeti.ComplexW12
