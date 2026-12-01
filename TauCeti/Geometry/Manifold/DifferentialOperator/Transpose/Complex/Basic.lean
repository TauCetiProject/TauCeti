/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.Algebra.Support.Complex

/-!
# Formal adjoints of complexified operators

Let `D` and `D'` be real-linear operators on the real-valued smooth functions on a manifold `M`
with `D'` a formal transpose of `D` for a measure `μ` (`LinearMap.IsFormalTranspose`):
`∫ (D f) g dμ = ∫ f (D' g) dμ` whenever `f` or `g` has compact support. Their complexifications
(`ContMDiffMap.complexifyLinearMap`), which act on complex-valued functions by `D` and `D'` on
real and imaginary parts, are then formally adjoint for the Hermitian pairing
`⟪u, v⟫_ℂ = conj u * v`:

`∫ ⟪D u, v⟫_ℂ dμ = ∫ ⟪u, D' v⟫_ℂ dμ`

whenever `u` or `v` has compact support
(`LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`), provided `D` and `D'` do not
enlarge supports, as differential operators do. Expanding `u = u₁ + i u₂` and `v = v₁ + i v₂`, the
real part of `conj (D u) * v` is `D u₁ v₁ + D u₂ v₂` and its imaginary part is
`D u₁ v₂ - D u₂ v₁`, so the identity follows from four real ones.

This is how formal adjoints for the Hermitian pairing, which the pseudodifferential operators on
the complex-valued functions use, are computed from the real formal transposes of differential
operators.

## Main results

* `LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`: complexifications of formally
  transposed support-preserving operators are formally adjoint for the Hermitian pairing.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {D D' : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- **Complexified formal transposes are formal adjoints.** Let `D'` be a formal transpose of `D`
for `μ`, both not enlarging supports. Then the complexifications of `D` and `D'` are formally
adjoint for the Hermitian pairing: `∫ ⟪D u, v⟫_ℂ dμ = ∫ ⟪u, D' v⟫_ℂ dμ` whenever the complex-valued
smooth function `u` or `v` has compact support. -/
theorem IsFormalTranspose.integral_inner_complexifyLinearMap (h : D.IsFormalTranspose D' μ)
    (hD : ∀ f, tsupport (D f) ⊆ tsupport f) (hD' : ∀ g, tsupport (D' g) ⊆ tsupport g)
    {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪ContMDiffMap.complexifyLinearMap D u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, ContMDiffMap.complexifyLinearMap D' v x⟫_ℂ ∂μ := by
  -- Both products in the real identities are integrable, as one factor has compact support.
  have hint (f g : C^∞⟮I, M; ℝ⟯) (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
      Integrable (fun x ↦ D f x * g x) μ ∧ Integrable (fun x ↦ f x * D' g x) μ := by
    have hc := (D f).contMDiff.continuous.mul g.contMDiff.continuous
    have hc' := f.contMDiff.continuous.mul (D' g).contMDiff.continuous
    rcases hfg with hf | hg
    · exact ⟨hc.integrable_of_hasCompactSupport
          (HasCompactSupport.mul_right (hf.mono' ((subset_tsupport _).trans (hD f)))),
        hc'.integrable_of_hasCompactSupport (HasCompactSupport.mul_right hf)⟩
    · exact ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_left hg),
        hc'.integrable_of_hasCompactSupport
          (HasCompactSupport.mul_left (hg.mono' ((subset_tsupport _).trans (hD' g))))⟩
  -- The real and imaginary parts of a compactly supported function have compact support.
  have hc {w : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hw : HasCompactSupport w) :
      HasCompactSupport w.re ∧ HasCompactSupport w.im := by
    simpa only [← ContMDiffMap.re_apply, ← ContMDiffMap.im_apply] using And.intro hw.re hw.im
  have h₁₁ := huv.imp (hc · |>.1) (hc · |>.1)
  have h₁₂ := huv.imp (hc · |>.1) (hc · |>.2)
  have h₂₁ := huv.imp (hc · |>.2) (hc · |>.1)
  have h₂₂ := huv.imp (hc · |>.2) (hc · |>.2)
  obtain ⟨i₁₁, j₁₁⟩ := hint _ _ h₁₁
  obtain ⟨i₁₂, j₁₂⟩ := hint _ _ h₁₂
  obtain ⟨i₂₁, j₂₁⟩ := hint _ _ h₂₁
  obtain ⟨i₂₂, j₂₂⟩ := hint _ _ h₂₂
  -- Split both pairings into real and imaginary parts.
  obtain ⟨hL, hR⟩ : (fun x ↦ ⟪ContMDiffMap.complexifyLinearMap D u x, v x⟫_ℂ) = (fun x ↦
      ((D u.re x * v.re x + D u.im x * v.im x : ℝ) : ℂ) +
        Complex.I * ((D u.re x * v.im x - D u.im x * v.re x : ℝ) : ℂ)) ∧
      (fun x ↦ ⟪u x, ContMDiffMap.complexifyLinearMap D' v x⟫_ℂ) = fun x ↦
        ((u.re x * D' v.re x + u.im x * D' v.im x : ℝ) : ℂ) +
          Complex.I * ((u.re x * D' v.im x - u.im x * D' v.re x : ℝ) : ℂ) := by
    constructor <;> ext x <;>
      simp only [Complex.ext_iff, ContMDiffMap.complexifyLinearMap_apply, ContMDiffMap.coe_add,
        Pi.add_apply, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
        ContMDiffMap.re_apply, ContMDiffMap.im_apply, RCLike.inner_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      constructor <;> ring
  have iL : Integrable (fun x ↦ D u.re x * v.re x + D u.im x * v.im x) μ := i₁₁.add i₂₂
  have iL' : Integrable (fun x ↦ D u.re x * v.im x - D u.im x * v.re x) μ := i₁₂.sub i₂₁
  have iR : Integrable (fun x ↦ u.re x * D' v.re x + u.im x * D' v.im x) μ := j₁₁.add j₂₂
  have iR' : Integrable (fun x ↦ u.re x * D' v.im x - u.im x * D' v.re x) μ := j₁₂.sub j₂₁
  rw [hL, hR, integral_add iL.ofReal (iL'.ofReal.const_mul _),
    integral_add iR.ofReal (iR'.ofReal.const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal]
  rw [integral_add i₁₁ i₂₂, integral_sub i₁₂ i₂₁, integral_add j₁₁ j₂₂, integral_sub j₁₂ j₂₁,
    h.integral_mul_eq h₁₁, h.integral_mul_eq h₂₂, h.integral_mul_eq h₁₂, h.integral_mul_eq h₂₁]

end LinearMap
