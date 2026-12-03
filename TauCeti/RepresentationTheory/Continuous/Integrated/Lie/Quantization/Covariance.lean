/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Covariance of the quantization map

Let `G` be a Lie group modeled on its Lie algebra `E`, a finite-dimensional real inner-product
space, and let `π` be a representation of `G` on a complex normed space. Conjugating the
quantization `Op(b, χ)` of a symbol `b` by `π g` gives the quantization of the transported symbol
against the transported cutoff:

`π g ∘ Op(b, χ) ∘ π g⁻¹ = Op(g · b, g · χ)`.

Here `g · χ = χ ∘ Ad(g)⁻¹` is the cutoff carried along the adjoint action, and `g · b` is the
coadjoint action on symbols. A functional `ξ = 2πi⟪η, ·⟫` on `E` is sent by the coadjoint action of
`g⁻¹` to `ξ ∘ Ad(g) = 2πi⟪Ad(g)ᵀ η, ·⟫`, so in the coordinate `η` of `ContRepresentation.quantize`
the transported symbol is `b ∘ Ad(g)ᵀ`, with `Ad(g)ᵀ` the adjoint of `Ad(g)` for the inner
product.

The identity is exact, for every cutoff and every `g`; no unimodularity is needed, because the
Jacobian `|det Ad(g)|` of the substitution `y = Ad(g) x` cancels against the determinant produced by
the Fourier transform of `b ∘ Ad(g)ᵀ`. If `χ` is a cutoff in `U` and `Ad(g)` carries its support
into `U'`, then `g · χ` is a cutoff in `U'`
(`TauCeti.IsQuantizationCutoff.comp_continuousLinearEquiv`). When `Ad(g)` is large the transported
cutoff can leave a fixed neighbourhood of `0`, which is why the cutoff has to be moved together
with the symbol.

## Main statements

* `ContRepresentation.quantize_comp_symm_comp_adjointEquiv`: for a linear automorphism `A` of `E`,
  `Op(b ∘ Aᵀ, χ ∘ A⁻¹) v = ∫ x, (χ x * 𝓕 b x) • π (exp (A x)) v`.
* `ContRepresentation.map_quantize_map_inv`: the covariance
  `π g (Op(b, χ) (π g⁻¹ v)) = Op(b ∘ Ad(g)ᵀ, χ ∘ Ad(g)⁻¹) v`.
* `ContRepresentation.map_quantize_comp_smul_map_inv`: the same covariance for the rescaled
  operator `Op_h(b, χ)`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §2.4.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ContRepresentation ℂ G V) (χ : E → ℝ)

/-- **Quantization of a linearly transported symbol**: for a linear automorphism `A` of `E`, the
quantization of `b ∘ Aᵀ` against the cutoff `χ ∘ A⁻¹` integrates `π (exp (A x))` against the
original density `χ 𝓕 b`. Here `Aᵀ` is the adjoint `A.adjointEquiv` of `A`. -/
theorem quantize_comp_symm_comp_adjointEquiv (A : E ≃L[ℝ] E) (b : E → ℂ) (v : V) :
    π.quantize (χ ∘ A.symm) (b ∘ A.adjointEquiv) v =
      ∫ x : E, ((χ x : ℂ) * 𝓕 b x) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (A x)) v := by
  -- Substitute `y = A x`: the Jacobian `|det A|⁻¹` matches the factor in `𝓕 (b ∘ Aᵀ)`.
  have hcv := Measure.integral_comp_linearMap volume (fun y : E ↦
    ((χ (A.symm y) : ℂ) * 𝓕 b (A.symm y)) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) y) v)
    (A : E →ₗ[ℝ] E)
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply] at hcv
  rw [hcv, quantize_def, ← integral_smul]
  congr 1 with y
  rw [ContinuousLinearEquiv.fourier_comp, ContinuousLinearEquiv.adjointEquiv_symm,
    ContinuousLinearEquiv.coe_adjointEquiv, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearEquiv.det_adjointEquiv, star_trivial]
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, mul_smul_comm, smul_assoc]

/-- **Covariance of the quantization** (Nelson–Venkatesh, §2.4): conjugating `Op(b, χ)` by `π g`
gives the quantization of the symbol transported by the coadjoint action against the cutoff
transported by the adjoint action,
`π g (Op(b, χ) (π g⁻¹ v)) = Op(b ∘ Ad(g)ᵀ, χ ∘ Ad(g)⁻¹) v`.
The identity holds for every cutoff and every `g`, with no unimodularity assumption. -/
theorem map_quantize_map_inv (g : G) (b : E → ℂ) (v : V) :
    π g (π.quantize χ b (π g⁻¹ v)) =
      π.quantize (E := E) (χ ∘ (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g).symm)
        (b ∘ ContinuousLinearEquiv.adjointEquiv (E := E) (F := E)
          (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g)) v := by
  -- Name `Ad(g)` as an automorphism of the model space `E`, so that `Ad(g) x` is stated with the
  -- instances of `E` rather than those of the tangent space at the identity.
  let A : E ≃L[ℝ] E := TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g
  have hA (x : E) : (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E)) g x : E) = A x :=
    (TauCeti.Lie.tangentAd_apply g x).trans <|
      (TauCeti.Lie.adjointContinuousLinearMap_apply g x).trans <|
        DFunLike.congr_fun (TauCeti.Lie.adjointContinuousLinearEquiv_coe g).symm x
  have hconj (x : E) : g * mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) x * g⁻¹ =
      mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (A x) :=
    (TauCeti.Lie.conj_mulInvariantExp (I := 𝓘(ℝ, E)) g x).trans
      (congrArg (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)) (hA x))
  -- `π g` is invertible, so it commutes with the Bochner integral without integrability.
  let L : V ≃L[ℂ] V := .ofContinuousLinearMap (π g) (π g⁻¹) (by ext; simp)
    (by ext w; simpa using π.apply_inv_apply (g := g⁻¹) (v := w))
  have hL (w : V) : L w = π g w := by
    rw [ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  refine Eq.trans ?_ (π.quantize_comp_symm_comp_adjointEquiv χ A b v).symm
  rw [quantize_def, ← hL, ← ContinuousLinearEquiv.integral_comp_comm]
  congr 1 with x
  rw [map_smul, hL, ← hconj x, map_mul, map_mul, ← mul_apply_eq_comp, ← mul_apply_eq_comp]

/-- **Covariance of the rescaled quantization**: for every `h`, conjugating
`Op_h(b, χ) = Op(b (h • ·), χ)` by `π g` gives the rescaled quantization of the transported symbol
against the transported cutoff. -/
theorem map_quantize_comp_smul_map_inv (g : G) (b : E → ℂ) (h : ℝ) (v : V) :
    π g (π.quantize χ (fun η ↦ b (h • η)) (π g⁻¹ v)) =
      π.quantize (E := E) (χ ∘ (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g).symm)
        (fun η ↦ (b ∘ ContinuousLinearEquiv.adjointEquiv (E := E) (F := E)
          (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g)) (h • η)) v := by
  rw [map_quantize_map_inv]
  congr 1 with η
  simp only [Function.comp_apply, map_smul]

end ContRepresentation
