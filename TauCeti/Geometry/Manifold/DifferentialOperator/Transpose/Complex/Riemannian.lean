/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Complex.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Riemannian
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Formal adjoints of complex first-order operators for the Riemannian volume

On a Riemannian manifold `M` without boundary, with Riemannian volume `dV`, write `X u` for the
derivative of a complex-valued smooth function `u` along a smooth vector field `X`, the
complexification of the real derivation (`Derivation.complexify`). This file computes the formal
adjoint, for the Hermitian pairing `∫ ⟪u, v⟫_ℂ dV = ∫ conj u * v dV`, of the general first-order
operator `P = a X + c` with complex-valued smooth coefficients `a` and `c`:

`P* v = -conj a X v + (conj c - X (conj a) - conj a div X) v`

(`TauCeti.integral_inner_mul_complexify_vectorFieldDerivation_add_mul`). The leading coefficient
is conjugated, and the zeroth-order term picks up `-X (conj a) - conj a div X` from moving `X`
across the coefficient `conj a` and from the density. The case `a = 1`, `c = 0` is the integration
by parts `∫ ⟪X u, v⟫_ℂ dV = -∫ ⟪u, X v + (div X) v⟫_ℂ dV`
(`TauCeti.integral_inner_complexify_vectorFieldDerivation`), the complexification of the real
formal transpose `-X - div X` (`LinearMap.isFormalTranspose_vectorFieldDerivation`).

On the real line with `dV = dx` and `X = ∂ₓ`, which has divergence `0`, this reads
`(a ∂ₓ)* = -conj a ∂ₓ - conj a'` (`TauCeti.integral_inner_mul_deriv`). For `a = x` the
zeroth-order term is `-1` (`TauCeti.integral_inner_ofReal_mul_deriv`): merely negating the
leading derivative, as the adjoint of `x ∂ₓ` would be if the coefficient were constant, is wrong.

## Main results

* `TauCeti.integral_inner_complexify_vectorFieldDerivation`: the formal adjoint of `X` on complex
  functions is `-X - div X`.
* `TauCeti.integral_inner_mul_complexify_vectorFieldDerivation_add_mul`: the formal adjoint of
  `a X + c` is `-conj a X + (conj c - X (conj a) - conj a div X)`.
* `TauCeti.integral_inner_mul_deriv`, `TauCeti.integral_inner_ofReal_mul_deriv`: on the
  real line the formal adjoint of `a ∂ₓ` is `-conj a ∂ₓ - conj a'`, and that of `x ∂ₓ` is
  `-x ∂ₓ - 1`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the divergence and the Riemannian density).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.1 (adjoints of differential operators).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti.Manifold ComplexConjugate
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Integration by parts along a vector field, for complex-valued functions.** For complex-valued
smooth functions `u` and `v`, one of which has compact support, and a smooth vector field `X`,
`∫ ⟪X u, v⟫_ℂ dV = -∫ ⟪u, X v + (div X) v⟫_ℂ dV`: the formal adjoint of `X` for the Hermitian
pairing is `-X - div X`. -/
theorem integral_inner_complexify_vectorFieldDerivation
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪Derivation.complexify (vectorFieldDerivation X) u x, v x⟫_ℂ ∂riemannianVolume I M =
      -∫ x, ⟪u x, Derivation.complexify (vectorFieldDerivation X) v x +
        divergence I X x * v x⟫_ℂ ∂riemannianVolume I M := by
  have hX := (vectorFieldDerivation X).mem_differentialOperators_one
  have hm := differentialOperators_le_succ 0
    (LinearMap.mulLeft_mem_differentialOperators_zero (R := ℝ) (smoothDivergence I M X))
  have h := (LinearMap.isFormalTranspose_vectorFieldDerivation X).integral_inner_complexifyLinearMap
    (tsupport_differentialOperators_apply_subset hX)
    (tsupport_differentialOperators_apply_subset (sub_mem (neg_mem hX) hm)) huv
  calc _ = ∫ x, ⟪ContMDiffMap.complexifyLinearMap (vectorFieldDerivation X).toLinearMap u x,
          v x⟫_ℂ ∂riemannianVolume I M := by simp
    _ = _ := h
    _ = _ := by
      rw [← integral_neg]
      congr 1 with x
      rw [← inner_neg_right]
      congr 1
      simp only [Complex.ext_iff, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.mulLeft_apply, ContMDiffMap.complexifyLinearMap_apply,
        Derivation.complexify_apply, Derivation.coeFn_coe, ContMDiffMap.coe_sub,
        ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
        Pi.add_apply, Pi.neg_apply, Pi.mul_apply, ContMDiffMap.complex_smul_apply,
        ContMDiffMap.ofReal_apply, smoothDivergence_apply, ContMDiffMap.re_apply,
        ContMDiffMap.im_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> ring

/-- **The formal adjoint of a complex first-order operator.** For complex-valued smooth
coefficients `a` and `c` and a smooth vector field `X`, the formal adjoint of `P = a X + c` for the
Hermitian pairing and the Riemannian volume is `-conj a X + (conj c - X (conj a) - conj a div X)`:
`∫ ⟪P u, v⟫_ℂ dV = ∫ ⟪u, P* v⟫_ℂ dV` whenever `u` or `v` has compact support. -/
theorem integral_inner_mul_complexify_vectorFieldDerivation_add_mul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a c : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪a x * Derivation.complexify (vectorFieldDerivation X) u x + c x * u x, v x⟫_ℂ
        ∂riemannianVolume I M =
      ∫ x, ⟪u x, -(conj (a x) * Derivation.complexify (vectorFieldDerivation X) v x) +
        (conj (c x) - Derivation.complexify (vectorFieldDerivation X) (ContMDiffMap.conj a) x -
          conj (a x) * divergence I X x) * v x⟫_ℂ ∂riemannianVolume I M := by
  set δ := Derivation.complexify (vectorFieldDerivation X)
  set w := ContMDiffMap.conj a * v
  -- Differentiation along `X` does not enlarge supports.
  have hδ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : HasCompactSupport f) : HasCompactSupport (δ f) := by
    have h : δ f = ContMDiffMap.complexifyLinearMap (vectorFieldDerivation X).toLinearMap f := by
      simp [δ]
    rw [h]
    exact hf.mono' ((subset_tsupport _).trans
      (ContMDiffMap.tsupport_complexifyLinearMap_apply_subset
        (tsupport_vectorFieldDerivation_apply_subset X) f))
  -- Move `a` and `c` to the right as `conj a` and `conj c`.
  have hw : HasCompactSupport v → HasCompactSupport w := fun hv ↦ hv.mul_left
  have huw : HasCompactSupport u ∨ HasCompactSupport w := huv.imp_right hw
  have hcv : HasCompactSupport u ∨ HasCompactSupport (ContMDiffMap.conj c * v) :=
    huv.imp_right fun hv ↦ hv.mul_left
  have h1 : (fun x ↦ ⟪a x * δ u x + c x * u x, v x⟫_ℂ) =
      fun x ↦ ⟪δ u x, w x⟫_ℂ + ⟪u x, (ContMDiffMap.conj c * v) x⟫_ℂ := by
    ext x
    simp only [w, RCLike.inner_apply, map_add, map_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.conj_apply, RCLike.star_def]
    ring
  -- `X (conj a v) = conj a X v + (X conj a) v`, by the Leibniz rule.
  have h2 (x : M) : δ w x + divergence I X x * w x = conj (a x) * δ v x +
      (δ (ContMDiffMap.conj a) x + conj (a x) * divergence I X x) * v x := by
    have := congr($(Derivation.leibniz δ (ContMDiffMap.conj a) v) x)
    simp only [w] at this ⊢
    rw [this]
    simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      ContMDiffMap.conj_apply, RCLike.star_def]
    ring
  have hi1 := ContMDiffMap.integrable_inner (μ := riemannianVolume I M) (huv.imp (hδ u) hw)
  have hi2 := ContMDiffMap.integrable_inner (μ := riemannianVolume I M) hcv
  have hi3 :
      Integrable (fun x ↦ ⟪u x, δ w x + divergence I X x * w x⟫_ℂ) (riemannianVolume I M) := by
    convert ContMDiffMap.integrable_inner (μ := riemannianVolume I M)
      (g := δ w + ContMDiffMap.ofReal (smoothDivergence I M X) * w)
      (huw.imp_right fun hw' ↦ (hδ w hw').add hw'.mul_left) using 3 with x
    simp
  rw [h1, integral_add hi1 hi2, integral_inner_complexify_vectorFieldDerivation X huw,
    ← integral_neg, ← integral_add (by exact hi3.neg) hi2]
  congr 1 with x
  rw [h2 x, ← inner_neg_right, ← inner_add_right]
  congr 1
  simp only [neg_add_rev, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.conj_apply,
    RCLike.star_def]
  ring

/-! ### The real line -/

section Line

/-- **The formal adjoint of `a ∂ₓ` on the real line.** For complex-valued smooth functions `a`,
`u` and `v` on `ℝ`, with `u` or `v` compactly supported,
`∫ ⟪a u', v⟫_ℂ dx = ∫ ⟪u, -conj a v' - conj a' v⟫_ℂ dx`: the formal adjoint of `a ∂ₓ` is
`-conj a ∂ₓ - conj a'`. -/
theorem integral_inner_mul_deriv (a : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯)
    {u v : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪a x * deriv u x, v x⟫_ℂ =
      ∫ x, ⟪u x, -(conj (a x) * deriv v x) - conj (deriv a x) * v x⟫_ℂ := by
  have h := integral_inner_mul_complexify_vectorFieldDerivation_add_mul
    (constVectorFieldSection ∞ (1 : ℝ)) a 0 huv
  have hdiv (x : ℝ) : divergence 𝓘(ℝ) (constVectorFieldSection ∞ (1 : ℝ)) x = 0 :=
    divergence_constVectorFieldSection_model_space 1 x
  simp only [riemannianVolume_eq_volume, hdiv,
    complexify_vectorFieldDerivation_constVectorFieldSection_one_apply] at h
  have ha (x : ℝ) : deriv (ContMDiffMap.conj a) x = conj (deriv a x) := by
    rw [show (ContMDiffMap.conj a : ℝ → ℂ) = fun y ↦ star (a y) from
      funext (ContMDiffMap.conj_apply a),
      HasDerivAt.deriv (HasDerivAt.star
        (a.contMDiff.contDiff.differentiable (by simp) x).hasDerivAt), Complex.star_def]
  simpa [ha, sub_eq_add_neg] using h

/-- **The formal adjoint of `x ∂ₓ` on the real line** is `-x ∂ₓ - 1`: for complex-valued smooth
functions `u` and `v` on `ℝ`, one of which has compact support,
`∫ ⟪x u', v⟫_ℂ dx = ∫ ⟪u, -x v' - v⟫_ℂ dx`. The zeroth-order term `-1` comes from differentiating
the coefficient `x`. -/
theorem integral_inner_ofReal_mul_deriv {u v : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯}
    (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x : ℝ, ⟪x * deriv u x, v x⟫_ℂ = ∫ x : ℝ, ⟪u x, -(x * deriv v x) - v x⟫_ℂ := by
  let a : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun x ↦ (x : ℂ), Complex.ofRealCLM.contDiff.contMDiff⟩
  have h := integral_inner_mul_deriv a huv
  have ha (x : ℝ) : a x = x := rfl
  have ha' (x : ℝ) : deriv a x = 1 := ((hasDerivAt_id x).ofReal_comp).deriv
  simpa [ha, ha'] using h

end Line

end TauCeti
