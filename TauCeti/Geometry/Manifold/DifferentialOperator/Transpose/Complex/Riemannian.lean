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
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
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

omit [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Differentiation along a vector field does not enlarge the support of a complex-valued
function. -/
private theorem complexify_vectorFieldDerivation_apply_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M}
    (hx : x ∉ tsupport u) : Derivation.complexify (vectorFieldDerivation X) u x = 0 := by
  have hX := (vectorFieldDerivation X).mem_differentialOperators_one
  have h (f : C^∞⟮I, M; ℝ⟯) (hf : tsupport f ⊆ tsupport u) : vectorFieldDerivation X f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hf (tsupport_differentialOperators_apply_subset hX f h))
  have hre : tsupport u.re ⊆ tsupport u :=
    closure_mono fun y (hy : u.re y ≠ 0) (h : u y = 0) ↦ hy (by simp [h])
  have him : tsupport u.im ⊆ tsupport u :=
    closure_mono fun y (hy : u.im y ≠ 0) (h : u y = 0) ↦ hy (by simp [h])
  simp [h _ hre, h _ him]

omit [I.Boundaryless] [T2Space M] in
/-- The pairings of complex-valued smooth functions, one of which has compact support, are
integrable for the Riemannian volume. -/
private theorem integrable_inner {f g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) (riemannianVolume I M) := by
  refine (f.contMDiff.continuous.inner g.contMDiff.continuous).integrable_of_hasCompactSupport ?_
  rcases hfg with hf | hg
  · exact hf.mono' fun x hx ↦ subset_tsupport _ fun h ↦ hx (by simp [h])
  · exact hg.mono' fun x hx ↦ subset_tsupport _ fun h ↦ hx (by simp [h])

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
      apply Complex.ext <;> simp <;> ring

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
  -- Move `a` and `c` to the right as `conj a` and `conj c`.
  have hδ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : HasCompactSupport f) : HasCompactSupport (δ f) :=
    hf.mono' fun x hx ↦ by_contra fun h ↦ hx (complexify_vectorFieldDerivation_apply_eq_zero X h)
  have hw : HasCompactSupport v → HasCompactSupport w := fun hv ↦
    hv.mono' fun x hx ↦ subset_tsupport _ fun h ↦ hx (by simp [w, h])
  have huw : HasCompactSupport u ∨ HasCompactSupport w := huv.imp_right hw
  have hcv : HasCompactSupport u ∨ HasCompactSupport (ContMDiffMap.conj c * v) :=
    huv.imp_right fun hv ↦ hv.mono' fun x hx ↦ subset_tsupport _ fun h ↦ hx (by simp [h])
  have h1 : (fun x ↦ ⟪a x * δ u x + c x * u x, v x⟫_ℂ) =
      fun x ↦ ⟪δ u x, w x⟫_ℂ + ⟪u x, (ContMDiffMap.conj c * v) x⟫_ℂ := by
    ext x
    simp [w, RCLike.inner_apply]
    ring
  -- `X (conj a v) = conj a X v + (X conj a) v`, by the Leibniz rule.
  have h2 (x : M) : δ w x + divergence I X x * w x = conj (a x) * δ v x +
      (δ (ContMDiffMap.conj a) x + conj (a x) * divergence I X x) * v x := by
    have := congr($(Derivation.leibniz δ (ContMDiffMap.conj a) v) x)
    simp only [w] at this ⊢
    rw [this]
    simp
    ring
  have hi1 := integrable_inner (huv.imp (hδ u) hw)
  have hi2 := integrable_inner hcv
  have hi3 :
      Integrable (fun x ↦ ⟪u x, δ w x + divergence I X x * w x⟫_ℂ) (riemannianVolume I M) := by
    convert integrable_inner (g := δ w + ContMDiffMap.ofReal (smoothDivergence I M X) * w)
      (huw.imp_right fun hw' ↦ (hδ w hw').add hw'.mul_left) using 3 with x
    simp
  rw [h1, integral_add hi1 hi2, integral_inner_complexify_vectorFieldDerivation X huw,
    ← integral_neg, ← integral_add (by exact hi3.neg) hi2]
  congr 1 with x
  rw [h2 x, ← inner_neg_right, ← inner_add_right]
  congr 1
  simp
  ring

/-! ### The real line -/

section Line

/-- On the real line, the derivative of a complex-valued smooth function along the constant
vector field `∂ₓ` is its derivative. -/
private theorem complexify_vectorFieldDerivation_constVectorFieldSection_one_apply
    (u : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯) (x : ℝ) :
    Derivation.complexify (vectorFieldDerivation (constVectorFieldSection ∞ (1 : ℝ))) u x =
      deriv u x := by
  have hre := (u.re.contMDiff.contDiff.differentiable (by simp) x).hasDerivAt
  have him := (u.im.contMDiff.contDiff.differentiable (by simp) x).hasDerivAt
  have hu : HasDerivAt u (deriv u.re x + Complex.I * deriv u.im x) x := by
    convert hre.ofReal_comp.add (him.ofReal_comp.const_mul Complex.I) using 1
    ext y
    apply Complex.ext <;> simp
  rw [hu.deriv]
  simp

/-- The constant vector field `∂ₓ` on the real line has divergence `0`. -/
private theorem divergence_constVectorFieldSection_one (x : ℝ) :
    divergence 𝓘(ℝ) (constVectorFieldSection ∞ (1 : ℝ)) x = 0 := by
  have hX : (constVectorFieldSection ∞ (1 : ℝ) : ∀ y : ℝ, TangentSpace 𝓘(ℝ) y) =
      fun _ ↦ (1 : ℝ) :=
    -- Each tangent space of `ℝ` is `ℝ` itself, so the value `1` of the field is the real `1`.
    funext fun y ↦ by simp [NormedSpace.fromTangentSpace_symm_apply]; rfl
  rw [hX, divergence_eq_trace_fderiv_model_space (differentiableAt_const (1 : ℝ))]
  simp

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
  simp only [riemannianVolume_eq_volume, divergence_constVectorFieldSection_one,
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
