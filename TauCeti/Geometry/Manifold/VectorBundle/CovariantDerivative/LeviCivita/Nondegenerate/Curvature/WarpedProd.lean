/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
import TauCeti.LinearAlgebra.BilinearForm.Trace.Prod
import TauCeti.LinearAlgebra.Trace.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Curvature of semi-Riemannian warped products

Let `g₁` and `g₂` be nondegenerate metrics of any signature on `M` and `N`, and `f : M → ℝ` a
nowhere vanishing function. The warped product `M ×_f N` carries the metric `g = g₁ + f² g₂`. Write
`R₁`, `R₂` for the curvature tensors of the factors, `Hess f(a, b) = g₁(∇_a grad f, b)` for the
Hessian on the base, `u = (u₁, u₂)` for tangent vectors of the product, and
`R(u, v) w = ∇_u ∇_v w - ∇_v ∇_u w - ∇_[u, v] w`. For horizontal vectors `X`, `Y`, `Z`, tangent to
the base, and vertical vectors `U`, `V`, `W`, tangent to the fibre, the curvature tensor of `g` is

* `R(X, Y) Z = R₁(X, Y) Z`,
* `R(X, V) Y = (Hess f(X, Y) / f) V`,
* `R(X, Y) V = 0` and `R(U, V) X = 0`,
* `R(X, V) W = -f g₂(V, W) ∇_X grad f`,
* `R(U, V) W = R₂(U, V) W - g₁(grad f, grad f) (g₂(V, W) U - g₂(U, W) V)`,

and, with `n = dim N`, the Ricci tensor is

`Ric(u, v) = Ric₁(u₁, v₁) - (n / f) Hess f(u₁, v₁) + Ric₂(u₂, v₂)`
`  - (f Δf + (n - 1) g₁(grad f, grad f)) g₂(u₂, v₂)`,

and the scalar curvature is

`S = S₁ + S₂ / f² - 2n Δf / f - n (n - 1) g₁(grad f, grad f) / f²`.

The connections `D₁`, `D₂` and `cov` are Levi-Civita connections of `g₁`, `g₂` and `g`. Those whose
curvature tensor occurs in a formula are assumed to be of class `C¹`, as the Levi-Civita connections
of `C²` metrics are. The metrics and the warping function are of class `C^k`, with `2 ≤ k` in most
statements.
The Riemannian case, for the metrics of Riemannian bundle instances, is deduced from this file in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd` and the files
below it.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`:

* `tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal`,
  `tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal`,
  `curvatureTensor_warpedProdTangentSpace_horizontal_horizontal_vertical`,
  `curvatureTensor_warpedProdTangentSpace_vertical_vertical_horizontal`,
  `tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical` and
  `tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_vertical`: the formulas in the list.
* `tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace`: the curvature tensor on arbitrary
  vectors.
* `ricciTensor_warpedProdTangentSpace`: the Ricci tensor.
* `scalarCurvature_warpedProdTangentSpace`: the scalar curvature.
* `curvatureTensor_warpedProdTangentSpace_eq_smul_apply_sub`: a sufficient condition for constant
  curvature.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Proposition 42 and Corollary 43.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}
  {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) k f} {hf₀ : ∀ x, f x ≠ 0}
  {D₁ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {D₂ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {cov : CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)}

section Operator

variable {X Y Z : Π x : M, TangentSpace I x} {U V W : Π y : N, TangentSpace J y}

/-- `∇_(X, V) (Y, 0) = (D₁_X Y, (df(Y) / f) V)`. -/
private theorem cov_horizontal
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : k ≠ 0)
    {p : M × N} (hY : MDiffAt (T% Y) p.1) (X : Π x : M, TangentSpace I x)
    (V : Π y : N, TangentSpace J y) :
    tangentSpaceProdEquiv p (cov (prodVectorField Y 0) p (prodVectorField X V p)) =
      (D₁ Y p.1 (X p.1), (mvfderiv I f p.1 (Y p.1) / f p.1) • V p.2) := by
  rw [h.tangentSpaceProdEquiv_cov_warpedProdTangentSpace_prodVectorField (Y₂ := 0) h₁ h₂ hk hY
    (mdifferentiableAt_zeroSection ..), D₂.isCovariantDerivativeOnUniv.zero]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, mul_zero, zero_smul,
    sub_zero, zero_apply, smul_zero, zero_add]

/-- `∇_(X, U) (0, V) = (-f g₂(U, V) grad f, D₂_U V + (df(X) / f) V)`. -/
private theorem cov_vertical
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : k ≠ 0)
    {p : M × N} (hV : MDiffAt (T% V) p.2) (X : Π x : M, TangentSpace I x)
    (U : Π y : N, TangentSpace J y) :
    tangentSpaceProdEquiv p (cov (prodVectorField 0 V) p (prodVectorField X U p)) =
      (-(f p.1 * g₂ p.2 (U p.2) (V p.2)) • g₁.gradient f p.1,
        D₂ V p.2 (U p.2) + (mvfderiv I f p.1 (X p.1) / f p.1) • V p.2) := by
  rw [h.tangentSpaceProdEquiv_cov_warpedProdTangentSpace_prodVectorField (Y₁ := 0) h₁ h₂ hk
    (mdifferentiableAt_zeroSection ..) hV, D₁.isCovariantDerivativeOnUniv.zero]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
    zero_sub, zero_apply, add_zero, neg_smul]

private theorem curvatureOperator_horizontal [ContMDiffCovariantDerivative D₁ 1]
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : k ≠ 0)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M × N) :
    tangentSpaceProdEquiv p (cov.curvatureOperator (prodVectorField X 0) (prodVectorField Y 0)
        (prodVectorField Z 0) p) = (D₁.curvatureOperator X Y Z p.1, 0) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hd {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) (x : M) : MDiffAt (T% W) x :=
    hW.mdifferentiable (by simp) x
  have hinner {W : Π x : M, TangentSpace I x} :
      (fun q ↦ cov (prodVectorField Z 0) q (prodVectorField W 0 q)) =
        prodVectorField (J := J) (N := N) (fun x ↦ D₁ Z x (W x)) 0 := funext fun q ↦ by
    apply (tangentSpaceProdEquiv q).injective
    rw [cov_horizontal h h₁ h₂ hk (hd hZ q.1), tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.zero_apply, smul_zero]
  have hbracket : mlieBracket (I.prod J) (prodVectorField X 0) (prodVectorField Y 0) p =
      prodVectorField (J := J) (N := N) (mlieBracket I X Y) 0 p := by
    rw [mlieBracket_prodVectorField (X₂ := 0) (Y₂ := 0) (hd hX p.1) (hd hY p.1)
      (mdifferentiableAt_zeroSection ..) (mdifferentiableAt_zeroSection ..), mlieBracket_zero_left]
  rw [curvatureOperator_apply, hinner, hinner, hbracket, map_sub, map_sub,
    cov_horizontal h h₁ h₂ hk
      (D₁.mdifferentiable_apply (hY.of_le (by simp)) (hZ.of_le (by simp)) p.1),
    cov_horizontal h h₁ h₂ hk
      (D₁.mdifferentiable_apply (hX.of_le (by simp)) (hZ.of_le (by simp)) p.1),
    cov_horizontal h h₁ h₂ hk (hd hZ p.1)]
  simp only [Pi.zero_apply, smul_zero, curvatureOperator_apply, Prod.mk_sub_mk, sub_self]

private theorem curvatureOperator_mixed [ContMDiffCovariantDerivative D₁ 1]
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hV : CMDiff ∞ (T% V)) (p : M × N) :
    tangentSpaceProdEquiv p (cov.curvatureOperator (prodVectorField X 0) (prodVectorField 0 V)
        (prodVectorField Y 0) p) =
      (0, (g₁ p.1 (D₁ (g₁.gradient f) p.1 (X p.1)) (Y p.1) / f p.1) • V p.2) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hk₀ : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hd {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) (x : M) : MDiffAt (T% W) x :=
    hW.mdifferentiable (by simp) x
  have hdV (y : N) : MDiffAt (T% V) y := hV.mdifferentiable (by simp) y
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f p.1 := hf.contMDiffAt.of_le hk
  have hfd : MDiffAt f p.1 := hf2.mdifferentiableAt two_ne_zero
  have hdY : MDiffAt (fun x ↦ mvfderiv I f x (Y x)) p.1 :=
    mdifferentiableAt_mvfderiv_apply hf2 le_rfl (hd hY p.1)
  let a : M → ℝ := fun x ↦ mvfderiv I f x (Y x) / f x
  have ha : MDiffAt a p.1 := hdY.div hfd (hf₀ p.1)
  -- `∇_V Y = (Y f / f) V` and `∇_X Y = D₁_X Y`.
  have hVY : (fun q ↦ cov (prodVectorField Y 0) q (prodVectorField 0 V q)) =
      (a ∘ (Prod.fst : M × N → M)) • prodVectorField (I := I) (M := M) 0 V := funext fun q ↦ by
    apply (tangentSpaceProdEquiv q).injective
    rw [cov_horizontal h h₁ h₂ hk₀ (hd hY q.1), Pi.smul_apply', map_smul,
      tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.zero_apply, map_zero, Prod.smul_mk, smul_zero, Function.comp_apply, a]
  have hXY : (fun q ↦ cov (prodVectorField Y 0) q (prodVectorField X 0 q)) =
      prodVectorField (J := J) (N := N) (fun x ↦ D₁ Y x (X x)) 0 := funext fun q ↦ by
    apply (tangentSpaceProdEquiv q).injective
    rw [cov_horizontal h h₁ h₂ hk₀ (hd hY q.1), tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.zero_apply, smul_zero]
  rw [curvatureOperator_apply, hVY, hXY,
    mlieBracket_prodVectorField_horizontal_vertical (hd hX p.1) (hdV p.2), map_zero, sub_zero,
    cov.isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_prodVectorField (X := 0) (mdifferentiableAt_zeroSection ..) (hdV p.2))
      (ha.comp p mdifferentiableAt_fst)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    mvfderiv_comp_fst_apply, prodVectorField_fst, Function.comp_apply, map_add, map_sub,
    map_smul]
  rw [cov_vertical h h₁ h₂ hk₀ (hdV p.2),
    cov_horizontal h h₁ h₂ hk₀
      (D₁.mdifferentiable_apply (hX.of_le (by simp)) (hY.of_le (by simp)) p.1),
    tangentSpaceProdEquiv_prodVectorField,
    h₁.isMetricCompatible.apply_gradient_eq_mvfderiv_sub (one_le_two.trans hk) hf2 (hd hY p.1)]
  -- The derivative of `Y f / f` along `X`.
  have hda : mvfderiv I a p.1 (X p.1) = _ := mvfderiv_fun_div_apply hdY hfd (hf₀ p.1) (X p.1)
  rw [hda]
  have hf' := hf₀ p.1
  simp only [Pi.zero_apply, map_zero, zero_apply, mul_zero, neg_zero, zero_smul, smul_zero,
    zero_add, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, sub_zero, ← add_smul,
    ← sub_smul, smul_smul, add_zero, a]
  congr 2
  field_simp
  ring

/-- `∇_U` of the field `(0, Z) - f b (grad f, 0)`, for a function `b` on the fibre. -/
private theorem cov_vertical_sub
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    {p : M × N} {b : N → ℝ} (hV : MDiffAt (T% V) p.2) (hb : MDiffAt b p.2)
    (U : Π y : N, TangentSpace J y) :
    tangentSpaceProdEquiv p (cov (prodVectorField 0 V -
        (fun q : M × N ↦ f q.1 * b q.2) • prodVectorField (g₁.gradient f) 0) p
          (prodVectorField 0 U p)) =
      (-(f p.1 * (g₂ p.2 (U p.2) (V p.2) + mvfderiv J b p.2 (U p.2))) • g₁.gradient f p.1,
        D₂ V p.2 (U p.2) -
          (g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) * b p.2) • U p.2) := by
  have hk₀ : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f p.1 := hf.contMDiffAt.of_le hk
  have hgrad := g₁.mdifferentiableAt_gradient (one_le_two.trans hk) hf2
  have hz := mdifferentiableAt_prodVectorField (I := I) (X := 0)
    (mdifferentiableAt_zeroSection ..) hV
  have hg := mdifferentiableAt_prodVectorField (J := J) (Y := 0) hgrad
    (mdifferentiableAt_zeroSection ..)
  have hf' : MDifferentiableAt (I.prod J) 𝓘(ℝ) (f ∘ (Prod.fst : M × N → M)) p :=
    (hf2.mdifferentiableAt two_ne_zero).comp p mdifferentiableAt_fst
  have hb' : MDifferentiableAt (I.prod J) 𝓘(ℝ) (b ∘ (Prod.snd : M × N → N)) p :=
    hb.comp p mdifferentiableAt_snd
  have hfb : MDifferentiableAt (I.prod J) 𝓘(ℝ) (fun q : M × N ↦ f q.1 * b q.2) p := hf'.mul hb'
  have hdb : mvfderiv (I.prod J) (fun q : M × N ↦ f q.1 * b q.2) p (prodVectorField 0 U p) =
      f p.1 * mvfderiv J b p.2 (U p.2) := by
    have hmul : (fun q : M × N ↦ f q.1 * b q.2) = (f ∘ Prod.fst) * (b ∘ Prod.snd) := by
      ext q
      rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply]
    rw [hmul, mvfderiv_mul hf' hb']
    simp only [add_apply, smul_apply, mvfderiv_comp_fst_apply, mvfderiv_comp_snd_apply,
      prodVectorField_fst, prodVectorField_snd, Pi.zero_apply, map_zero, mul_zero, add_zero,
      Function.comp_apply, smul_eq_mul]
  -- Differentiate the vertical field and its horizontal gradient correction separately.
  rw [cov.isCovariantDerivativeOnUniv.sub hz (hfb.smul_section hg),
    cov.isCovariantDerivativeOnUniv.leibniz hg hfb]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sub,
    map_add, map_smul]
  rw [hdb, cov_vertical h h₁ h₂ hk₀ hV, cov_horizontal h h₁ h₂ hk₀ hgrad,
    tangentSpaceProdEquiv_prodVectorField, apply_gradient_left]
  have hfp := hf₀ p.1
  simp only [Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk, zero_add, smul_smul]
  refine Prod.ext (by module) ?_
  dsimp only
  congr 2
  field_simp

private theorem curvatureOperator_vertical [ContMDiffCovariantDerivative D₂ 1]
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (p : M × N) :
    tangentSpaceProdEquiv p (cov.curvatureOperator (prodVectorField 0 U) (prodVectorField 0 V)
        (prodVectorField 0 W) p) =
      (0, D₂.curvatureOperator U V W p.2 -
        g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) •
          (g₂ p.2 (V p.2) (W p.2) • U p.2 - g₂ p.2 (U p.2) (W p.2) • V p.2)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hk₀ : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hd {Z : Π y : N, TangentSpace J y} (hZ : CMDiff ∞ (T% Z)) (y : N) : MDiffAt (T% Z) y :=
    hZ.mdifferentiable (by simp) y
  have hinner {Z : Π y : N, TangentSpace J y} :
      (fun q ↦ cov (prodVectorField 0 W) q (prodVectorField 0 Z q)) =
        prodVectorField (I := I) (M := M) 0 (fun y ↦ D₂ W y (Z y)) -
          (fun q : M × N ↦ f q.1 * g₂ q.2 (Z q.2) (W q.2)) • prodVectorField (g₁.gradient f) 0 :=
    funext fun q ↦ by
      apply (tangentSpaceProdEquiv q).injective
      rw [cov_vertical h h₁ h₂ hk₀ (hd hW q.2), Pi.sub_apply, Pi.smul_apply', map_sub, map_smul,
        tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
      simp only [Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero, Prod.smul_mk, smul_zero,
        Prod.mk_sub_mk, zero_sub, sub_zero, neg_smul]
  -- Metric compatibility and torsion-freeness cancel the horizontal curvature component.
  have hUW := h₂.isMetricCompatible.mvfderiv_eq (hd hV p.2) (hd hW p.2) (U p.2)
  have hVW := h₂.isMetricCompatible.mvfderiv_eq (hd hU p.2) (hd hW p.2) (V p.2)
  have ht := (torsion_eq_zero_iff D₂).1 h₂.torsion (hd hU p.2) (hd hV p.2)
  rw [curvatureOperator_apply, hinner, hinner,
    mlieBracket_prodVectorField_vertical_vertical (hd hU p.2) (hd hV p.2), map_sub, map_sub,
    cov_vertical_sub h h₁ h₂ hk
      (D₂.mdifferentiable_apply (hV.of_le (by simp)) (hW.of_le (by simp)) p.2)
      (g₂.mdifferentiableAt_apply hk₀ (hd hV p.2) (hd hW p.2)),
    cov_vertical_sub h h₁ h₂ hk
      (D₂.mdifferentiable_apply (hU.of_le (by simp)) (hW.of_le (by simp)) p.2)
      (g₂.mdifferentiableAt_apply hk₀ (hd hU p.2) (hd hW p.2)),
    cov_vertical h h₁ h₂ hk₀ (hd hW p.2)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, hUW, hVW, ← ht, map_sub, sub_apply]
    module
  · simp only [Prod.snd_sub, curvatureOperator_apply, Pi.zero_apply, map_zero, zero_div, zero_smul,
      add_zero]
    module

end Operator

namespace IsLeviCivitaConnection

variable [T2Space M] [T2Space N] [ContMDiffCovariantDerivative D₁ 1]
  [ContMDiffCovariantDerivative D₂ 1] [ContMDiffCovariantDerivative cov 1]

/-- The curvature tensor at the values of smooth product fields is the curvature operator on these
fields. -/
private theorem curvatureTensor_prodVectorField {X Y Z : Π x : M, TangentSpace I x}
    {U V W : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (p : M × N) :
    cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (X p.1, U p.2))
        ((tangentSpaceProdEquiv p).symm (Y p.1, V p.2))
        ((tangentSpaceProdEquiv p).symm (Z p.1, W p.2)) =
      cov.curvatureOperator (prodVectorField X U) (prodVectorField Y V)
        (prodVectorField Z W) p := by
  rw [tangentSpaceProdEquiv_symm_eq_prodVectorField, tangentSpaceProdEquiv_symm_eq_prodVectorField,
    tangentSpaceProdEquiv_symm_eq_prodVectorField,
    cov.curvatureTensor_apply p (contMDiff_prodVectorField hX hU) (contMDiff_prodVectorField hY hV)
      (contMDiff_prodVectorField hZ hW)]

omit [ContMDiffCovariantDerivative D₂ 1] in
/-- **Horizontal curvature of a warped product**: on three horizontal vectors, the curvature of
`g₁ + f² g₂` is the curvature of the base. -/
theorem tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : k ≠ 0)
    (p : M × N) (u v w : TangentSpace I p.1) :
    tangentSpaceProdEquiv p (cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0)) ((tangentSpaceProdEquiv p).symm (w, 0))) =
      (D₁.curvatureTensor p.1 u v w, 0) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have h0 : CMDiff ∞ (T% (0 : Π y : N, TangentSpace J y)) :=
    contMDiff_zeroSection ℝ (TangentSpace J)
  have hp := curvatureTensor_prodVectorField (cov := cov) hX hY hZ h0 h0 h0 p
  simp only [Pi.zero_apply] at hp
  rw [hp, curvatureOperator_horizontal h h₁ h₂ hk hX hY hZ, D₁.curvatureTensor_apply _ hX hY hZ]

omit [ContMDiffCovariantDerivative D₂ 1] in
/-- **Mixed curvature of a warped product**: `R(X, V) Y = (Hess f(X, Y) / f) V` for horizontal
vectors `X`, `Y` and a vertical vector `V`, with the Hessian `Hess f(X, Y) = g₁(D₁_X grad f, Y)` of
the base. -/
theorem tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u w : TangentSpace I p.1) (v : TangentSpace J p.2) :
    tangentSpaceProdEquiv p (cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (w, 0))) =
      (0, (g₁ p.1 (D₁ (g₁.gradient f) p.1 u) w / f p.1) • v) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq J F ∞ v
  have h0 : CMDiff ∞ (T% (0 : Π y : N, TangentSpace J y)) :=
    contMDiff_zeroSection ℝ (TangentSpace J)
  have h0' : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  have hp := curvatureTensor_prodVectorField (cov := cov) hX h0' hY h0 hV h0 p
  simp only [Pi.zero_apply] at hp
  rw [hp, curvatureOperator_mixed h h₁ h₂ hk hX hY hV]

omit [ContMDiffCovariantDerivative D₁ 1] in
/-- **Vertical curvature of a warped product**: on three vertical vectors,
`R(U, V) W = R₂(U, V) W - g₁(grad f, grad f) (g₂(V, W) U - g₂(U, W) V)`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_vertical
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v w : TangentSpace J p.2) :
    tangentSpaceProdEquiv p (cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (0, w))) =
      (0, D₂.curvatureTensor p.2 u v w -
        g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) •
          (g₂ p.2 v w • u - g₂ p.2 u w • v)) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq J F ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq J F ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq J F ∞ w
  have h0 : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  have hp := curvatureTensor_prodVectorField (cov := cov) h0 h0 h0 hU hV hW p
  simp only [Pi.zero_apply] at hp
  rw [hp, curvatureOperator_vertical h h₁ h₂ hk hU hV hW, D₂.curvatureTensor_apply _ hU hV hW]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [T2Space N] in
/-- A tangent vector of the warped product is determined by its pairings with the horizontal and
with the vertical vectors. -/
private theorem tangentSpaceProdEquiv_eq_of_forall {p : M × N} {a : TangentSpace (I.prod J) p}
    {b : TangentSpace I p.1 × TangentSpace J p.2}
    (hz : ∀ z, g₁.warpedProdTangentSpace f hf hf₀ g₂ p a ((tangentSpaceProdEquiv p).symm (z, 0)) =
      g₁ p.1 b.1 z)
    (hw : ∀ w, g₁.warpedProdTangentSpace f hf hf₀ g₂ p a ((tangentSpaceProdEquiv p).symm (0, w)) =
      f p.1 ^ 2 * g₂ p.2 b.2 w) :
    tangentSpaceProdEquiv p a = b := by
  simp only [warpedProdTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
    mul_zero, add_zero, zero_add] at hz hw
  refine Prod.ext (sub_eq_zero.mp ((g₁.nondegenerate p.1).1 _ fun z ↦ ?_))
    (sub_eq_zero.mp ((g₂.nondegenerate p.2).1 _ fun w ↦ ?_))
  · rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, hz, sub_self]
  · rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ (pow_ne_zero 2 (hf₀ p.1)) (hw w)

omit [ContMDiffCovariantDerivative D₂ 1] in
/-- The curvature of a warped product on two horizontal vectors annihilates vertical vectors. -/
theorem curvatureTensor_warpedProdTangentSpace_horizontal_horizontal_vertical
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v : TangentSpace I p.1) (w : TangentSpace J p.2) :
    cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0)) ((tangentSpaceProdEquiv p).symm (0, w)) = 0 := by
  -- By the first Bianchi identity this is `Hess f(u, v) / f - Hess f(v, u) / f` times `w`.
  have hB := cov.curvatureTensor_cyclic_eq_zero h.torsion p
    ((tangentSpaceProdEquiv p).symm (u, 0)) ((tangentSpaceProdEquiv p).symm (v, 0))
    ((tangentSpaceProdEquiv p).symm (0, w))
  rw [cov.curvatureTensor_antisymm p ((tangentSpaceProdEquiv p).symm (0, w)),
    LinearMap.neg_apply] at hB
  have hB' := congrArg (tangentSpaceProdEquiv p) hB
  rw [map_add, map_add, map_neg,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
      h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
      h₁ h₂ hk,
    h₁.apply_gradient_comm (one_le_two.trans hk) (hf.contMDiffAt.of_le hk) u v, add_assoc,
    add_neg_cancel, add_zero] at hB'
  exact (tangentSpaceProdEquiv p).injective hB'

/-- The curvature of a warped product on two vertical vectors annihilates horizontal vectors. -/
theorem curvatureTensor_warpedProdTangentSpace_vertical_vertical_horizontal
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v : TangentSpace J p.2) (w : TangentSpace I p.1) :
    cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (0, u))
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (w, 0)) = 0 := by
  apply (tangentSpaceProdEquiv p).injective
  refine (tangentSpaceProdEquiv_eq_of_forall (g₁ := g₁) (g₂ := g₂) (hf := hf) (hf₀ := hf₀)
    (b := 0) (fun z ↦ ?_) fun z ↦ ?_).trans (map_zero _).symm
  · rw [h.isMetricCompatible.apply_curvatureTensor_swap_pairs hk h.torsion,
      h.curvatureTensor_warpedProdTangentSpace_horizontal_horizontal_vertical h₁ h₂ hk]
    simp only [map_zero, zero_apply, Prod.fst_zero]
  · rw [h.isMetricCompatible.apply_curvatureTensor_eq_neg hk, warpedProdTangentSpace_apply,
      h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_vertical h₁ h₂ hk]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_apply, Prod.snd_zero,
      mul_zero, add_zero, neg_zero]

/-- **Mixed curvature of a warped product**: `R(X, V) W = -f g₂(V, W) D₁_X grad f` for a horizontal
vector `X` and vertical vectors `V`, `W`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u : TangentSpace I p.1) (v w : TangentSpace J p.2) :
    tangentSpaceProdEquiv p (cov.curvatureTensor p ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (0, v)) ((tangentSpaceProdEquiv p).symm (0, w))) =
      (-(f p.1 * g₂ p.2 v w) • D₁ (g₁.gradient f) p.1 u, 0) := by
  refine tangentSpaceProdEquiv_eq_of_forall (g₁ := g₁) (g₂ := g₂) (hf := hf) (hf₀ := hf₀)
    (fun z ↦ ?_) fun z ↦ ?_
  · rw [h.isMetricCompatible.apply_curvatureTensor_eq_neg hk, warpedProdTangentSpace_apply,
      h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
        h₁ h₂ hk]
    have hf' := hf₀ p.1
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, map_smul, smul_apply,
      smul_eq_mul, zero_add, g₂.apply_comm p.2 w v]
    field_simp
  · rw [h.isMetricCompatible.apply_curvatureTensor_swap_pairs hk h.torsion,
      h.curvatureTensor_warpedProdTangentSpace_vertical_vertical_horizontal h₁ h₂ hk]
    simp only [map_zero, zero_apply, mul_zero]

/-- **The curvature of a semi-Riemannian warped product** `g₁ + f² g₂`, on arbitrary tangent vectors
`u = (u₁, u₂)`, `v = (v₁, v₂)` and `w = (w₁, w₂)`. With `Hess f(a, b) = g₁(D₁_a grad f, b)`, the
horizontal component of `R(u, v) w` is

`R₁(u₁, v₁) w₁ - f g₂(v₂, w₂) D₁_u₁ grad f + f g₂(u₂, w₂) D₁_v₁ grad f`

and the vertical component is

`R₂(u₂, v₂) w₂ - g₁(grad f, grad f) (g₂(v₂, w₂) u₂ - g₂(u₂, w₂) v₂)`
`  + (Hess f(u₁, w₁) / f) v₂ - (Hess f(v₁, w₁) / f) u₂`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v w : TangentSpace (I.prod J) p) :
    letI e := tangentSpaceProdEquiv (I := I) (J := J) p
    e (cov.curvatureTensor p u v w) =
      (D₁.curvatureTensor p.1 (e u).1 (e v).1 (e w).1 -
          (f p.1 * g₂ p.2 (e v).2 (e w).2) • D₁ (g₁.gradient f) p.1 (e u).1 +
          (f p.1 * g₂ p.2 (e u).2 (e w).2) • D₁ (g₁.gradient f) p.1 (e v).1,
        D₂.curvatureTensor p.2 (e u).2 (e v).2 (e w).2 -
          g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) •
            (g₂ p.2 (e v).2 (e w).2 • (e u).2 - g₂ p.2 (e u).2 (e w).2 • (e v).2) +
          (g₁ p.1 (D₁ (g₁.gradient f) p.1 (e u).1) (e w).1 / f p.1) • (e v).2 -
          (g₁ p.1 (D₁ (g₁.gradient f) p.1 (e v).1) (e w).1 / f p.1) • (e u).2) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  have hsplit (a : TangentSpace (I.prod J) p) : a = e.symm ((e a).1, 0) + e.symm (0, (e a).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, e.symm_apply_apply]
  have hanti (a : TangentSpace J p.2) (b : TangentSpace I p.1) (c : TangentSpace (I.prod J) p) :
      cov.curvatureTensor p (e.symm (0, a)) (e.symm (b, 0)) c =
        -cov.curvatureTensor p (e.symm (b, 0)) (e.symm (0, a)) c := by
    rw [cov.curvatureTensor_antisymm, LinearMap.neg_apply]
  conv_lhs => rw [hsplit u, hsplit v, hsplit w]
  simp only [map_add, LinearMap.add_apply, hanti, map_neg]
  rw [h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal h₁ h₂
      (zero_lt_two.trans_le hk).ne',
    h.curvatureTensor_warpedProdTangentSpace_horizontal_horizontal_vertical h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
      h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_horizontal
      h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical
      h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical
      h₁ h₂ hk,
    h.curvatureTensor_warpedProdTangentSpace_vertical_vertical_horizontal h₁ h₂ hk,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_vertical h₁ h₂ hk, map_zero]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_zero]
    module
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero]
    module

/-- **The Ricci tensor of a semi-Riemannian warped product** `g₁ + f² g₂`, on arbitrary tangent
vectors `u = (u₁, u₂)` and `v = (v₁, v₂)`. With `n = dim N`, `Hess f(a, b) = g₁(D₁_a grad f, b)`
and `Δ f = tr (a ↦ D₁_a grad f)`, it is

`Ric₁(u₁, v₁) - (n / f) Hess f(u₁, v₁) + Ric₂(u₂, v₂)`
`  - (f Δ f + (n - 1) g₁(grad f, grad f)) g₂(u₂, v₂)`. -/
theorem ricciTensor_warpedProdTangentSpace
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    letI e := tangentSpaceProdEquiv (I := I) (J := J) p
    cov.ricciTensor p u v =
      D₁.ricciTensor p.1 (e u).1 (e v).1 -
          Module.finrank ℝ F / f p.1 * g₁ p.1 (D₁ (g₁.gradient f) p.1 (e u).1) (e v).1 +
        D₂.ricciTensor p.2 (e u).2 (e v).2 -
          (f p.1 * g₁.laplacian D₁ f p.1 +
            (Module.finrank ℝ F - 1) * g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1)) *
          g₂ p.2 (e u).2 (e v).2 := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p with he
  have hR := h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace h₁ h₂ hk p
  rw [← he] at hR
  -- The diagonal blocks of `x ↦ R(x, u) v` on the tangent spaces of the base and of the fibre.
  rw [laplacian_def, ricciTensor_apply, LinearMap.trace_eq_add_of_linearEquiv_prod e.toLinearEquiv
    (fA := ((D₁.curvatureTensor p.1).flip (e u).1).flip (e v).1 -
      (f p.1 * g₂ p.2 (e u).2 (e v).2) •
        (D₁ (g₁.gradient f) p.1 : TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1))
    (fC := ((D₂.curvatureTensor p.2).flip (e u).2).flip (e v).2 -
      g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) •
        (g₂ p.2 (e u).2 (e v).2 • LinearMap.id -
          ((g₂ p.2).toBilinForm.flip (e v).2).smulRight (e u).2) -
      (g₁ p.1 (D₁ (g₁.gradient f) p.1 (e u).1) (e v).1 / f p.1) • LinearMap.id)
    (fun x ↦ by simp [hR]) (fun x ↦ by simp [hR]), ricciTensor_apply, ricciTensor_apply]
  simp only [map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    TauCeti.finrank_tangentSpace, smul_eq_mul, LinearMap.BilinForm.flip_apply,
    ContinuousLinearMap.toBilinForm_apply]
  ring

/-- **The scalar curvature of a semi-Riemannian warped product**: with `n = dim N`,
`S = S₁ + S₂ / f² - 2n Δf / f - n (n - 1) g₁(grad f, grad f) / f²`, where `Δf` is the trace of
`v ↦ ∇_v grad f` on the base. -/
theorem scalarCurvature_warpedProdTangentSpace
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    (p : M × N) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).scalarCurvature cov p =
      g₁.scalarCurvature D₁ p.1 + g₂.scalarCurvature D₂ p.2 / f p.1 ^ 2 -
        2 * Module.finrank ℝ F * g₁.laplacian D₁ f p.1 / f p.1 -
        Module.finrank ℝ F * (Module.finrank ℝ F - 1) *
          g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) / f p.1 ^ 2 := by
  let S : TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 := D₁ (g₁.gradient f) p.1
  set e := tangentSpaceProdEquiv (I := I) (J := J) p with he
  have hRic := h.ricciTensor_warpedProdTangentSpace h₁ h₂ hk p
  rw [← he, laplacian_def] at hRic
  -- The diagonal blocks of the Ricci tensor on the tangent spaces of the base and of the fibre.
  rw [laplacian_def, scalarCurvature_def,
    LinearMap.BilinForm.traceOf_eq_add_of_linearEquiv_prod e.toLinearEquiv
    (D₁ := D₁.ricciTensor p.1 -
      (Module.finrank ℝ F / f p.1 : ℝ) • (g₁ p.1).toBilinForm.compLeft S)
    (D₂ := D₂.ricciTensor p.2 -
      (f p.1 * LinearMap.trace ℝ (TangentSpace I p.1) S +
        (Module.finrank ℝ F - 1) * g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1)) •
          (g₂ p.2).toBilinForm)
    _ (g₁.nondegenerate p.1) (g₂.nondegenerate p.2)
    (fun v w ↦ warpedProdTangentSpace_apply g₁ hf hf₀ g₂ p v w) (fun v w ↦ ?_) fun v w ↦ ?_]
  · have hS : (g₁ p.1).toBilinForm.traceOf (g₁.nondegenerate p.1)
        ((g₁ p.1).toBilinForm.compLeft S) = LinearMap.trace ℝ (TangentSpace I p.1) S :=
      LinearMap.BilinForm.traceOf_eq_trace _ _ fun v w ↦
        ((g₁ p.1).toBilinForm.compLeft_apply S v w).symm
    have hf' := hf₀ p.1
    rw [LinearMap.BilinForm.traceOf_sub, LinearMap.BilinForm.traceOf_sub, map_smul, map_smul, hS,
      LinearMap.BilinForm.traceOf_self, TauCeti.finrank_tangentSpace, ← scalarCurvature_def,
      ← scalarCurvature_def]
    simp only [smul_eq_mul, S]
    field_simp
    ring
  · simp [hRic, S]
  · simp [hRic, S]

/-- **Warped products of constant curvature.** At the point `p`, suppose that the base has constant
curvature `κ`, that `∇_v (grad f) = -κ f v` on the base, and that the fibre has constant curvature
`c` with `c - g₁(grad f, grad f) = κ f²`. Then the warped product `g = g₁ + f² g₂` has constant
curvature `κ` at `p`: `R(u, v) w = κ (g(v, w) u - g(u, w) v)`. -/
theorem curvatureTensor_warpedProdTangentSpace_eq_smul_apply_sub
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : 2 ≤ k)
    {p : M × N} {κ c : ℝ}
    (hR₁ : ∀ u v w : TangentSpace I p.1,
      D₁.curvatureTensor p.1 u v w = κ • (g₁ p.1 v w • u - g₁ p.1 u w • v))
    (hf₁ : ∀ v : TangentSpace I p.1, D₁ (g₁.gradient f) p.1 v = (-(κ * f p.1)) • v)
    (hR₂ : ∀ u v w : TangentSpace J p.2,
      D₂.curvatureTensor p.2 u v w = c • (g₂ p.2 v w • u - g₂ p.2 u w • v))
    (hc : c - g₁ p.1 (g₁.gradient f p.1) (g₁.gradient f p.1) = κ * f p.1 ^ 2)
    (u v w : TangentSpace (I.prod J) p) :
    cov.curvatureTensor p u v w =
      κ • (g₁.warpedProdTangentSpace f hf hf₀ g₂ p v w • u -
        g₁.warpedProdTangentSpace f hf hf₀ g₂ p u w • v) := by
  apply (tangentSpaceProdEquiv p).injective
  rw [h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace h₁ h₂ hk]
  simp only [hR₁, hf₁, hR₂, map_smul, map_sub, smul_apply, smul_eq_mul,
    warpedProdTangentSpace_apply]
  have hf' := hf₀ p.1
  have hdiv (a : ℝ) : -(κ * f p.1) * a / f p.1 = -(κ * a) := by field_simp
  rw [hdiv, hdiv, eq_add_of_sub_eq hc]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_sub]
    module
  · simp only [Prod.smul_snd, Prod.snd_sub]
    module

end IsLeviCivitaConnection

end TauCeti.Manifold.ContMDiffNondegenerateMetric
