/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.WarpedBilinear
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The Koszul expression of a warped sum of bilinear forms

Let `b₁` and `b₂` be fields of bilinear forms on the tangent spaces of `M` and `N`, and
`f : M → ℝ`. On product vector fields, the Koszul expression of the warped sum `b₁ + f² b₂` on
`M × N` (`TauCeti.Manifold.warpedProdTangentSpaceBilinear`) is

`K₁ + f² K₂ + 2 f (df(X₁) b₂(Y₂, Z₂) + df(Y₁) b₂(Z₂, X₂) - df(Z₁) b₂(X₂, Y₂))`,

where `K₁` and `K₂` are the Koszul expressions of `b₁` and `b₂`. Neither symmetry nor nondegeneracy
of the forms is used, so this is the common source of the Koszul expressions of warped products of
Riemannian metrics (`TauCeti.Manifold.IsWarpedProduct.koszul_prodVectorField`) and of nondegenerate
metrics of any signature
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_warpedProdTangentSpace_prodVectorField`).

## Main results

* `TauCeti.Manifold.koszulBilinear_warpedProdTangentSpaceBilinear_prodVectorField`: the formula.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 35.
-/

public section

open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {b₁ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {b₂ : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
  {f : M → ℝ} {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y}
  {p : M × N}

/-- The warped sum of two product fields is `a(x) + f(x)² b(y)`. -/
private theorem warpedProdTangentSpaceBilinear_prodVectorField_eq
    (Y₁ Z₁ : Π x : M, TangentSpace I x) (Y₂ Z₂ : Π y : N, TangentSpace J y) :
    (fun q : M × N ↦ warpedProdTangentSpaceBilinear b₁ f b₂ q (prodVectorField Y₁ Y₂ q)
        (prodVectorField Z₁ Z₂ q)) =
      (fun x ↦ b₁ x (Y₁ x) (Z₁ x)) ∘ Prod.fst +
        ((fun x ↦ f x ^ 2) ∘ Prod.fst) * ((fun y ↦ b₂ y (Y₂ y) (Z₂ y)) ∘ Prod.snd) :=
  funext fun q ↦ by
    rw [warpedProdTangentSpaceBilinear_apply, tangentSpaceProdEquiv_prodVectorField,
      tangentSpaceProdEquiv_prodVectorField, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
      Function.comp_apply, Function.comp_apply]

/-- The derivative of the warped sum of two product fields along a third. -/
private theorem mvfderiv_warpedProdTangentSpaceBilinear_prodVectorField (hf : MDiffAt f p.1)
    (h₁ : MDiffAt (fun x ↦ b₁ x (Y₁ x) (Z₁ x)) p.1)
    (h₂ : MDiffAt (fun y ↦ b₂ y (Y₂ y) (Z₂ y)) p.2) :
    mvfderiv (I.prod J) (fun q ↦ warpedProdTangentSpaceBilinear b₁ f b₂ q
        (prodVectorField Y₁ Y₂ q) (prodVectorField Z₁ Z₂ q)) p (prodVectorField X₁ X₂ p) =
      mvfderiv I (fun x ↦ b₁ x (Y₁ x) (Z₁ x)) p.1 (X₁ p.1) +
        2 * f p.1 * mvfderiv I f p.1 (X₁ p.1) * b₂ p.2 (Y₂ p.2) (Z₂ p.2) +
        f p.1 ^ 2 * mvfderiv J (fun y ↦ b₂ y (Y₂ y) (Z₂ y)) p.2 (X₂ p.2) := by
  have h₁' : MDifferentiableAt (I.prod J) 𝓘(ℝ) ((fun x ↦ b₁ x (Y₁ x) (Z₁ x)) ∘ Prod.fst) p :=
    h₁.comp p mdifferentiableAt_fst
  have hf₂ : MDifferentiableAt (I.prod J) 𝓘(ℝ) ((fun x ↦ f x ^ 2) ∘ Prod.fst) p :=
    (hf.pow 2).comp p mdifferentiableAt_fst
  have h₂' : MDifferentiableAt (I.prod J) 𝓘(ℝ) ((fun y ↦ b₂ y (Y₂ y) (Z₂ y)) ∘ Prod.snd) p :=
    h₂.comp p mdifferentiableAt_snd
  have hsq : mvfderiv I (fun x ↦ f x ^ 2) p.1 (X₁ p.1) =
      2 * f p.1 * mvfderiv I f p.1 (X₁ p.1) := by
    simp only [pow_two, mvfderiv_fun_mul hf hf, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [warpedProdTangentSpaceBilinear_prodVectorField_eq, mvfderiv_add h₁' (hf₂.mul h₂'),
    mvfderiv_mul hf₂ h₂']
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mvfderiv_comp_fst_apply,
    mvfderiv_comp_snd_apply, prodVectorField_fst, prodVectorField_snd, Function.comp_apply, hsq]
  ring

/-- On product fields, the Koszul expression of the warped sum `b₁ + f² b₂` is
`K₁ + f² K₂ + 2 f (df(X₁) b₂(Y₂, Z₂) + df(Y₁) b₂(Z₂, X₂) - df(Z₁) b₂(X₂, Y₂))`, where `K₁` and `K₂`
are the Koszul expressions of `b₁` and `b₂`. The forms are only required to have differentiable
pairings of differentiable vector fields at the point considered. -/
theorem koszulBilinear_warpedProdTangentSpaceBilinear_prodVectorField
    [CompleteSpace E] [CompleteSpace F] [IsManifold I 2 M] [IsManifold J 2 N]
    (hb₁ : ∀ ⦃U V : Π x : M, TangentSpace I x⦄, MDiffAt (T% U) p.1 → MDiffAt (T% V) p.1 →
      MDiffAt (fun x ↦ b₁ x (U x) (V x)) p.1)
    (hb₂ : ∀ ⦃U V : Π y : N, TangentSpace J y⦄, MDiffAt (T% U) p.2 → MDiffAt (T% V) p.2 →
      MDiffAt (fun y ↦ b₂ y (U y) (V y)) p.2)
    (hf : MDiffAt f p.1) (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1)
    (hZ₁ : MDiffAt (T% Z₁) p.1) (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2)
    (hZ₂ : MDiffAt (T% Z₂) p.2) :
    koszulBilinear (I.prod J) (warpedProdTangentSpaceBilinear b₁ f b₂) (prodVectorField X₁ X₂)
        (prodVectorField Y₁ Y₂) (prodVectorField Z₁ Z₂) p =
      koszulBilinear I b₁ X₁ Y₁ Z₁ p.1 + f p.1 ^ 2 * koszulBilinear J b₂ X₂ Y₂ Z₂ p.2 +
        2 * f p.1 * (mvfderiv I f p.1 (X₁ p.1) * b₂ p.2 (Y₂ p.2) (Z₂ p.2) +
          mvfderiv I f p.1 (Y₁ p.1) * b₂ p.2 (Z₂ p.2) (X₂ p.2) -
          mvfderiv I f p.1 (Z₁ p.1) * b₂ p.2 (X₂ p.2) (Y₂ p.2)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold J (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [koszulBilinear_apply, koszulBilinear_apply, koszulBilinear_apply,
    mvfderiv_warpedProdTangentSpaceBilinear_prodVectorField hf (hb₁ hY₁ hZ₁) (hb₂ hY₂ hZ₂),
    mvfderiv_warpedProdTangentSpaceBilinear_prodVectorField hf (hb₁ hZ₁ hX₁) (hb₂ hZ₂ hX₂),
    mvfderiv_warpedProdTangentSpaceBilinear_prodVectorField hf (hb₁ hX₁ hY₁) (hb₂ hX₂ hY₂),
    mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂, mlieBracket_prodVectorField hX₁ hZ₁ hX₂ hZ₂,
    mlieBracket_prodVectorField hY₁ hZ₁ hY₂ hZ₂]
  simp only [warpedProdTangentSpaceBilinear_apply, tangentSpaceProdEquiv_prodVectorField]
  ring

end TauCeti.Manifold
