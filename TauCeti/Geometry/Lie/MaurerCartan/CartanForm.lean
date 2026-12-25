/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Trivial
import TauCeti.Geometry.Lie.MaurerCartan.Equation

/-!
# The Cartan form of an invariant polynomial

Let `G` be a Lie group with Lie algebra `𝔤` and `f` an invariant polynomial of degree `k + 1` on
`𝔤`. Let `θ_R` be the right Maurer–Cartan form of `G`, which is `dg g⁻¹` for a matrix group. Then
`-θ_R` is the pullback of the left Maurer–Cartan form `θ` (`TauCeti.leftMaurerCartanForm`) along the
inversion, so it is flat. The **Cartan form** of `f` is the transgression form `ω_f = T_f(-θ_R)`
(`TauCeti.gaugeTransgression`), a form of degree `2k + 1` on `G`. It is closed, and invariant under
left and right translations.

For a smooth map `u : M → G` the one-form `u^*(-θ_R)`, which is `-du u⁻¹` for a matrix group, is the
gauge transform of the zero potential by `u`. Its transgression form is `u^* ω_f`.

## Main definitions

* `TauCeti.Lie.cartanForm β f`: the Cartan form `ω_f`.

## Main results

* `TauCeti.Lie.isClosed_cartanForm`: the Cartan form is closed.
* `TauCeti.Lie.mpullback_mul_left_cartanForm`, `TauCeti.Lie.mpullback_mul_right_cartanForm`: it is
  invariant under left and right translations.
* `TauCeti.Lie.gaugeTransgression_mpullback_inv_leftMaurerCartanForm`:
  `T_f(u^*(-θ_R)) = u^* ω_f`.
* `TauCeti.Lie.cartanForm_eq_of_bilinear`: for bilinear `f`, the Cartan form is
  `-⅙ f([θ' ∧ θ'] ∧ θ')` with `θ' = -θ_R`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group and its right translates).
* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open ContinuousMultilinearMap Manifold
open scoped ContDiff

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- The pullback `-θ_R` of the left Maurer–Cartan form along the inversion is invariant under right
translations. -/
theorem mpullback_mul_right_mpullback_inv_leftMaurerCartanForm (g : G) :
    SmoothForm.mpullback (· * g) contMDiff_mul_right
        (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)) =
      SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G) := by
  conv_rhs => rw [← mpullback_mul_left_leftMaurerCartanForm g⁻¹]
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ mul_inv_rev x g) _

/-- Left translation by `g` transforms the pullback `-θ_R` of the left Maurer–Cartan form along the
inversion by `Ad(g)`. -/
theorem mpullback_mul_left_mpullback_inv_leftMaurerCartanForm (g : G) :
    SmoothForm.mpullback (g * ·) contMDiff_mul_left
        (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)) =
      SmoothForm.mapCoeff (F := E) (G := E)
        (adjointContinuousLinearMap (I := I) g : E →L[ℝ] E)
        (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞)
          (leftMaurerCartanForm I G)) := by
  let L : E →L[ℝ] E := adjointContinuousLinearMap (I := I) g
  have hright : SmoothForm.mpullback (· * g⁻¹) contMDiff_mul_right (leftMaurerCartanForm I G) =
      SmoothForm.mapCoeff L (leftMaurerCartanForm I G) := by
    refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
    rw [SmoothForm.mpullback_apply_one]
    refine (leftMaurerCartanForm_apply_mfderiv_mul_right x g⁻¹ v).trans ?_
    rw [inv_inv]
    exact ((DFunLike.congr_fun (congrFun (SmoothForm.coe_mapCoeff L (leftMaurerCartanForm I G)) x)
      ![v]).trans (RoughForm.mapCoeff_apply L _ x _)).symm
  refine Eq.trans ?_ (SmoothForm.mpullback_mapCoeff L (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞)
    (leftMaurerCartanForm I G))
  rw [← hright, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ mul_inv_rev g x) _

/-- The **Cartan form** `ω_f = T_f(-θ_R)` of a `(k + 1)`-linear map `f` on the Lie algebra: the
transgression form of the pullback `-θ_R` of the left Maurer–Cartan form along the inversion. -/
def cartanForm (β : E →L[ℝ] E →L[ℝ] E) (f : invariantPolynomials I G W (k + 1)) :
    SmoothForm I G W (2 * k + 1) :=
  gaugeTransgression β f.val
    (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G))

theorem cartanForm_def (β : E →L[ℝ] E →L[ℝ] E) (f : invariantPolynomials I G W (k + 1)) :
    cartanForm β f = gaugeTransgression β f.val
      (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)) :=
  (rfl)

/-- **The transgression form of a pure gauge.** For a smooth map `u : M → G`, the transgression form
of `(u⁻¹)^* θ`, which is `-du u⁻¹` for a matrix group, is `u^* ω_f`. -/
theorem gaugeTransgression_mpullback_inv_leftMaurerCartanForm [CompleteSpace W]
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    (β : E →L[ℝ] E →L[ℝ] E) (f : invariantPolynomials I G W (k + 1)) {u : M → G}
    (hu : ContMDiff J I ∞ u) :
    gaugeTransgression β f.val
        (SmoothForm.mpullback (fun y ↦ (u y)⁻¹) hu.inv (leftMaurerCartanForm I G)) =
      SmoothForm.mpullback u hu (cartanForm β f) := by
  rw [cartanForm_def, mpullback_gaugeTransgression, SmoothForm.mpullback_mpullback]
  exact congrArg _ (SmoothForm.mpullback_congr _ _ rfl _)

/-- **The Cartan form is invariant under right translations.** -/
@[simp]
theorem mpullback_mul_right_cartanForm [CompleteSpace W] (β : E →L[ℝ] E →L[ℝ] E)
    (f : invariantPolynomials I G W (k + 1)) (g : G) :
    SmoothForm.mpullback (· * g) contMDiff_mul_right (cartanForm β f) = cartanForm β f := by
  rw [cartanForm_def, mpullback_gaugeTransgression,
    mpullback_mul_right_mpullback_inv_leftMaurerCartanForm]

section FiniteDimensional

variable [FiniteDimensional ℝ E] {β : E →L[ℝ] E →L[ℝ] E}
  (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)

include hβ

/-- **The Cartan form is invariant under left translations.** -/
theorem mpullback_mul_left_cartanForm [CompleteSpace W] (f : invariantPolynomials I G W (k + 1))
    (g : G) :
    SmoothForm.mpullback (g * ·) contMDiff_mul_left (cartanForm β f) = cartanForm β f := by
  rw [cartanForm_def, mpullback_gaugeTransgression,
    mpullback_mul_left_mpullback_inv_leftMaurerCartanForm]
  exact gaugeTransgression_mapCoeff_adjoint hβ f g _

/-- **The Cartan form is closed.** -/
theorem isClosed_cartanForm [I.Boundaryless] [CompleteSpace W]
    (f : invariantPolynomials I G W (k + 1)) : (cartanForm β f).IsClosed :=
  isClosed_gaugeTransgression_of_gaugeCurvature_eq_zero hβ f
    (gaugeCurvature_mpullback_leftMaurerCartanForm hβ (contMDiff_inv I ∞))

/-- **The Cartan form of a bilinear invariant polynomial** `f(X, Y) = B X Y` is the three-form
`-⅙ B([θ' ∧ θ'] ∧ θ')`, where `θ'` is the pullback `-θ_R` of the left Maurer–Cartan form along the
inversion. For a matrix group and `B X Y = tr (X Y)` this is `⅓ tr (dg g⁻¹)³`. -/
theorem cartanForm_eq_of_bilinear [CompleteSpace W] (f : invariantPolynomials I G W 2)
    {B : E →L[ℝ] E →L[ℝ] W} (hB : ∀ v, f.val v = B (v 0) (v 1)) :
    cartanForm (k := 1) β f = -(6 : ℝ)⁻¹ • SmoothForm.wedgeWith B
      (SmoothForm.wedgeWith β
        (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G))
        (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)))
      (SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)) := by
  set A := SmoothForm.mpullback (fun x : G ↦ x⁻¹) (contMDiff_inv I ∞) (leftMaurerCartanForm I G)
    with hA
  -- The Maurer–Cartan equation `dA = -½ [A ∧ A]`.
  have hd : mextDerivₗ I 1 A = -((2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A) :=
    eq_neg_of_add_eq_zero_left ((gaugeCurvature_def β A).symm.trans
      (gaugeCurvature_mpullback_leftMaurerCartanForm hβ (contMDiff_inv I ∞)))
  rw [cartanForm_def, ← hA,
    gaugeTransgression_eq_of_bilinear β (mem_invariantPolynomials_iff.1 f.property).1 hB, hd,
    map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]
  module

end FiniteDimensional

end TauCeti.Lie
