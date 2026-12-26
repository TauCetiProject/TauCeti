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
`𝔤`. Let `θ_R` be the right Maurer–Cartan form of `G` (`TauCeti.rightMaurerCartanForm`), which is
`dg g⁻¹` for a matrix group. Then `-θ_R` is the pullback of the left Maurer–Cartan form `θ`
(`TauCeti.leftMaurerCartanForm`) along the inversion, so it is flat. The **Cartan form** of `f` is
the transgression form `ω_f = T_f(-θ_R)` (`TauCeti.gaugeTransgression`), a form of degree `2k + 1`
on `G`. It is closed, and invariant under left and right translations.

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
* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`
  and the transgression form of a pure gauge).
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

/-- The **Cartan form** `ω_f = T_f(-θ_R)` of a `(k + 1)`-linear map `f` on the Lie algebra: the
transgression form of `-θ_R`, for the right Maurer–Cartan form `θ_R`
(`TauCeti.rightMaurerCartanForm`). The definition follows Oh and Tataru. -/
def cartanForm (β : E →L[ℝ] E →L[ℝ] E) (f : invariantPolynomials I G W (k + 1)) :
    SmoothForm I G W (2 * k + 1) :=
  gaugeTransgression β f.val (-rightMaurerCartanForm I G)

theorem cartanForm_def (β : E →L[ℝ] E →L[ℝ] E) (f : invariantPolynomials I G W (k + 1)) :
    cartanForm β f = gaugeTransgression β f.val (-rightMaurerCartanForm I G) :=
  (rfl)

/-- The Cartan form is additive in `f`. -/
@[simp]
theorem cartanForm_add (β : E →L[ℝ] E →L[ℝ] E) (f f' : invariantPolynomials I G W (k + 1)) :
    cartanForm β (f + f') = cartanForm β f + cartanForm β f' := by
  simp only [cartanForm_def, Submodule.coe_add, add_gaugeTransgression]

/-- The Cartan form is homogeneous in `f`. -/
@[simp]
theorem cartanForm_smul (β : E →L[ℝ] E →L[ℝ] E) (c : ℝ)
    (f : invariantPolynomials I G W (k + 1)) :
    cartanForm β (c • f) = c • cartanForm β f := by
  simp only [cartanForm_def, Submodule.coe_smul, smul_gaugeTransgression]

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
  rw [cartanForm_def, mpullback_gaugeTransgression, neg_rightMaurerCartanForm,
    SmoothForm.mpullback_mpullback]
  exact congrArg _ (SmoothForm.mpullback_congr _ _ rfl _)

/-- **The Cartan form is invariant under right translations.** -/
@[simp]
theorem mpullback_mul_right_cartanForm [CompleteSpace W] (β : E →L[ℝ] E →L[ℝ] E)
    (f : invariantPolynomials I G W (k + 1)) (g : G) :
    SmoothForm.mpullback (· * g) contMDiff_mul_right (cartanForm β f) = cartanForm β f := by
  rw [cartanForm_def, mpullback_gaugeTransgression, map_neg,
    mpullback_mul_right_rightMaurerCartanForm]

section FiniteDimensional

variable [FiniteDimensional ℝ E] {β : E →L[ℝ] E →L[ℝ] E}
  (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)

include hβ

/-- **The Cartan form is invariant under left translations.** -/
theorem mpullback_mul_left_cartanForm [CompleteSpace W] (f : invariantPolynomials I G W (k + 1))
    (g : G) :
    SmoothForm.mpullback (g * ·) contMDiff_mul_left (cartanForm β f) = cartanForm β f := by
  rw [cartanForm_def, mpullback_gaugeTransgression, map_neg,
    mpullback_mul_left_rightMaurerCartanForm, ← map_neg]
  exact gaugeTransgression_mapCoeff_adjoint hβ f g _

/-- **The Cartan form is closed.** -/
theorem isClosed_cartanForm [I.Boundaryless] [CompleteSpace W]
    (f : invariantPolynomials I G W (k + 1)) : (cartanForm β f).IsClosed :=
  isClosed_gaugeTransgression_of_gaugeCurvature_eq_zero hβ f
    (gaugeCurvature_neg_rightMaurerCartanForm hβ)

/-- **The Cartan form of a bilinear invariant polynomial** `f(X, Y) = B X Y` is the three-form
`-⅙ B([θ' ∧ θ'] ∧ θ')`, where `θ' = -θ_R` for the right Maurer–Cartan form `θ_R`. For a matrix
group and `B X Y = tr (X Y)` this is `⅓ tr (dg g⁻¹)³`. -/
theorem cartanForm_eq_of_bilinear [CompleteSpace W] (f : invariantPolynomials I G W 2)
    {B : E →L[ℝ] E →L[ℝ] W} (hB : ∀ v, f.val v = B (v 0) (v 1)) :
    cartanForm (k := 1) β f = -(6 : ℝ)⁻¹ • SmoothForm.wedgeWith B
      (SmoothForm.wedgeWith β (-rightMaurerCartanForm I G) (-rightMaurerCartanForm I G))
      (-rightMaurerCartanForm I G) := by
  set A := -rightMaurerCartanForm I G with hA
  -- The Maurer–Cartan equation `dA = -½ [A ∧ A]`.
  have hd : mextDerivₗ I 1 A = -((2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A) :=
    eq_neg_of_add_eq_zero_left ((gaugeCurvature_def β A).symm.trans
      (gaugeCurvature_neg_rightMaurerCartanForm hβ))
  rw [cartanForm_def, ← hA]
  clear_value A
  rw [gaugeTransgression_eq_of_bilinear β (mem_invariantPolynomials_iff.1 f.property).1 hB, hd,
    map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply]
  module

end FiniteDimensional

end TauCeti.Lie
