/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Smooth
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# Kähler potentials

Let `M` be a complex manifold and `u : M → ℝ` a smooth function. The real (1,1)-form `i∂∂bar u`
(`TauCeti.ddbarSmoothForm`) is then smooth and closed. It is compatible with the complex structure
exactly when the Levi form of `u` is positive definite at every point, that is, when `u` is
strictly plurisubharmonic; `u` is then a **Kähler potential** of the Kähler form `i∂∂bar u`. The
Riemannian metric `g(v, w) = (i∂∂bar u)(v, i w)` of this form is twice the real part of the Levi
form of `u`.

## Main definitions

* `TauCeti.potentialMetric`: the Riemannian metric `2 Re L_u` of a smooth strictly
  plurisubharmonic function `u`.

## Main results

* `TauCeti.isKahler_ddbarSmoothForm_iff`: `i∂∂bar u` is a Kähler form exactly when `u` is strictly
  plurisubharmonic at every point.
* `TauCeti.isKahlerMetric_potentialMetric` and
  `TauCeti.fundamentalForm_potentialMetric`: the metric of a Kähler potential is Kähler, with
  fundamental form `i∂∂bar u`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1.
-/

public section

open Bundle Complex
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {u : M → ℝ}

variable (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)

/-- **Kähler potentials.** The form `i∂∂bar u` of a smooth function is compatible with the complex
structure exactly when `u` is strictly plurisubharmonic at every point. -/
theorem compatible_ddbarSmoothForm_iff :
    (ddbarSmoothForm u hu).Compatible (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
  have ht : (ddbarSmoothForm u hu).Tames (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
    rw [SmoothTwoForm.tames_iff]
    refine forall_congr' fun x ↦ ?_
    rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    refine forall₂_congr fun v hv ↦ ?_
    rw [eval₂_ddbarSmoothForm_ofComplexManifold hu x v v]
    exact mul_pos_iff_of_pos_left two_pos
  -- `hI` is stated for vectors of the model space `E`, because the scalar multiplication by `I`
  -- and the Levi form live there; `TangentSpace 𝓘(ℝ, E) x` is `E` by definition, which is how the
  -- final `exact` applies `hI` to tangent vectors.
  have hI (x : M) (v w : E) : (ddbarSmoothForm u hu).eval₂ x (I • v) (I • w) =
      (ddbarSmoothForm u hu).eval₂ x v w :=
    (eval₂_ddbarSmoothForm hu x (I • v) (I • w)).trans <|
      (congrArg (fun z : ℂ ↦ 2 * z.im) (manifoldLeviForm_I_smul_I_smul u x v w)).trans
        (eval₂_ddbarSmoothForm hu x v w).symm
  refine ⟨fun h ↦ ht.1 h.tames, fun h ↦ ⟨SmoothTwoForm.invariant_iff.2 fun x v w ↦ ?_, ht.2 h⟩⟩
  rw [ofComplexManifold_apply_tangentSpace, ofComplexManifold_apply_tangentSpace]
  exact hI x v w

variable [FiniteDimensional ℂ E]

/-- The form `i∂∂bar u` of a smooth function is a Kähler form exactly when `u` is strictly
plurisubharmonic at every point. -/
theorem isKahler_ddbarSmoothForm_iff :
    (ddbarSmoothForm u hu).IsKahler (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
  rw [SmoothTwoForm.isKahler_ofComplexManifold_iff, compatible_ddbarSmoothForm_iff,
    and_iff_right (isClosed_ddbarSmoothForm hu)]

variable (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x)

/-- **The metric of a Kähler potential.** A smooth strictly plurisubharmonic function `u` on a
complex manifold determines the Riemannian metric `g(v, w) = (i∂∂bar u)(v, i w)`, which is twice
the real part of the Levi form of `u` (`TauCeti.potentialMetric_inner`). -/
def potentialMetric (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric

/-- The metric of a Kähler potential is twice the real part of its Levi form. -/
theorem potentialMetric_inner (x : M) (v w : E) :
    (potentialMetric u hu hpsh).inner x v w = 2 * (manifoldLeviForm E u x v w).re :=
  (((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric_inner x v w).trans
    (eval₂_ddbarSmoothForm_ofComplexManifold hu x v w)

/-- The metric of a Kähler potential is a Kähler metric. -/
theorem isKahlerMetric_potentialMetric : IsKahlerMetric (potentialMetric u hu hpsh) :=
  isKahlerMetric_iff_exists_isKahler.2 ⟨ddbarSmoothForm u hu,
    (isKahler_ddbarSmoothForm_iff hu).2 hpsh,
    ((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric_inner⟩

/-- The fundamental form of the metric of a Kähler potential `u` is `i∂∂bar u`. -/
theorem fundamentalForm_potentialMetric
    (h : ∀ x (v w : E), (potentialMetric u hu hpsh).inner x (I • v) (I • w) =
      (potentialMetric u hu hpsh).inner x v w) :
    (potentialMetric u hu hpsh).fundamentalForm h = ddbarSmoothForm u hu := by
  -- `key` is stated for vectors of the model space `E`, where the Levi form lives;
  -- `TangentSpace 𝓘(ℝ, E) x` is `E` by definition, which is how the final `exact` applies `key` to
  -- tangent vectors.
  have key (x : M) (v w : E) : (potentialMetric u hu hpsh).inner x (I • v) w =
      (ddbarSmoothForm u hu).eval₂ x v w :=
    (potentialMetric_inner hu hpsh x (I • v) w).trans <|
      Eq.trans (by simp) (eval₂_ddbarSmoothForm hu x v w).symm
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [Bundle.ContMDiffRiemannianMetric.eval₂_fundamentalForm,
    ofComplexManifold_apply_tangentSpace]
  exact key x v w

end TauCeti
