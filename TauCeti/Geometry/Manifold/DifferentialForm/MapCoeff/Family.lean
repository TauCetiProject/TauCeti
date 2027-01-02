/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Applying a smooth family of linear maps to the coefficients of a form

A continuous linear map `L : V → W` acts on the coefficients of `V`-valued forms
(`TauCeti.SmoothForm.mapCoeff`). This file allows `L` to depend smoothly on the point: for a smooth
map `L : M → (V →L[ℝ] W)` and a `V`-valued form `A`, the form
`TauCeti.SmoothForm.mapCoeffFamily L A` has the value `L x ∘ A x` at `x`. For instance, a smooth map
to the dual of a Lie algebra `𝔤` contracts a `𝔤`-valued form to a real-valued one.

## Main definitions

* `TauCeti.SmoothForm.mapCoeffFamily`: the form `x ↦ L x ∘ A x`.

## Main results

* `TauCeti.SmoothForm.mapCoeffFamily_const`: a constant family acts by `mapCoeff`.
* `TauCeti.SmoothForm.mpullback_mapCoeffFamily`: compatibility with pullback.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- The form `x ↦ L x ∘ A x` obtained by applying a smooth family `L` of continuous linear maps to
the coefficients of a form `A`, as a linear map in `A`. For a constant family this is
`TauCeti.SmoothForm.mapCoeff`. -/
def mapCoeffFamily (L : C^∞⟮I, M; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯) :
    SmoothForm I M V k →ₗ[ℝ] SmoothForm I M W k where
  toFun A := ⟨fun x ↦ (L x).compContinuousAlternatingMap (A.val x),
    ((isSmoothForm_def _ _).2 fun x ↦ (L.contMDiff x).clm_compContinuousAlternatingMap
      (A.contMDiff x)).mem_smoothBundleForms⟩
  map_add' A B := SmoothBundleForm.ext fun x v ↦ map_add (L x) (A.val x v) (B.val x v)
  map_smul' c A := SmoothBundleForm.ext fun x v ↦ map_smul (L x) c (A.val x v)

/-- The values of `mapCoeffFamily L A` at `x` are the images under `L x` of those of `A`. -/
@[simp]
theorem mapCoeffFamily_apply (L : C^∞⟮I, M; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯)
    (A : SmoothForm I M V k) (x : M) (v : Fin k → TangentSpace I x) :
    (mapCoeffFamily L A).val x v = L x (A.val x v) :=
  (rfl)

/-- A constant family of linear maps acts on forms by the coefficient map. -/
@[simp]
theorem mapCoeffFamily_const (L : V →L[ℝ] W) :
    mapCoeffFamily (I := I) (M := M) (k := k) (ContMDiffMap.const L) = mapCoeff L :=
  LinearMap.ext fun A ↦ SmoothBundleForm.ext fun x v ↦ by
    rw [mapCoeffFamily_apply, coe_mapCoeff, RoughForm.mapCoeff_apply]
    rfl

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Pullback along `f` turns the family `L` into `L ∘ f`. -/
@[simp]
theorem mpullback_mapCoeffFamily (L : C^∞⟮I, M; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯)
    (f : M' → M) (hf : ContMDiff I' I ∞ f) (A : SmoothForm I M V k) :
    mpullback f hf (mapCoeffFamily L A) =
      mapCoeffFamily (L.comp ⟨f, hf⟩) (mpullback f hf A) :=
  SmoothBundleForm.ext fun x v ↦ by
    rw [coe_mpullback, TauCeti.mpullback_apply, mapCoeffFamily_apply, mapCoeffFamily_apply,
      coe_mpullback, TauCeti.mpullback_apply]
    exact DFunLike.congr_fun (ContMDiffMap.comp_apply L ⟨f, hf⟩ x).symm _

end TauCeti.SmoothForm
