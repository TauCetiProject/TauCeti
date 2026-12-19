/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# The codifferential of a Euclidean space

Let `V` be a finite-dimensional real inner product space of dimension `n`, regarded as a manifold
with its standard Riemannian metric (`riemannianMetricVectorSpace`) and the constant orientation
`Manifold.Orientation.model o` of an orientation `o` of `V`. The codifferential `d* = ± ⋆ d ⋆` of
this oriented Riemannian manifold is the codifferential `Orientation.codifferential` of the
oriented inner product space `V` (`TauCeti.SmoothForm.codifferential_model_apply`): its Hodge star
is `Orientation.formHodgeStar` applied pointwise (`TauCeti.RoughForm.hodgeStar_model`), and on the
model space the exterior derivative of forms is Mathlib's `extDeriv`
(`TauCeti.mextDeriv_eq_extDeriv`).
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] (o : _root_.Orientation ℝ V (Fin n)) {k l : ℕ}

/-- The codifferential of a form on `V`, for the constant orientation `o` and the standard
Riemannian metric, is the codifferential `Orientation.codifferential` of the oriented inner product
space `V`. -/
theorem SmoothForm.codifferential_model_apply (hkl : k + 1 + l = n)
    (β : SmoothForm 𝓘(ℝ, V) V ℝ (k + 1)) (x : V) :
    (SmoothForm.codifferential (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) hkl β).val x =
      o.codifferential (hkl.trans (Fact.out : finrank ℝ V = n).symm) β.val x := by
  have hV : finrank ℝ V = n := Fact.out
  refine Eq.trans ?_ (Orientation.codifferential_apply o _
    (by omega : l + 1 + k = finrank ℝ V) (β.val : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) x).symm
  rw [SmoothForm.codifferential_apply _ hkl (by omega : l + 1 + k = n)]
  simp only [Submodule.coe_smul, Pi.smul_apply, SmoothForm.coe_hodgeStar, mextDerivₗ_apply,
    RoughForm.hodgeStar_model_apply, mextDeriv_eq_extDeriv]
  rw [RoughForm.hodgeStar_model]
  -- The two sides now agree up to reading the forms on the tangent spaces `TangentSpace 𝓘(ℝ, V) y`
  -- as forms on `V`, which is definitional since `TangentSpace 𝓘(ℝ, V) y` is `V`.
  rfl

end TauCeti
