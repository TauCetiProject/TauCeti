/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Recentring a partial diffeomorphism into a normed space

A partial diffeomorphism `Φ` into a normed space, such as a chart, can be followed by the
translation taking a point `a` to `0` and by a continuous linear equivalence `A`. The result
`y ↦ A (Φ y - a)` has the source of `Φ`. With `a = Φ x` it is centred at `x`, and `A` can be chosen
to normalize the differential at `x`.

## Main definitions

* `PartialDiffeomorph.recenter`: the partial diffeomorphism `y ↦ A (Φ y - a)`.

## Main results

* `PartialDiffeomorph.recenter_apply`, `PartialDiffeomorph.recenter_symm_apply`,
  `PartialDiffeomorph.recenter_source`, `PartialDiffeomorph.recenter_target`: its values, inverse,
  source and target.
* `PartialDiffeomorph.mvfderiv_recenter_apply`: its differential is `A` composed with that of `Φ`.
-/

public section

noncomputable section

open Set
open scoped Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (a : F) (A : F ≃L[𝕜] G)

/-- The partial diffeomorphism `y ↦ A (Φ y - a)`: the partial diffeomorphism `Φ` into a normed
space, followed by the translation taking `a` to `0` and the continuous linear equivalence `A`. -/
def recenter : PartialDiffeomorph I 𝓘(𝕜, G) M G n :=
  (Φ.trans (Diffeomorph.smulAdd n (1 : 𝕜) (-a) one_ne_zero).toPartialDiffeomorph).trans
    A.toPartialDiffeomorph

/-- The recentred partial diffeomorphism is `y ↦ A (Φ y - a)`. -/
@[simp]
theorem recenter_apply (y : M) : Φ.recenter a A y = A (Φ y - a) := by
  simp [recenter, Diffeomorph.toPartialDiffeomorph_toPartialEquiv, sub_eq_add_neg]

/-- The inverse of the recentred partial diffeomorphism is `x ↦ Φ⁻¹ (A⁻¹ x + a)`. -/
@[simp]
theorem recenter_toPartialEquiv_symm_apply (x : G) :
    (Φ.recenter a A).toPartialEquiv.symm x = Φ.toPartialEquiv.symm (A.symm x + a) := by
  simp [recenter, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

/-- The inverse partial diffeomorphism of the recentred one is `x ↦ Φ⁻¹ (A⁻¹ x + a)`. Not
`@[simp]`, like `PartialDiffeomorph.coe_toPartialEquiv_symm`. -/
theorem recenter_symm_apply (x : G) : (Φ.recenter a A).symm x = Φ.symm (A.symm x + a) := by
  simpa only [coe_toPartialEquiv_symm] using Φ.recenter_toPartialEquiv_symm_apply a A x

/-- Recentring keeps the source. -/
@[simp]
theorem recenter_source : (Φ.recenter a A).source = Φ.source := by
  rw [recenter, trans_toPartialDiffeomorph_source, trans_source]
  simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

/-- The target of the recentred partial diffeomorphism consists of the points `x` with
`A⁻¹ x + a` in the target of `Φ`. -/
@[simp]
theorem recenter_target : (Φ.recenter a A).target = (fun x ↦ A.symm x + a) ⁻¹' Φ.target := by
  ext x
  simp [recenter, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

/-- The differential of the recentred partial diffeomorphism `y ↦ A (Φ y - a)`, read in the target
space, is `A` applied to the differential of `Φ`. -/
theorem mvfderiv_recenter_apply (hn : n ≠ 0) {x : M} (hx : x ∈ Φ.source)
    (v : TangentSpace I x) :
    mvfderiv I (Φ.recenter a A) x v = A (mvfderiv I Φ x v) := by
  have hf : HasFDerivAt (fun y ↦ A (y - a)) (A : F →L[𝕜] G) (Φ x) :=
    A.hasFDerivAt.comp (Φ x) ((hasFDerivAt_id (Φ x)).sub_const a)
  have h : ⇑(Φ.recenter a A) = (fun y ↦ A (y - a)) ∘ Φ := funext (Φ.recenter_apply a A)
  rw [h, TauCeti.mvfderiv_comp_apply_of_differentiableAt hf.differentiableAt
    (Φ.mdifferentiableAt hn hx), hf.fderiv, ContinuousLinearEquiv.coe_coe]

end PartialDiffeomorph
