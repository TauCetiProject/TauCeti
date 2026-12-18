/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.LinearEquiv
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Vector fields under a linear change of model coordinates

Let `M` be a manifold modelled on `E` through `I`, and `e : E ≃L[𝕜] F` a continuous linear
equivalence. The same charted space `M` is a manifold for the model
`I.transContinuousLinearEquiv e`, whose tangent spaces are `F`, and the identity of `M` is a
diffeomorphism between the two structures with derivative `e`
(`ModelWithCorners.mfderiv_id_transContinuousLinearEquiv`). A vector field `V` for `I` therefore
corresponds to the vector field `x ↦ e (V x)` for `I.transContinuousLinearEquiv e`.

This file shows that the correspondence preserves what the Poincaré–Hopf theorem reads off a
vector field. It preserves regularity
(`ContMDiff.transContinuousLinearEquiv_vectorField`), since the new section is the old one followed
by the tangent map of the identity. On a boundaryless manifold it also preserves the determinant
`TauCeti.zeroDet` of the vertical derivative and hence the index `TauCeti.zeroSign`
(`TauCeti.zeroDet_transContinuousLinearEquiv`, `TauCeti.zeroSign_transContinuousLinearEquiv`):
in the chart at `p` the coordinate field of `x ↦ e (V x)` is the coordinate field of `V`
conjugated by `e`, and a determinant is invariant under conjugation.

Choosing for `F` a Euclidean space of the right dimension, these statements move a question about
vector fields on a manifold modelled on an arbitrary finite-dimensional real space to one about a
model space in the lowest universe.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

section General

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **The coordinate field under a linear change of model coordinates.** In the extended chart at
`p` for the model `I.transContinuousLinearEquiv e`, the coordinate field of `x ↦ e (V x)` is the
coordinate field of `V` in the extended chart at `p` for `I`, conjugated by `e`. -/
theorem mpullback_extChartAt_symm_transContinuousLinearEquiv (e : E ≃L[𝕜] F)
    (V : (x : M) → TangentSpace I x) (p : M) (y : F) :
    VectorField.mpullback 𝓘(𝕜, F) (I.transContinuousLinearEquiv e)
        (extChartAt (I.transContinuousLinearEquiv e) p).symm
        (fun x ↦ (e (V x) : TangentSpace (I.transContinuousLinearEquiv e) x)) y =
      e (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I p).symm V (e.symm y)) := by
  unfold VectorField.mpullback
  rw [I.coe_extChartAt_transContinuousLinearEquiv_symm,
    I.mfderiv_transContinuousLinearEquiv_right 𝓘(𝕜, F) e, e.symm.comp_right_mfderiv]
  -- The derivative of the chart inverse is now conjugated by `e`. Its tangent spaces are the model
  -- space `E` by definition, so the conjugation is stated for endomorphisms of `E`.
  have key (D : E →L[𝕜] E) (w : E) :
      ((e : E →L[𝕜] F) ∘L D ∘L (e.symm : F →L[𝕜] E)).inverse (e w) = e (D.inverse w) := by
    simp
  exact key _ _

/-- **The chart derivative under a linear change of model coordinates.** The chart derivative at
`p` of `x ↦ e (V x)` for the model `I.transContinuousLinearEquiv e` is the chart derivative of `V`
for `I`, conjugated by `e`. -/
theorem vectorFieldChartDerivative_transContinuousLinearEquiv (e : E ≃L[𝕜] F)
    (V : (x : M) → TangentSpace I x) (p : M) :
    vectorFieldChartDerivative (I.transContinuousLinearEquiv e)
        (fun x ↦ (e (V x) : TangentSpace (I.transContinuousLinearEquiv e) x)) p =
      (e : E →ₗ[𝕜] F) ∘ₗ vectorFieldChartDerivative I V p ∘ₗ (e.symm : F →ₗ[𝕜] E) := by
  refine (vectorFieldChartDerivative_def _ p).trans ?_
  have h : VectorField.mpullback 𝓘(𝕜, F) (I.transContinuousLinearEquiv e)
        (extChartAt (I.transContinuousLinearEquiv e) p).symm
        (fun x ↦ (e (V x) : TangentSpace (I.transContinuousLinearEquiv e) x)) =
      e ∘ VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I p).symm V ∘ e.symm :=
    funext (mpullback_extChartAt_symm_transContinuousLinearEquiv e V p)
  -- The coordinate fields are maps `E → E` and `F → F`, the tangent spaces of the model spaces
  -- being the model spaces by definition, so the chain rule is stated for maps `E → E`.
  have key (f : E → E) (x : E) :
      ((fderiv 𝕜 (e ∘ f ∘ e.symm) (e x) : F →L[𝕜] F) : F →ₗ[𝕜] F) =
        (e : E →ₗ[𝕜] F) ∘ₗ (fderiv 𝕜 f x : E →ₗ[𝕜] E) ∘ₗ (e.symm : F →ₗ[𝕜] E) := by
    rw [e.comp_fderiv, e.symm.comp_right_fderiv, e.symm_apply_apply,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [h, I.coe_extChartAt_transContinuousLinearEquiv, Function.comp_apply,
    vectorFieldChartDerivative_def]
  exact key _ _

variable [IsManifold I 1 M]

/-- **Regularity is preserved by a linear change of model coordinates.** If the section
`x ↦ (x, V x)` of the tangent bundle of `M` is `Cⁿ` for the model `I`, then for every continuous
linear equivalence `e`, the section `x ↦ (x, e (V x))` is `Cⁿ` for the model
`I.transContinuousLinearEquiv e`. -/
theorem _root_.ContMDiff.transContinuousLinearEquiv_vectorField {n : WithTop ℕ∞}
    (e : E ≃L[𝕜] F) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent n (fun x ↦ (V x : TangentBundle I M))) :
    ContMDiff (I.transContinuousLinearEquiv e) (I.transContinuousLinearEquiv e).tangent n
      (fun x ↦ (⟨x, e (V x)⟩ : TangentBundle (I.transContinuousLinearEquiv e) M)) := by
  -- The section for the new model is the old section, followed by the tangent map of the
  -- identity of `M` from `I` to `I.transContinuousLinearEquiv e`, whose derivative is `e`.
  have hid : ContMDiff (I.transContinuousLinearEquiv e) I n (id : M → M) :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm.contMDiff
  have htan : ContMDiff I.tangent (I.transContinuousLinearEquiv e).tangent n
      (tangentMap I (I.transContinuousLinearEquiv e) (id : M → M)) :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ⊤) I M e).contMDiff
      |>.contMDiff_tangentMap le_top
  convert htan.comp (hV.comp hid) using 1
  funext x
  simp only [Function.comp_apply, id_eq, tangentMap,
    ModelWithCorners.mfderiv_id_transContinuousLinearEquiv]
  -- The remaining casts `tangentSpaceCastModel` between tangent and model spaces are the identity
  -- by definition, and Mathlib gives no rewriting lemmas for them.
  rfl

variable [I.Boundaryless] in
/-- **`zeroDet` is invariant under a linear change of model coordinates.** On a boundaryless
manifold, the vertical derivative of `x ↦ e (V x)` for the model `I.transContinuousLinearEquiv e`
has the same determinant as that of `V` for `I`. -/
@[simp]
theorem zeroDet_transContinuousLinearEquiv (e : E ≃L[𝕜] F) (V : (x : M) → TangentSpace I x)
    (p : M) :
    zeroDet (I.transContinuousLinearEquiv e)
        (fun x ↦ (e (V x) : TangentSpace (I.transContinuousLinearEquiv e) x)) p =
      zeroDet I V p := by
  refine (zeroDet_eq_det_vectorFieldChartDerivative _ p).trans ?_
  rw [zeroDet_eq_det_vectorFieldChartDerivative,
    vectorFieldChartDerivative_transContinuousLinearEquiv]
  exact LinearMap.det_conj _ e.toLinearEquiv

end General

section Real

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The index of a zero is invariant under a linear change of model coordinates.** On a
boundaryless real manifold, `x ↦ e (V x)` has for the model `I.transContinuousLinearEquiv e` the
same index at `p` as `V` has for `I`. -/
@[simp]
theorem zeroSign_transContinuousLinearEquiv (e : E ≃L[ℝ] F) (V : (x : M) → TangentSpace I x)
    (p : M) :
    zeroSign (I.transContinuousLinearEquiv e)
        (fun x ↦ (e (V x) : TangentSpace (I.transContinuousLinearEquiv e) x)) p =
      zeroSign I V p := by
  have h := zeroDet_transContinuousLinearEquiv e V p
  rcases lt_or_ge 0 (zeroDet I V p) with hp | hp
  · exact (zeroSign_eq_one_iff.2 (h ▸ hp)).trans (zeroSign_eq_one_iff.2 hp).symm
  · exact (zeroSign_eq_neg_one_iff.2 (h ▸ hp)).trans (zeroSign_eq_neg_one_iff.2 hp).symm

end Real

end TauCeti
