/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

/-!
# Constant metrics on the model space of a model with corners

Let `I` be a model with corners on a real normed space `E`, with model space `H`, for instance the
half-space or the quadrant. Viewed as a manifold modelled on itself, `H` has the single chart `id`,
so its tangent-bundle trivializations are the identity of `E`. A symmetric nondegenerate form `B` on
`E` therefore gives a constant metric on `H`. For the identity model of a normed space this is
`TauCeti.Manifold.ContMDiffNondegenerateMetric.const`.

## Main definitions and results

* `TauCeti.Manifold.trivializationAt_corners_model_space_symmL`: the tangent-bundle trivializations
  of `H` are the identity, and `TauCeti.Manifold.contMDiffAt_section_corners_model_space_iff`: so a
  field of bilinear maps on `H` is a `C^n` section exactly when it is `C^n` as a map.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.constModel`: the constant metric `B` on `H`, with
  its values `constModel_apply` and its signature `signature_constModel`.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-- The tangent-bundle trivializations of the model space of a model with corners are the
identity. -/
theorem trivializationAt_corners_model_space_symmL {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    (x y : H) (v : E) : (trivializationAt E (TangentSpace I) x).symmL 𝕜 y v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by simp),
    tangentBundleCore_coordChange_model_space]
  -- `ContinuousLinearMap.id 𝕜 E v` is `v`, read in `E` and in `TangentSpace I y = E`.
  rfl

/-- On the model space of a model with corners, a field of bilinear maps on the tangent spaces is a
`C^n` section at a point exactly when it is `C^n` there as a map into the bilinear maps on `E`. -/
theorem contMDiffAt_section_corners_model_space_iff {𝕜 E H F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {b : ∀ x : H, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F} {x₀ : H} :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F)
        (E := fun x : H ↦ TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) x (b x)) x₀ ↔
      -- `show` reads `b x`, a bilinear map on `TangentSpace I x`, as one on `E`.
      ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F) n
        (fun x : H ↦ show E →L[𝕜] E →L[𝕜] F from b x) x₀ := by
  rw [Bundle.contMDiffAt_section_iff]
  refine Filter.EventuallyEq.contMDiffAt_iff (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simp
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_corners_model_space_symmL,
    ← Trivialization.symmL_apply (R := 𝕜) _ hy, trivializationAt_corners_model_space_symmL]
  -- Both sides are `b y v w`, read in `E` and in the tangent space `TangentSpace I y = E`.
  rfl

namespace ContMDiffNondegenerateMetric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {k : ℕ∞ω}

/-- The constant nondegenerate metric on the model space `H` of a model with corners `I` on `E`
given by a symmetric nondegenerate continuous bilinear form `B` on `E`. It has every regularity
class `C^k`. -/
def constModel (I : ModelWithCorners ℝ E H) (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) : ContMDiffNondegenerateMetric (I := I) (M := H) k where
  toContMDiffSection :=
    ⟨fun _ ↦ B, fun _ ↦ contMDiffAt_section_corners_model_space_iff.2 contMDiffAt_const⟩
  symm _ := hsymm
  nondegenerate _ := hnd

variable (I : ModelWithCorners ℝ E H) (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
  (hnd : B.toBilinForm.Nondegenerate)

/-- The constant metric `B` on the model space pairs tangent vectors at every point by `B`. -/
@[simp]
theorem constModel_apply (x : H) (v w : TangentSpace I x) :
    (constModel I B hsymm hnd : ContMDiffNondegenerateMetric (M := H) k) x v w = B v w :=
  (rfl)

/-- The signature of the constant metric `B` on the model space at every point is the pair of
inertia indices of `B`. -/
theorem signature_constModel (x : H) :
    (constModel I B hsymm hnd : ContMDiffNondegenerateMetric (M := H) k).signature x =
      (sigPos B.toBilinForm.toQuadraticMap, sigNeg B.toBilinForm.toQuadraticMap) :=
  Prod.ext (signature_fst _ x) (signature_snd _ x)

end ContMDiffNondegenerateMetric

end TauCeti.Manifold
