/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Nondegenerate metrics on an open subset of a normed space

On an open subset `U` of a real normed space `E`, viewed as a manifold modelled on `E`, every
tangent space is `E` and the tangent-bundle trivializations are the identity. A field
`b : E → (E →L[ℝ] E →L[ℝ] ℝ)` of bilinear forms that is `C^k` on `U`, and symmetric and
nondegenerate at every point of `U`, is therefore a nondegenerate metric of class `C^k` on `U`.
This is how a metric is given by its components in a coordinate domain. It is `C^{n,α}` near a point
of `U` exactly when `b` is.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofContDiffOn`: the metric on `U` with coefficient
  field `b`, with `ofContDiffOn_apply` and `signature_ofContDiffOn`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isHolderAt_ofContDiffOn_iff`: its Hölder class
  near a point is that of `b`.
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold NNReal

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} (U : Opens E)

/-- The nondegenerate metric of class `C^k` on an open subset `U` of a normed space `E` whose value
at `x` is `b x`, for a field `b` of continuous bilinear forms on `E` that is `C^k` on `U` and
symmetric and nondegenerate at the points of `U`. -/
def ofContDiffOn (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
    (hsymm : ∀ x ∈ U, (b x).toBilinForm.IsSymm) (hnd : ∀ x ∈ U, (b x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) k where
  toContMDiffSection := ⟨fun x ↦ b x, fun x ↦ contMDiffAt_section_opens_model_space_iff.2 <|
    (hb.contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x (contMDiff_subtypeVal x)⟩
  symm x := hsymm x x.property
  nondegenerate x := hnd x x.property

variable (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
  (hsymm : ∀ x ∈ U, (b x).toBilinForm.IsSymm) (hnd : ∀ x ∈ U, (b x).toBilinForm.Nondegenerate)

/-- The metric `ofContDiffOn U b` pairs tangent vectors at `x` by `b x`. -/
@[simp]
theorem ofContDiffOn_apply (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ofContDiffOn U b hb hsymm hnd x v w = b x v w :=
  (rfl)

/-- The signature of `ofContDiffOn U b` at `x` is the pair of inertia indices of `b x`. -/
theorem signature_ofContDiffOn (x : U) :
    (ofContDiffOn U b hb hsymm hnd).signature x =
      (sigPos (b x).toBilinForm.toQuadraticMap, sigNeg (b x).toBilinForm.toQuadraticMap) :=
  Prod.ext (signature_fst _ x) (signature_snd _ x)

/-- Read in the preferred trivialization at any point, the metric `ofContDiffOn U b` is `b`. -/
@[simp]
theorem inCoordinates_ofContDiffOn (x y : U) :
    (ofContDiffOn U b hb hsymm hnd).inCoordinates x y = b y := by
  have hy := mem_trivializationAt_opens_model_space_baseSet (𝕜 := ℝ) x y
  ext v w
  rw [inCoordinates_apply _ x hy, ← Trivialization.symmL_apply (R := ℝ) _ hy,
    ← Trivialization.symmL_apply (R := ℝ) _ hy, trivializationAt_opens_model_space_symmL,
    trivializationAt_opens_model_space_symmL]
  exact ofContDiffOn_apply U b hb hsymm hnd y v w

/-- The metric `ofContDiffOn U b` is `C^{n,α}` near `x ∈ U` exactly when its field `b` of
coefficients is `C^{n,α}` at `x`. -/
theorem isHolderAt_ofContDiffOn_iff {n : ℕ} {α : ℝ≥0} (x : U) :
    (ofContDiffOn U b hb hsymm hnd).IsHolderAt n α x ↔
      ContMDiffHolderAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n α b x := by
  have hread : (ofContDiffOn U b hb hsymm hnd).inCoordinates x = b ∘ (Subtype.val : U → E) :=
    funext fun y ↦ inCoordinates_ofContDiffOn U b hb hsymm hnd x y
  rw [isHolderAt_def, hread, contMDiffHolderAt_comp_subtypeVal_iff]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
