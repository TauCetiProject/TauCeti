/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Nondegenerate metrics on a normed space

On a real normed space `E`, viewed as a manifold modelled on itself, every tangent space is `E`
and the tangent-bundle trivializations are the identity. A field `b : E → (E →L[ℝ] E →L[ℝ] ℝ)` of
symmetric nondegenerate bilinear forms of class `C^k` is therefore a nondegenerate metric of
class `C^k` on `E`, and a single symmetric nondegenerate form `B` gives the constant metric.
These are the metrics written in global linear coordinates, such as the Minkowski metric
`−dt² + Σ dxᵢ²` and the constant weak metrics on Hilbert spaces.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_model_space`: the chart metric at any
  point of `E` is the metric itself.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofContDiff`: the metric on `E` with coefficient
  field `b`, with `ofContDiff_apply`, `chartMetric_ofContDiff`, `signature_ofContDiff` and
  `isStrong_ofContDiff_iff`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.const`: the constant metric `B`, with the
  analogous lemmas.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

/-- On a normed space, the chart metric at any point is the metric itself. -/
theorem chartMetric_model_space (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k)
    (x₀ z : E) : g.chartMetric x₀ z = g z := by
  ext u w
  rw [chartMetric_apply _ (by simp), ← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    trivializationAt_model_space_symmL, ← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    trivializationAt_model_space_symmL]
  have hz : (extChartAt 𝓘(ℝ, E) x₀).symm z = z := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id]
  -- Every tangent space `TangentSpace 𝓘(ℝ, E) y` is `E`, so the values of `g` have one type.
  exact congrArg (fun y ↦ (show E →L[ℝ] E →L[ℝ] ℝ from g y) u w) hz

/-- The nondegenerate metric of class `C^k` on a normed space `E` whose value at `x` is `b x`, for
a `C^k` field `b` of symmetric nondegenerate continuous bilinear forms on `E`. -/
def ofContDiff (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiff ℝ k b)
    (hsymm : ∀ x, (b x).toBilinForm.IsSymm) (hnd : ∀ x, (b x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k where
  toContMDiffSection := ⟨b, contMDiff_section_model_space_iff.2 hb⟩
  symm := hsymm
  nondegenerate := hnd

variable (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiff ℝ k b)
  (hsymm : ∀ x, (b x).toBilinForm.IsSymm) (hnd : ∀ x, (b x).toBilinForm.Nondegenerate)

/-- The metric `ofContDiff b` pairs tangent vectors at `x` by `b x`. -/
@[simp]
theorem ofContDiff_apply (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ofContDiff b hb hsymm hnd x v w = b x v w :=
  (rfl)

/-- In the chart at any point, the metric `ofContDiff b` is the field `b` itself. -/
@[simp]
theorem chartMetric_ofContDiff (x₀ z : E) :
    (ofContDiff b hb hsymm hnd).chartMetric x₀ z = b z :=
  chartMetric_model_space _ x₀ z

/-- The signature of `ofContDiff b` at `x` is the pair of inertia indices of `b x`. -/
theorem signature_ofContDiff (x : E) :
    (ofContDiff b hb hsymm hnd).signature x =
      (sigPos (b x).toBilinForm.toQuadraticMap, sigNeg (b x).toBilinForm.toQuadraticMap) :=
  Prod.ext (signature_fst _ x) (signature_snd _ x)

/-- The metric `ofContDiff b` is strong exactly when every form `b x` is invertible as a map into
the continuous dual. -/
theorem isStrong_ofContDiff_iff :
    (ofContDiff b hb hsymm hnd).IsStrong ↔ ∀ x, (b x).IsInvertible :=
  isStrong_iff _

/-- The constant nondegenerate metric on a normed space `E` given by a symmetric nondegenerate
continuous bilinear form `B` on `E`. It has every regularity class `C^k`. -/
def const (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k :=
  ofContDiff (fun _ ↦ B) contDiff_const (fun _ ↦ hsymm) (fun _ ↦ hnd)

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (hBsymm : B.toBilinForm.IsSymm)
  (hBnd : B.toBilinForm.Nondegenerate)

/-- The constant metric `B` pairs tangent vectors at every point by `B`. -/
@[simp]
theorem const_apply (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (M := E) k) x v w = B v w :=
  (rfl)

/-- In the chart at any point, the constant metric `B` is constantly `B`. -/
@[simp]
theorem chartMetric_const (x₀ z : E) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (M := E) k).chartMetric x₀ z = B :=
  chartMetric_ofContDiff _ _ _ _ x₀ z

/-- The signature of the constant metric `B` at every point is the pair of inertia indices
of `B`. -/
theorem signature_const (x : E) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (M := E) k).signature x =
      (sigPos B.toBilinForm.toQuadraticMap, sigNeg B.toBilinForm.toQuadraticMap) :=
  signature_ofContDiff _ _ _ _ x

/-- The constant metric `B` is strong exactly when `B` is invertible as a map into the continuous
dual. -/
theorem isStrong_const_iff :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (M := E) k).IsStrong ↔ B.IsInvertible :=
  (isStrong_ofContDiff_iff _ _ _ _).trans ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end ContMDiffNondegenerateMetric

end TauCeti.Manifold
