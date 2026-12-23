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
# Nondegenerate metrics on a normed space, and constant metrics on model spaces

On a real normed space `E`, viewed as a manifold modelled on itself, every tangent space is `E`
and the tangent-bundle trivializations are the identity. A field `b : E → (E →L[ℝ] E →L[ℝ] ℝ)` of
symmetric nondegenerate bilinear forms of class `C^k` is therefore a nondegenerate metric of
class `C^k` on `E`, and a single symmetric nondegenerate form `B` gives the constant metric.
These are the metrics written in global linear coordinates, such as the Minkowski metric
`−dt² + Σ dxᵢ²` and the constant weak metrics on Hilbert spaces.

The tangent-bundle trivializations of the model space `H` of a model with corners `I` on `E`, such
as a half-space or a quadrant, are the identity of `E` too. So `B` also gives a constant metric on
`H`, and the constant metrics are defined in this generality.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_model_space`: the chart metric at any
  point of `E` is the metric itself.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofContDiff`: the metric on `E` with coefficient
  field `b`, with `ofContDiff_apply`, `chartMetric_ofContDiff`, `signature_ofContDiff` and
  `isStrong_ofContDiff_iff`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.const`: the constant metric `B` on the model space
  of a model with corners, with the analogous lemmas.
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
  toContMDiffSection := ⟨b, contMDiff_section_model_space_iff.2 hb.contMDiff⟩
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

section Const

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The constant nondegenerate metric on the model space `H` of a model with corners `I` on `E`, for
instance on `E` itself, given by a symmetric nondegenerate continuous bilinear form `B` on `E`. It
has every regularity class `C^k`. -/
def const (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) : ContMDiffNondegenerateMetric (I := I) (M := H) k where
  toContMDiffSection := ⟨fun _ ↦ B, contMDiff_section_model_space_iff.2 contMDiff_const⟩
  symm _ := hsymm
  nondegenerate _ := hnd

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (hBsymm : B.toBilinForm.IsSymm)
  (hBnd : B.toBilinForm.Nondegenerate)

/-- The constant metric `B` pairs tangent vectors at every point by `B`. -/
@[simp]
theorem const_apply (x : H) (v w : TangentSpace I x) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k) x v w = B v w :=
  (rfl)

/-- In the chart at any point, the constant metric `B` is constantly `B` on the range of the
model. -/
@[simp]
theorem chartMetric_const (x₀ : H) {z : E} (hz : z ∈ Set.range I) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).chartMetric x₀ z =
      B := by
  ext u w
  rw [chartMetric_apply _ (by simpa using hz), ← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    trivializationAt_model_space_symmL, ← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    trivializationAt_model_space_symmL]
  exact const_apply B hBsymm hBnd _ u w

/-- The signature of the constant metric `B` at every point is the pair of inertia indices
of `B`. -/
theorem signature_const (x : H) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).signature x =
      (sigPos B.toBilinForm.toQuadraticMap, sigNeg B.toBilinForm.toQuadraticMap) :=
  Prod.ext (signature_fst _ x) (signature_snd _ x)

/-- The constant metric `B` is strong exactly when `B` is invertible as a map into the continuous
dual. -/
theorem isStrong_const_iff :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).IsStrong ↔
      B.IsInvertible :=
  -- `H` is nonempty, as it contains `I.symm 0`.
  (isStrong_iff _).trans ⟨fun h ↦ h (I.symm 0), fun h _ ↦ h⟩

end Const

end ContMDiffNondegenerateMetric

end TauCeti.Manifold
