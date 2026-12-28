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
# Nondegenerate metrics on the model space of a model with corners

Let `I` be a model with corners on a real normed space `E`, with model space `H`: for instance
`H = E` itself, a half-space or a quadrant. Every tangent space of `H` is `E` and the tangent-bundle
trivializations are the identity. A field `b : H → (E →L[ℝ] E →L[ℝ] ℝ)` of symmetric nondegenerate
bilinear forms of class `C^k` is therefore a nondegenerate metric of class `C^k` on `H`, and a
single symmetric nondegenerate form `B` gives the constant metric. These are the metrics written in
global linear coordinates, such as the Minkowski metric `−dt² + Σ dxᵢ²` and the constant weak
metrics on Hilbert spaces.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_model_space`: the chart metric at any
  point of `H` is the metric itself, read through `I`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofContMDiff`: the metric on `H` with coefficient
  field `b`, with `ofContMDiff_apply`, `chartMetric_ofContMDiff`, `signature_ofContMDiff` and
  `isStrong_ofContMDiff_iff`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.const`: the constant metric `B`, with the analogous
  lemmas.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

/-- On the model space of a model with corners `I`, the chart metric at any point is the metric
itself, read through `I`. Off the range of `I` this holds as well: there both sides are the metric
at the point `I.symm z` of `H`. -/
theorem chartMetric_model_space (g : ContMDiffNondegenerateMetric (I := I) (M := H) k)
    (x₀ : H) (z : E) : g.chartMetric x₀ z = g (I.symm z) := by
  have hz : (extChartAt I x₀).symm z = I.symm z := by simp
  ext u w
  rw [chartMetric_def, hz, inCoordinates_apply _ _ (by simp),
    ← Trivialization.symmL_apply (R := ℝ) _ (by simp), trivializationAt_model_space_symmL,
    ← Trivialization.symmL_apply (R := ℝ) _ (by simp), trivializationAt_model_space_symmL]
  -- Both sides are now `g (I.symm z) u w`; the tangent spaces of `H` are `E` by definition.
  rfl

/-- The nondegenerate metric of class `C^k` on the model space `H` of a model with corners on `E`,
for instance on `E` itself, whose value at `x` is `b x`, for a `C^k` field `b` of symmetric
nondegenerate continuous bilinear forms on `E`. -/
def ofContMDiff (b : H → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContMDiff I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) k b)
    (hsymm : ∀ x, (b x).toBilinForm.IsSymm) (hnd : ∀ x, (b x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I) (M := H) k where
  toContMDiffSection := ⟨b, contMDiff_section_model_space_iff.2 hb⟩
  symm := hsymm
  nondegenerate := hnd

section OfContMDiff

variable (b : H → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContMDiff I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) k b)
  (hsymm : ∀ x, (b x).toBilinForm.IsSymm) (hnd : ∀ x, (b x).toBilinForm.Nondegenerate)

/-- The metric `ofContMDiff b` pairs tangent vectors at `x` by `b x`. -/
@[simp]
theorem ofContMDiff_apply (x : H) (v w : TangentSpace I x) :
    ofContMDiff b hb hsymm hnd x v w = b x v w :=
  (rfl)

/-- In the chart at any point, the metric `ofContMDiff b` is the field `b` itself, read through the
model with corners. -/
@[simp]
theorem chartMetric_ofContMDiff (x₀ : H) (z : E) :
    (ofContMDiff b hb hsymm hnd).chartMetric x₀ z = b (I.symm z) :=
  chartMetric_model_space _ x₀ z

/-- The signature of `ofContMDiff b` at `x` is the pair of inertia indices of `b x`. -/
theorem signature_ofContMDiff (x : H) :
    (ofContMDiff b hb hsymm hnd).signature x =
      (sigPos (b x).toBilinForm.toQuadraticMap, sigNeg (b x).toBilinForm.toQuadraticMap) :=
  Prod.ext (signature_fst _ x) (signature_snd _ x)

/-- The metric `ofContMDiff b` is strong exactly when every form `b x` is invertible as a map into
the continuous dual. -/
theorem isStrong_ofContMDiff_iff :
    (ofContMDiff b hb hsymm hnd).IsStrong ↔ ∀ x, (b x).IsInvertible :=
  isStrong_iff _

end OfContMDiff

section Const

/-- The constant nondegenerate metric on the model space `H` of a model with corners `I` on `E`, for
instance on `E` itself, given by a symmetric nondegenerate continuous bilinear form `B` on `E`. It
has every regularity class `C^k`. -/
def const (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) : ContMDiffNondegenerateMetric (I := I) (M := H) k :=
  ofContMDiff (fun _ ↦ B) contMDiff_const (fun _ ↦ hsymm) fun _ ↦ hnd

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (hBsymm : B.toBilinForm.IsSymm)
  (hBnd : B.toBilinForm.Nondegenerate)

/-- The constant metric `B` pairs tangent vectors at every point by `B`. -/
@[simp]
theorem const_apply (x : H) (v w : TangentSpace I x) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k) x v w = B v w :=
  ofContMDiff_apply ..

/-- In the chart at any point, the constant metric `B` is constantly `B`. -/
@[simp]
theorem chartMetric_const (x₀ : H) (z : E) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).chartMetric x₀ z =
      B :=
  chartMetric_ofContMDiff _ _ _ _ x₀ z

/-- The signature of the constant metric `B` at every point is the pair of inertia indices
of `B`. -/
theorem signature_const (x : H) :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).signature x =
      (sigPos B.toBilinForm.toQuadraticMap, sigNeg B.toBilinForm.toQuadraticMap) :=
  signature_ofContMDiff _ _ _ _ x

/-- The constant metric `B` is strong exactly when `B` is invertible as a map into the continuous
dual. -/
theorem isStrong_const_iff :
    (const B hBsymm hBnd : ContMDiffNondegenerateMetric (I := I) (M := H) k).IsStrong ↔
      B.IsInvertible :=
  -- `H` is nonempty, as it contains `I.symm 0`.
  (isStrong_ofContMDiff_iff ..).trans ⟨fun h ↦ h (I.symm 0), fun h _ ↦ h⟩

end Const

end ContMDiffNondegenerateMetric

end TauCeti.Manifold
