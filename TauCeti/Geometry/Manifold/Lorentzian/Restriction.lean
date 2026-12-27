/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

/-!
# Lorentzian metrics on open submanifolds

The restriction of a Lorentzian metric `g` of class `C^k` on `M` to an open submanifold `U` is
again Lorentzian, because restricting a nondegenerate metric keeps its signature
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_restrictOpenTangentSpace`).

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.restrictOpenTangentSpace`: the restriction of a Lorentzian
  metric to an open submanifold, with
  `TauCeti.Manifold.LorentzianMetric.restrictOpenTangentSpace_apply`.

## Main results

* `TauCeti.Manifold.LorentzianMetric.apply_mfderiv_subtype_val`: the inclusion of an open
  submanifold pulls the metric back to its restriction.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

/-- The restriction of a Lorentzian metric of class `C^k` to an open submanifold `U`: at `x ∈ U`
it pairs tangent vectors as the ambient metric does, through the canonical identification of
`T_x U` with `T_x M`. -/
def restrictOpenTangentSpace (g : LorentzianMetric I M k) (U : Opens M) :
    LorentzianMetric I U k :=
  ⟨g.val.restrictOpenTangentSpace U, by
    rw [ContMDiffNondegenerateMetric.isLorentzian_iff_signature]
    intro x
    rw [ContMDiffNondegenerateMetric.signature_restrictOpenTangentSpace]
    exact g.val.isLorentzian_iff_signature.mp g.property x⟩

/-- The restricted Lorentzian metric has the restricted nondegenerate metric as underlying
metric. -/
@[simp]
theorem val_restrictOpenTangentSpace (g : LorentzianMetric I M k) (U : Opens M) :
    (g.restrictOpenTangentSpace U).val = g.val.restrictOpenTangentSpace U :=
  (rfl)

/-- The restricted Lorentzian metric is the ambient metric under the canonical tangent-space
identification. -/
@[simp]
theorem restrictOpenTangentSpace_apply (g : LorentzianMetric I M k) (U : Opens M) (x : U)
    (v w : TangentSpace I x) :
    g.restrictOpenTangentSpace U x v w =
      g x (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  rw [← val_apply, val_restrictOpenTangentSpace,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, val_apply]

/-- The inclusion of an open submanifold `U` pulls `g` back to its restriction to `U`; this is
`TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_mfderiv_subtype_val` for Lorentzian
metrics. -/
theorem apply_mfderiv_subtype_val (g : LorentzianMetric I M k) (U : Opens M) (x : U)
    (v w : TangentSpace I x) :
    g x (mfderiv I I (Subtype.val : U → M) x v) (mfderiv I I (Subtype.val : U → M) x w) =
      g.restrictOpenTangentSpace U x v w := by
  rw [← val_apply g x, ContMDiffNondegenerateMetric.apply_mfderiv_subtype_val,
    ← val_restrictOpenTangentSpace, val_apply]

end TauCeti.Manifold.LorentzianMetric
