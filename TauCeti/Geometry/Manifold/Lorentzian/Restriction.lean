/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.OpensModelSpace
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

/-!
# Lorentzian metrics on open submanifolds

The restriction of a Lorentzian metric `g` of class `C^k` on `M` to an open submanifold `U` is
again Lorentzian, because restricting a nondegenerate metric keeps its signature
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_restrictOpenTangentSpace`). On an open
subset of a normed space, a `C^k` field of Lorentzian forms is a Lorentzian metric; this is how a
metric is given by its components in a coordinate domain.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.restrictOpenTangentSpace`: the restriction of a Lorentzian
  metric to an open submanifold, with
  `TauCeti.Manifold.LorentzianMetric.restrictOpenTangentSpace_apply`.
* `TauCeti.Manifold.LorentzianMetric.ofContDiffOn`: the Lorentzian metric on an open subset of a
  normed space with a given field of components, with
  `TauCeti.Manifold.LorentzianMetric.ofContDiffOn_apply`.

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

/-! ### Metrics given by components on an open subset of a normed space -/

/-- The Lorentzian metric of class `C^k` on an open subset `U` of a normed space `E` whose value at
`x` is `b x`, for a field `b` of continuous bilinear forms on `E` that is `C^k` on `U` and
Lorentzian at the points of `U`. -/
def ofContDiffOn (U : Opens E) (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
    (hL : ∀ x ∈ U, (b x).toBilinForm.IsLorentzian) : LorentzianMetric 𝓘(ℝ, E) U k :=
  ⟨.ofContDiffOn U b hb (fun x hx ↦ (hL x hx).isSymm) fun x hx ↦ (hL x hx).nondegenerate, by
    rw [ContMDiffNondegenerateMetric.isLorentzian_iff_signature]
    intro x
    rw [ContMDiffNondegenerateMetric.signature_ofContDiffOn, (hL x x.property).sigNeg_eq_one]⟩

variable (U : Opens E) (b : E → E →L[ℝ] E →L[ℝ] ℝ) (hb : ContDiffOn ℝ k b U)
  (hL : ∀ x ∈ U, (b x).toBilinForm.IsLorentzian)

/-- The underlying nondegenerate metric of `ofContDiffOn U b` is the one with components `b`. -/
@[simp]
theorem val_ofContDiffOn :
    (ofContDiffOn U b hb hL).val = .ofContDiffOn U b hb (fun x hx ↦ (hL x hx).isSymm)
      fun x hx ↦ (hL x hx).nondegenerate :=
  (rfl)

/-- The metric `ofContDiffOn U b` pairs tangent vectors at `x` by `b x`. -/
@[simp]
theorem ofContDiffOn_apply (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ofContDiffOn U b hb hL x v w = b x v w := by
  rw [← val_apply, val_ofContDiffOn, ContMDiffNondegenerateMetric.ofContDiffOn_apply]

end TauCeti.Manifold.LorentzianMetric
