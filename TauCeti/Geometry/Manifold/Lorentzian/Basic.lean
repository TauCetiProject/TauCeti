/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic

/-!
# Lorentzian metrics

`LorentzianMetric` specializes `ContMDiffNondegenerateMetric` to negative inertia index one
using the signature API. The theorem `isLorentzianMetric_iff` identifies this condition with
`LinearMap.BilinForm.IsLorentzian` on every tangent fibre.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

section

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- A nondegenerate metric is Lorentzian if its negative inertia index is one at every point. -/
abbrev ContMDiffNondegenerateMetric.IsLorentzian : Prop :=
  ∀ x, (g.signature x).2 = 1

/-- A nondegenerate metric is Lorentzian exactly when each tangent bilinear form is Lorentzian. -/
theorem isLorentzianMetric_iff : g.IsLorentzian ↔ ∀ x, (g x).toBilinForm.IsLorentzian := by
  constructor
  · intro h x
    have hx : (g.signature x).2 = 1 := h x
    exact ⟨g.symm x, g.nondegenerate x, (g.signature_snd x).symm.trans hx⟩
  · intro h x
    exact (g.signature_snd x).trans (h x).sigNeg_eq_one

end

/-- A `C^k` Lorentzian metric is a nondegenerate metric of negative index one.
Omitting `k` gives a smooth Lorentzian metric. -/
abbrev LorentzianMetric (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ∞ω := ∞) :=
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k // g.IsLorentzian}


/-- The tangent bilinear form of a Lorentzian metric is Lorentzian at every point. -/
theorem LorentzianMetric.isLorentzian (g : LorentzianMetric I M k) (x : M) :
    ((g : ContMDiffNondegenerateMetric (I := I) (M := M) k) x).toBilinForm.IsLorentzian := by
  exact (isLorentzianMetric_iff g.val).mp g.property x

end TauCeti.Manifold
