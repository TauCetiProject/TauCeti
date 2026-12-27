/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The flat connection on a normed space

The flat connection on the tangent bundle of a normed space is the Fréchet derivative of vector
fields. As a covariant derivative has unspecified values on vector fields that are not
differentiable, flatness is the hypothesis that `cov V x v = fderiv 𝕜 V x v` for `V` differentiable
at `x`. No metric is involved; the Levi-Civita connection of a constant metric is an example, by
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.eq_fderiv_of_forall_apply_eq`.

## Main results

* `CovariantDerivative.contMDiffCovariantDerivative_of_eq_fderiv`: the flat connection is of
  class `C^n` for every `n`.
-/

public section

open TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {cov : CovariantDerivative 𝓘(𝕜, E) E (fun x : E ↦ TangentSpace 𝓘(𝕜, E) x)}

/-- **The flat connection on a normed space is of class `C^n`** for every `n`. -/
theorem contMDiffCovariantDerivative_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (n : ℕ∞ω) :
    ContMDiffCovariantDerivative cov n where
  contMDiff := ⟨fun {V} hV ↦ by
    have hV' : ContDiff 𝕜 (n + 1) V := contMDiff_vectorSpace_iff_contDiff.1 (contMDiffOn_univ.1 hV)
    have hcovV : cov V = fderiv 𝕜 V := funext fun x ↦ ContinuousLinearMap.ext fun v ↦
      hcov V x v (hV'.differentiable (by simp) x)
    rw [hcovV]
    simpa only [tangentEndomorphismOfModel_apply] using (tangentEndomorphismOfModel (fderiv 𝕜 V)
      (hV'.fderiv_right le_rfl)).contMDiff.contMDiffOn⟩

end CovariantDerivative

end
