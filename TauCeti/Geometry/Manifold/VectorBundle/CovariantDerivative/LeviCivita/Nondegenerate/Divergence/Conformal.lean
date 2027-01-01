/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
import TauCeti.LinearAlgebra.BilinearForm.Trace.Scaling

/-!
# Divergences under rescaling of a nondegenerate metric

Let `g` be a nondegenerate metric of any signature, `f` a nowhere vanishing function and `∇` a fixed
connection on the tangent bundle. The divergence of a field `b` of bilinear forms with respect to
`f g` and `∇` is `f⁻¹ div b`, where `div b` is the divergence with respect to `g` and `∇`.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.divergenceBilinearTensor_rescale`: for a fixed
  connection, the metric `f g` has divergence `f⁻¹ div b`.
-/

public section

open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- For a fixed connection, multiplying the metric by a nowhere vanishing function `f` divides the
divergence of a field of bilinear forms by `f`. For constant `f` the two metrics have the same
Levi-Civita connections. -/
@[simp]
theorem divergenceBilinearTensor_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) (x : M) :
    (g.rescale f hf hf0).divergenceBilinearTensor cov b x =
      (f x)⁻¹ • g.divergenceBilinearTensor cov b x := by
  ext w
  have hnd : (f x • (g x).toBilinForm).Nondegenerate := by
    rw [← g.toBilinForm_rescale f hf hf0]
    exact (g.rescale f hf hf0).nondegenerate x
  rw [smul_apply, divergenceBilinearTensor_apply, divergenceBilinearTensor_apply]
  simp only [toBilinForm_rescale]
  exact LinearMap.BilinForm.traceOf_smul_left (g.nondegenerate x) hnd _

end TauCeti.Manifold.ContMDiffNondegenerateMetric
