/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Variation

/-!
# Transverse derivatives of a nondegenerate metric along a variation

Let `F : ℝ → ℝ → M` be a two-parameter family of points, whose first argument is the variation
parameter `s` and whose second argument is the curve parameter `t`, and let `∇` be a connection
compatible with a nondegenerate metric `g` of any signature, of class `C^k` with `k ≠ 0`. This file
records two pointwise derivative formulas, valid where the family is `C²`:

* `∂/∂s g(∂_t F, ∂_t F) = 2 g(D_t ∂_s F, ∂_t F)`, for a torsion-free `∇`;
* `d/dt g(V, γ') = g(D_t V, γ') + g(V, D_t γ')` for the variation field `V` of `γ = F 0`.

They are the special cases for `g` of the formulas for a bilinear pairing in
`AlongCurve/Variation.lean`, and the pointwise content of the Gauss lemma for the exponential map
of `∇` and of the first variation of the energy `½ ∫ g(γ', γ')`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.hasDerivAt_apply_curveVelocity_self`: the transverse derivative of
  `g(∂_t F, ∂_t F)`.
* `IsMetricCompatible.hasDerivAt_apply_variationField_curveVelocity`: the product rule for the
  variation field against the velocity.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
* `TauCeti.Geometry.Manifold.Riemannian.VariationField`: the two formulas for a Riemannian metric.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {F : ℝ → ℝ → M} {s t : ℝ}

/-- **The transverse derivative of the squared speed.** Where a two-parameter family `F` is `C²`,
the derivative in the first parameter of `g(∂_t F, ∂_t F)` is `2 g(D_t ∂_s F, ∂_t F)`, for a
Levi-Civita connection of the nondegenerate metric `g`. -/
theorem IsLeviCivitaConnection.hasDerivAt_apply_curveVelocity_self
    (h : g.IsLeviCivitaConnection cov) (hk : k ≠ 0)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t)) :
    HasDerivAt (fun q ↦ g (F q t) (curveVelocity I (F q) t) (curveVelocity I (F q) t))
      (2 * g (F s t) (alongCurve cov (F s) (fun r ↦ curveVelocity I (fun q ↦ F q r) s) t)
        (curveVelocity I (F s) t)) s :=
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  CovariantDerivative.hasDerivAt_apply_curveVelocity_self
    (fun _ _ hY hZ ↦ g.mdifferentiableAt_apply hk hY hZ)
    (fun _ _ hY hZ v ↦ h.isMetricCompatible.mvfderiv_eq hY hZ v)
    (g.apply_comm (F s t)) h.isTorsionFree hF

/-- **The product rule for the variation field against the velocity.** Where the family `F` is `C²`
at `(0, t)`, the derivative at `t` of `g(V, γ')` along the central curve `γ = F 0` is
`g(D_t V, γ') + g(V, D_t γ')`, for the variation field `V` and a connection compatible with the
nondegenerate metric `g`. -/
theorem IsMetricCompatible.hasDerivAt_apply_variationField_curveVelocity
    (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun r ↦ g (F 0 r) (variationField I F r) (curveVelocity I (F 0) r))
      (g (F 0 t) (alongCurve cov (F 0) (variationField I F) t) (curveVelocity I (F 0) t) +
        g (F 0 t) (variationField I F t) (acceleration cov (F 0) t)) t :=
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  CovariantDerivative.hasDerivAt_apply_variationField_curveVelocity
    (fun _ _ hY hZ ↦ g.mdifferentiableAt_apply hk hY hZ)
    (fun _ _ hY hZ v ↦ h.mvfderiv_eq hY hZ v) hF

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
