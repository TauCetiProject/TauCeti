/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Local isometry from the exponential pullback metric

Where a smooth Riemannian metric agrees with the exponential pullback, the original
exponential is a local Riemannian isometry on the corresponding open set of the metric copy.

## Main results

* `isLocalRiemannianIsometry_riemannianExp_withMetric`: the original exponential on the metric copy.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Manifold Metric Set TopologicalSpace TauCeti.WithMetric
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {p : M} {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞
  (TangentSpace I p) (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x)}

local notation "J" => 𝓘(ℝ, TangentSpace I p)
local notation "X" => WithMetric G

/-- On an open set where the metric agrees with the exponential pullback, the original
exponential is a local Riemannian isometry from the metric copy. -/
theorem isLocalRiemannianIsometry_riemannianExp_withMetric {U : Opens X}
    (hG : ∀ x ∈ U, G.inner (ofWithMetric x) = riemannianExpPullbackMetric I M p (ofWithMetric x)) :
    IsLocalRiemannianIsometry J I
      ((riemannianExp I M p ∘ ofWithMetric) ∘ (Subtype.val : U → X)) := by
  have hdom : ofWithMetric '' (U : Set X) ⊆ expDomain I M p :=
    subset_expDomain_of_eqOn_expPullback p (by rintro _ ⟨x, hx, rfl⟩; exact hG x hx)
  have hsm : ContMDiffOn J I ∞ (riemannianExp I M p ∘ (ofWithMetric : X → TangentSpace I p)) U :=
    ((contMDiffOn_riemannianExp p).of_le (by simp)).comp contMDiff_ofWithMetric.contMDiffOn
      (fun x hx ↦ hdom ⟨x, hx, rfl⟩)
  have hInner (x : X) (hx : x ∈ U) (v w : TangentSpace J x) :
      (WithMetric.metric G).inner x v w =
        inner ℝ (mfderiv J I (riemannianExp I M p ∘ ofWithMetric) x v)
          (mfderiv J I (riemannianExp I M p ∘ ofWithMetric) x w) := by
    rw [WithMetric.metric_inner, hG x hx, mfderiv_comp_ofWithMetric]
    exact riemannianExpPullbackMetric_apply p x.ofWithMetric _ _
  have hIso := (WithMetric.metric G).isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq U
    (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq hsm hInner
  exact ((WithMetric.metric G).riemannianBundle_restrictOpenTangentSpace_eq U).symm ▸ hIso

end TauCeti.Manifold
