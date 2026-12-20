/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Surface.Rigidity
import TauCeti.Geometry.Manifold.Riemannian.Comparison.BonnetMyers
import TauCeti.Geometry.RicciFlow.Soliton.Scalar.Nonnegativity

/-!
# Complete two-dimensional gradient shrinking solitons

Positive scalar curvature at one point gives a uniform positive Ricci lower bound by the
surface soliton conservation laws. Bonnet–Myers then gives compactness, and compact surface
rigidity identifies the sectional curvature with the shrinking rate and gives the corresponding
Bonnet–Myers diameter bound. Scalar curvature is nonnegative for complete gradient shrinkers,
so the other case has zero sectional curvature.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.50.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {f : M → ℝ} {ρ : ℝ}

local notation "∇" => leviCivitaConnection I M

/-- A complete shrinking surface with positive scalar curvature at one point is compact. -/
theorem compactSpace_of_surface_shrinker_of_scalarCurvature_pos
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (p : M) (hp : 0 < ∇.scalarCurvature p) : CompactSpace M := by
  let : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold I
  obtain ⟨κ, hκ, hRic⟩ :=
    exists_pos_ricci_lower_bound_of_surface_soliton hn (hsol.contMDiff hf) hsol hρ p hp
  exact compactSpace_of_pos_mul_norm_sq_le_ricciTensor (I := I) hκ
    (by simp [hn]) hRic

/-- A complete shrinking surface of positive scalar curvature somewhere has constant
sectional curvature equal to the shrinking rate. -/
theorem hasSectionalCurvatureAt_of_surface_shrinker_of_scalarCurvature_pos
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (p : M) (hp : 0 < ∇.scalarCurvature p) (x : M) :
    ∇.HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) x ρ := by
  let : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold I
  have := compactSpace_of_surface_shrinker_of_scalarCurvature_pos hn hρ hf hsol p hp
  exact hasSectionalCurvatureAt_of_compact_surface_soliton hn hρ hf hsol x

/-- The diameter of a complete shrinking surface with positive scalar curvature at one point
is at most `π / √ρ`, where `ρ` is the shrinking rate. -/
theorem diam_le_of_surface_shrinker_of_scalarCurvature_pos
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (p : M) (hp : 0 < ∇.scalarCurvature p) :
    Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt ρ := by
  let : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold I
  apply diam_le_pi_div_sqrt_of_le_ricciTensor (I := I) hρ (by simp [hn])
  intro x v
  rw [(hasSectionalCurvatureAt_of_surface_shrinker_of_scalarCurvature_pos hn hρ hf hsol p hp
    x).ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I)]
  norm_num [TauCeti.finrank_tangentSpace, hn, LinearMap.smul_apply, innerₗ_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]

/-- A complete shrinking surface is flat or compact with constant positive sectional
curvature. The potential in the compact branch is constant. -/
theorem hasSectionalCurvatureAt_zero_or_compactSpace_of_surface_shrinker
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ) :
    (∀ x : M, ∇.HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) x 0) ∨
      (CompactSpace M ∧ (∃ c, ∀ x, f x = c) ∧
        ∀ x : M, ∇.HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) x ρ) := by
  let : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold I
  by_cases h : ∃ p : M, 0 < ∇.scalarCurvature p
  · obtain ⟨p, hp⟩ := h
    have hcompact := compactSpace_of_surface_shrinker_of_scalarCurvature_pos hn hρ hf hsol p hp
    exact Or.inr ⟨hcompact, exists_const_potential_of_compact_surface_soliton hn hρ hf hsol,
      hasSectionalCurvatureAt_of_compact_surface_soliton hn hρ hf hsol⟩
  · refine Or.inl fun x ↦ ?_
    have hR := le_antisymm (le_of_not_gt fun hx ↦ h ⟨x, hx⟩)
      (hsol.scalarCurvature_nonneg hf hρ x)
    simpa [hR] using ∇.hasSectionalCurvatureAt_scalarCurvature_div_two
      (isMetricCompatible_leviCivitaConnection I) (x := x)
      (by rw [TauCeti.finrank_tangentSpace, hn])

end TauCeti.Manifold
