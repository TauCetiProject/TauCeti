/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.SampledSmoothApproximation
public import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Smooth representative of a free loop

Every free loop on a compact Riemannian manifold is freely homotopic to a smooth loop. We use
TauCeti's sampled smooth approximation on the one-point family.
-/

public section

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- Every free loop on a compact Riemannian manifold is freely homotopic to a smooth loop. -/
theorem exists_smooth_loop_joined (γ : C(Circle, M)) :
    ∃ γ' : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ' ∘ Circle.exp) ∧ Joined γ γ' := by
  let f : C(Unit, C(Circle, M)) := ContinuousMap.const Unit γ
  obtain ⟨N, _, hfamily⟩ :=
    TauCeti.Manifold.exists_smoothLoopFamily_dist_lt_homotopicRel (I := I) (M := M)
      (f := f) (ε := 1) one_pos
  obtain ⟨g, hgsmooth, -, -, -, hghom⟩ := hfamily N le_rfl
  -- Precompose the uncurried homotopy with the section `z ↦ ((), z)`.
  let e : C(Circle, Unit × Circle) :=
    ContinuousMap.prodMk (ContinuousMap.const Circle ()) (ContinuousMap.id Circle)
  have hf : f.uncurry.comp e = γ := by
    ext z
    simp [f, e]
  have hg : g.uncurry.comp e = g () := by
    ext z
    simp [e]
  have hhom : γ.Homotopic (g ()) := by
    obtain ⟨H⟩ := hghom.homotopic
    have H' : (f.uncurry.comp e).Homotopic (g.uncurry.comp e) :=
      ⟨H.compContinuousMap e⟩
    simpa [hf, hg] using H'
  have hjoined : Joined γ (g ()) := (ContinuousMap.homotopic_iff_joined).1 hhom
  exact ⟨g (), hgsmooth (), hjoined⟩

end TauCeti.Manifold.Synge
