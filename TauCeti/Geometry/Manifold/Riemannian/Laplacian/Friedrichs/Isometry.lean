/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Friedrichs.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Transport
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Initial.Isometry
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The Friedrichs Laplacian commutes with isometries

Let `Δ_F` be the Friedrichs Laplacian of a smooth Riemannian manifold without boundary
(`TauCeti.Manifold.friedrichsNegLaplacian`). For a Riemannian isometry `Φ : M → N`, composition
with `Φ` is a unitary map `L²(N) → L²(M)`, which carries the initial Laplacian of `N` to that of
`M` (`TauCeti.Manifold.initialNegLaplacian_compMeasurePreserving`). Hence it carries the Friedrichs
Laplacian of `N` to that of `M`: it maps the graph of `Δ_F^N` onto that of `Δ_F^M`
(`TauCeti.Manifold.mem_graph_friedrichsNegLaplacian_compMeasurePreserving_iff`), so `f ∘ Φ` lies in
the domain of `Δ_F^M` exactly when `f` lies in that of `Δ_F^N`, and then
`Δ_F^M (f ∘ Φ) = (Δ_F^N f) ∘ Φ`
(`TauCeti.Manifold.friedrichsNegLaplacian_compMeasurePreserving`). In particular the isometries of
`M` act on `L²(M)` by unitary maps commuting with `Δ_F`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [SigmaCompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The Friedrichs Laplacian is natural under Riemannian isometries.** For a Riemannian isometry
`Φ : M → N`, `(f ∘ Φ, g ∘ Φ)` lies on the graph of the Friedrichs Laplacian of `M` exactly when
`(f, g)` lies on the graph of that of `N`. -/
theorem mem_graph_friedrichsNegLaplacian_compMeasurePreserving_iff
    (Φ : RiemannianIsometry I J M N) {f g : Lp ℂ 2 (riemannianVolume J N)} :
    (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume g) ∈
        (friedrichsNegLaplacian I M).graph ↔ (f, g) ∈ (friedrichsNegLaplacian J N).graph := by
  let V : Lp ℂ 2 (riemannianVolume J N) ≃ₗᵢ[ℂ] Lp ℂ 2 (riemannianVolume I M) :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ Φ.measurePreserving_riemannianVolume
      Φ.symm.measurePreserving_riemannianVolume (.of_forall Φ.apply_symm_apply)
  have hV (f : Lp ℂ 2 (riemannianVolume J N)) :
      V f = Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f :=
    Lp.compMeasurePreservingₗᵢEquiv_apply ..
  rw [friedrichsNegLaplacian_eq_friedrichsExtension, friedrichsNegLaplacian_eq_friedrichsExtension]
  simp only [← hV]
  refine LinearPMap.mem_graph_friedrichsExtension_map_iff
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian
    isSymmetricBoundedBelow_initialNegLaplacian dense_domain_initialNegLaplacian V fun f g ↦ ?_
  simp only [hV]
  constructor
  · intro h
    have hf := (compMeasurePreserving_mem_domain_initialNegLaplacian_iff Φ).1
      (LinearPMap.mem_domain_of_mem_graph h)
    have hg : initialNegLaplacian J N ⟨f, hf⟩ = g := V.injective <| by
      rw [hV, hV]
      exact (initialNegLaplacian_compMeasurePreserving Φ ⟨f, hf⟩).symm.trans
        ((initialNegLaplacian I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _) h rfl)
    exact hg ▸ LinearPMap.mem_graph _ ⟨f, hf⟩
  · intro h
    obtain ⟨f, rfl, rfl⟩ := (initialNegLaplacian J N).mem_graph_iff.1 h
    exact (initialNegLaplacian I M).mem_graph_iff.2
      ⟨_, rfl, initialNegLaplacian_compMeasurePreserving Φ f⟩

/-- Composition with a Riemannian isometry `Φ : M → N` maps the domain of the Friedrichs Laplacian
of `N` exactly onto that of `M`. -/
theorem compMeasurePreserving_mem_domain_friedrichsNegLaplacian_iff
    (Φ : RiemannianIsometry I J M N) {f : Lp ℂ 2 (riemannianVolume J N)} :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
        (friedrichsNegLaplacian I M).domain ↔ f ∈ (friedrichsNegLaplacian J N).domain := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearPMap.mem_domain_of_mem_graph
    ((mem_graph_friedrichsNegLaplacian_compMeasurePreserving_iff Φ).2
      ((friedrichsNegLaplacian J N).mem_graph ⟨f, h⟩))⟩
  have h' := LinearPMap.mem_domain_of_mem_graph
    ((mem_graph_friedrichsNegLaplacian_compMeasurePreserving_iff Φ.symm).2
      ((friedrichsNegLaplacian I M).mem_graph ⟨_, h⟩))
  rwa [Lp.leftInverse_compMeasurePreserving _ _ (.of_forall Φ.apply_symm_apply)] at h'

/-- **The Friedrichs Laplacian commutes with isometries:** for a Riemannian isometry `Φ : M → N`
and `f` in the domain of `Δ_F^N`, `Δ_F^M (f ∘ Φ) = (Δ_F^N f) ∘ Φ`. -/
theorem friedrichsNegLaplacian_compMeasurePreserving (Φ : RiemannianIsometry I J M N)
    (f : (friedrichsNegLaplacian J N).domain) :
    friedrichsNegLaplacian I M
        ⟨Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
          (compMeasurePreserving_mem_domain_friedrichsNegLaplacian_iff Φ).2 f.property⟩ =
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume
        (friedrichsNegLaplacian J N f) :=
  (friedrichsNegLaplacian I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    ((mem_graph_friedrichsNegLaplacian_compMeasurePreserving_iff Φ).2
      ((friedrichsNegLaplacian J N).mem_graph f)) rfl

end TauCeti.Manifold
