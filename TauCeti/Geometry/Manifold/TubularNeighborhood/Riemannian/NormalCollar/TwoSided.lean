/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TwoSided
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.PontryaginThom.Existence
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Bicollars of two-sided Riemannian hypersurfaces

The normal class of a smooth unit normal field trivializes the intrinsic normal line bundle.
The tubular neighbourhood theorem then gives a bicollar, including for noncompact hypersurfaces.
-/

public section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A two-sided smooth embedded hypersurface admits a bicollar in any open neighbourhood of its
image. The whole normal bundle is used, so the hypersurface may be noncompact. -/
theorem exists_isBicollar_subset_of_isTwoSidedHypersurface
    (f : SmoothEmbedding I J ∞ M N) (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (hν : IsTwoSidedHypersurface I J ∞ f) {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ b : M × ℝ → N, IsBicollar f b ∧ range b ⊆ O := by
  have hline : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [hdim, Nat.add_sub_cancel_left, Module.finrank_self]
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  let F := fun x ↦ f.isImmersion.NormalSpace x hn
  obtain ⟨ν, hνcont, hνunit⟩ := isTwoSidedHypersurface_iff.mp hν
  let u (x : M) : F x := f.isImmersion.normalClass x hn (ν x)
  have hνpull : Continuous (fun x : M ↦
      (⟨x, ν x⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) :=
    (inducing_pullbackTotalSpaceEmbedding (F := V) (E := TangentSpace J)
      (f : M → N)).continuous_iff.2 (continuous_id.prodMk hνcont.continuous)
  have hu : Continuous (fun x ↦ TotalSpace.mk' ℝ x (u x)) := by
    have heq : (fun x ↦ TotalSpace.mk' ℝ x (u x)) =
        f.normalQuotientMap (K := ℝ) hn ∘
          (fun x ↦ (⟨x, ν x⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) :=
      funext fun x ↦ (f.normalQuotientMap_apply hn ⟨x, ν x⟩).symm
    rw [heq]
    exact (f.contMDiff_normalQuotientMap (m := ∞) hn (by simp) hline).continuous.comp hνpull
  have hu0 (x : M) : u x ≠ 0 := by
    have hrep : f.normalRepresentative x hn (u x) = ν x :=
      (f.normalRepresentative_normalClass_eq_starProjection_orthogonalNormalSpace x hn _).trans
        (Submodule.starProjection_eq_self_iff.mpr (hνunit x).2)
    intro h
    rw [h, map_zero] at hrep
    simpa [← hrep] using (hνunit x).1
  obtain ⟨b, hb, hbO⟩ := f.exists_isFramedTube hn hline
    (VectorBundle.sectionTrivialization hu hu0) (VectorBundle.sectionTrivialization_baseSet hu hu0)
    hO hfO
  exact ⟨b, ⟨hb.isOpenEmbedding, hb.apply_zero⟩, hbO⟩

end TauCeti.SmoothEmbedding
