/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Intrinsic unit normal sections

A smooth field of unit vectors along an embedding which are orthogonal to its image is the
orthogonal representative of a smooth section of the intrinsic normal bundle, of unit length for
the induced normal metric (`TauCeti.SmoothEmbedding.normalRiemannianMetric`).
-/

public section

open Bundle Manifold

open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A smooth orthogonal unit normal field gives a smooth intrinsic unit section with that
field as its orthogonal representative. -/
theorem exists_intrinsicUnitSection (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E)
    (ν : (x : M) → TangentSpace J (f x))
    (hνcont : ContMDiff I J.tangent ∞ (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)))
    (hνunit : ∀ x, ‖ν x‖ = 1 ∧ ν x ∈ orthogonalNormalSpace I J f x) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let F := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle F := ⟨f.normalRiemannianMetric hn⟩
    ∃ u : (x : M) → F x,
      ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ TotalSpace.mk' ℝ x (u x)) ∧
        (∀ x, ‖u x‖ = 1) ∧ ∀ x, f.normalRepresentative x hn (u x) = ν x := by
  intro hn F
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle F := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (F x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (F x) := fun _ ↦ inferInstance
  let u (x : M) : F x := f.isImmersion.normalClass x hn (ν x)
  have hrep (x : M) : f.normalRepresentative x hn (u x) = ν x :=
    (f.normalRepresentative_normalClass_eq_starProjection_orthogonalNormalSpace x hn _).trans
      (Submodule.starProjection_eq_self_iff.mpr (hνunit x).2)
  refine ⟨u, ?_, fun x ↦ ?_, hrep⟩
  · exact f.contMDiff_normalClass_section hn (by simp) hdim ν hνcont
  · exact (f.norm_eq_norm_normalRepresentative hn x (u x)).trans
      ((congrArg norm (hrep x)).trans (hνunit x).1)

end TauCeti.SmoothEmbedding
