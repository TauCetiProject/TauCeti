/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Initial.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Isometry
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The initial Laplacian commutes with isometries

Let `Δ₀` be the initial Laplacian of a smooth Riemannian manifold `M`
(`TauCeti.Manifold.initialNegLaplacian`): the Laplacian `Δ = −div grad` on the classes in
`L²(M, dV)` of compactly supported smooth complex functions.

For a Riemannian isometry `Φ : M → N`, `Δ_M (u ∘ Φ) = (Δ_N u) ∘ Φ` on test functions
(`TauCeti.Manifold.testNegLaplacian_compDiffeomorph`). `Φ` preserves the Riemannian volume
(`TauCeti.RiemannianIsometry.measurePreserving_riemannianVolume`), so composition with `Φ`
(`MeasureTheory.Lp.compMeasurePreserving`) is an isometric map `L²(N) → L²(M)` carrying the class
of `u` to the class of `u ∘ Φ` (`TauCeti.LieTestFunction.toL2_compDiffeomorph`). It maps the
domain of `Δ₀^N` exactly onto that of `Δ₀^M`
(`TauCeti.Manifold.compMeasurePreserving_mem_domain_initialNegLaplacian_iff`) and
intertwines the two initial Laplacians
(`TauCeti.Manifold.initialNegLaplacian_compMeasurePreserving`). Commutation with complex
conjugation is `TauCeti.Manifold.initialNegLaplacian_star`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian metric is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitialIsometry :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A smooth Riemannian metric on the target is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitialIsometryTarget :
    IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)

/-- **Naturality of the Laplacian of test functions.** For a Riemannian isometry `Φ : M → N`,
`Δ_M (u ∘ Φ) = (Δ_N u) ∘ Φ`. -/
@[simp]
theorem testNegLaplacian_compDiffeomorph (Φ : RiemannianIsometry I J M N)
    (u : LieTestFunction J N) :
    testNegLaplacian I M (LieTestFunction.compDiffeomorph Φ.toDiffeomorph u) =
      LieTestFunction.compDiffeomorph Φ.toDiffeomorph (testNegLaplacian J N u) :=
  LieTestFunction.ext fun x ↦ by
    have hu : ⇑(LieTestFunction.compDiffeomorph Φ.toDiffeomorph u) = u ∘ Φ :=
      funext (LieTestFunction.compDiffeomorph_apply Φ.toDiffeomorph u)
    rw [LieTestFunction.compDiffeomorph_apply, coe_testNegLaplacian, coe_testNegLaplacian, hu]
    exact Φ.isLocalRiemannianIsometry.complexNegLaplacian_comp (u.contMDiff_natCast 2 _)

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Composition with a Riemannian isometry `Φ : M → N` maps the domain of the initial Laplacian
of `N` exactly onto that of `M`. -/
theorem compMeasurePreserving_mem_domain_initialNegLaplacian_iff
    (Φ : RiemannianIsometry I J M N) {f : Lp ℂ 2 (riemannianVolume J N)} :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
        (initialNegLaplacian I M).domain ↔ f ∈ (initialNegLaplacian J N).domain := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mem_domain_initialNegLaplacian_iff.1 h
    refine mem_domain_initialNegLaplacian_iff.2
      ⟨LieTestFunction.compDiffeomorph Φ.symm.toDiffeomorph u, ?_⟩
    rw [LieTestFunction.toL2_compDiffeomorph _ _ Φ.symm.toDiffeomorph
      Φ.symm.measurePreserving_riemannianVolume, hu]
    exact Lp.leftInverse_compMeasurePreserving _ _ (.of_forall Φ.apply_symm_apply) f
  · obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 h
    exact mem_domain_initialNegLaplacian_iff.2
      ⟨_, LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ u⟩

/-- **The initial Laplacian commutes with isometries:** for a Riemannian isometry `Φ : M → N`
and `f` in the domain of `Δ₀^N`, `Δ₀^M (f ∘ Φ) = (Δ₀^N f) ∘ Φ`. -/
theorem initialNegLaplacian_compMeasurePreserving (Φ : RiemannianIsometry I J M N)
    (f : (initialNegLaplacian J N).domain) :
    initialNegLaplacian I M ⟨Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
        (compMeasurePreserving_mem_domain_initialNegLaplacian_iff Φ).2 f.property⟩ =
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume
        (initialNegLaplacian J N f) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2,
    initialNegLaplacian_apply (LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ u),
    testNegLaplacian_compDiffeomorph]
  exact LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ _

end TauCeti.Manifold
