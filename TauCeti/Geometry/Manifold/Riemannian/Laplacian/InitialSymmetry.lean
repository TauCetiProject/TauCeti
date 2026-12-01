/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Chart
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Initial
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Isometry

/-!
# The initial Laplacian commutes with complex conjugation and with isometries

Let `Δ₀` be the initial Laplacian of a smooth Riemannian manifold `M`
(`TauCeti.Manifold.initialNegLaplacian`): the Laplacian `Δ = −div grad` on the classes in
`L²(M, dV)` of compactly supported smooth complex functions.

* **Complex conjugation.** On test functions `Δ(ū) = conj(Δu)`
  (`TauCeti.Manifold.testNegLaplacian_conj`). Since the class of `ū` is the conjugate `star [u]`
  of the class of `u` (`TauCeti.LieTestFunction.toL2_conj`), the domain of `Δ₀` is closed under
  `star` and `Δ₀ (star f) = star (Δ₀ f)` (`TauCeti.Manifold.initialNegLaplacian_star`).
* **Isometries.** For a Riemannian isometry `Φ : M → N`, `Δ_M (u ∘ Φ) = (Δ_N u) ∘ Φ` on test
  functions (`TauCeti.Manifold.testNegLaplacian_compDiffeomorph`). `Φ` preserves the Riemannian
  volume (`TauCeti.RiemannianIsometry.measurePreserving_riemannianVolume`), so `f ↦ f ∘ Φ` is a
  linear isometry `L²(N) → L²(M)` (`MeasureTheory.Lp.compMeasurePreserving`) carrying the class of
  `u` to the class of `u ∘ Φ` (`TauCeti.LieTestFunction.toL2_compDiffeomorph`). It maps the
  domain of `Δ₀^N` into that of `Δ₀^M` and intertwines the two initial Laplacians
  (`TauCeti.Manifold.initialNegLaplacian_compMeasurePreserving`).

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3.
-/

public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace LieTestFunction

variable [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

/-- The class of the conjugate `ū` of a test function is the conjugate of the class of `u`. -/
theorem toL2_conj (u : LieTestFunction I M) :
    toL2 μ (LieTestFunction.conj u) = star (toL2 μ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2 μ (LieTestFunction.conj u), Lp.coeFn_star (toL2 μ u),
    coeFn_toL2 μ u] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.star_apply, h₃, LieTestFunction.conj_apply, RCLike.star_def]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MeasurableSpace N] [OpensMeasurableSpace N] (ν : Measure N) [IsFiniteMeasureOnCompacts ν]

/-- Composition with a measure-preserving diffeomorphism `Φ` carries the class of a test function
`u` to the class of `u ∘ Φ`. -/
theorem toL2_compDiffeomorph (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : MeasurePreserving Φ μ ν)
    (u : LieTestFunction J N) :
    toL2 μ (compDiffeomorph Φ u) = Lp.compMeasurePreserving Φ hΦ (toL2 ν u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2 μ (compDiffeomorph Φ u),
    Lp.coeFn_compMeasurePreserving (toL2 ν u) hΦ,
    hΦ.quasiMeasurePreserving.ae_eq_comp (coeFn_toL2 ν u)] with x h₁ h₂ h₃
  rw [h₁, h₂, compDiffeomorph_apply]
  exact h₃.symm

end LieTestFunction

namespace Manifold

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian metric is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitialSymmetry :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The Laplacian of test functions commutes with complex conjugation: `Δ(ū) = conj(Δu)`. -/
theorem testNegLaplacian_conj (u : LieTestFunction I M) :
    testNegLaplacian I M (LieTestFunction.conj u) =
      LieTestFunction.conj (testNegLaplacian I M u) :=
  LieTestFunction.ext fun x ↦ by
    have hu : ⇑(LieTestFunction.conj u) = fun y ↦ conj (u y) :=
      funext (LieTestFunction.conj_apply u)
    rw [LieTestFunction.conj_apply, coe_testNegLaplacian, coe_testNegLaplacian, hu]
    exact complexNegLaplacian_conj I (u.contMDiff_natCast 2) x

section Conj

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The domain of the initial Laplacian is closed under complex conjugation. -/
theorem star_mem_domain_initialNegLaplacian {f : Lp ℂ 2 (riemannianVolume I M)}
    (hf : f ∈ (initialNegLaplacian I M).domain) :
    star f ∈ (initialNegLaplacian I M).domain := by
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  exact mem_domain_initialNegLaplacian_iff.2 ⟨_, LieTestFunction.toL2_conj _ u⟩

/-- **The initial Laplacian commutes with complex conjugation:** `Δ₀ (star f) = star (Δ₀ f)`. -/
theorem initialNegLaplacian_star (f : (initialNegLaplacian I M).domain) :
    initialNegLaplacian I M ⟨star (f : Lp ℂ 2 (riemannianVolume I M)),
        star_mem_domain_initialNegLaplacian f.property⟩ =
      star (initialNegLaplacian I M f) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2, initialNegLaplacian_apply (LieTestFunction.toL2_conj _ u),
    testNegLaplacian_conj, LieTestFunction.toL2_conj]

end Conj

section Isometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A smooth Riemannian metric on the target is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitialSymmetryTarget :
    IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)

/-- **Naturality of the Laplacian of test functions.** For a Riemannian isometry `Φ : M → N`,
`Δ_M (u ∘ Φ) = (Δ_N u) ∘ Φ`. -/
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
of `N` into that of `M`. -/
theorem compMeasurePreserving_mem_domain_initialNegLaplacian (Φ : RiemannianIsometry I J M N)
    {f : Lp ℂ 2 (riemannianVolume J N)} (hf : f ∈ (initialNegLaplacian J N).domain) :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
      (initialNegLaplacian I M).domain := by
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  exact mem_domain_initialNegLaplacian_iff.2
    ⟨_, LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ u⟩

/-- **The initial Laplacian commutes with isometries:** for a Riemannian isometry `Φ : M → N`
and `f` in the domain of `Δ₀^N`, `Δ₀^M (f ∘ Φ) = (Δ₀^N f) ∘ Φ`. -/
theorem initialNegLaplacian_compMeasurePreserving (Φ : RiemannianIsometry I J M N)
    (f : (initialNegLaplacian J N).domain) :
    initialNegLaplacian I M ⟨Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
        compMeasurePreserving_mem_domain_initialNegLaplacian Φ f.property⟩ =
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume
        (initialNegLaplacian J N f) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2,
    initialNegLaplacian_apply (LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ u),
    testNegLaplacian_compDiffeomorph]
  exact LieTestFunction.toL2_compDiffeomorph _ _ Φ.toDiffeomorph _ _

end Isometry

end Manifold

end TauCeti
