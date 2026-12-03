/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Invariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Invariant smooth positive densities of compact group actions

Equivariant analysis on a manifold `M` acted on by a group `G` (averaging operators over `G`, the
unitary representation of `G` on `L²`, the equivariant index of an equivariant elliptic operator)
is carried out with a measure `μ` on `M` that has a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) and is preserved by every element of `G`. This file shows that
such a measure always exists when `G` is a compact Lie group acting smoothly, or a finite group
acting by smooth maps, on a σ-compact Hausdorff manifold without boundary.

The measure is the Riemannian volume of a `G`-invariant smooth Riemannian metric. Such a metric is
the average of the pullbacks of any smooth metric over the group
(`TauCeti.of_forall_riemannianBundle_inner_mfderiv`, `TauCeti.averageRiemannianMetric`); its volume
has a smooth positive density (`TauCeti.hasSmoothPositiveDensity_riemannianVolume`), is locally
finite, and is preserved by every isometry (`TauCeti.measurePreserving_smul_riemannianVolume`). On
a compact manifold it is therefore a finite measure.

Without a group, the volume of any smooth metric shows that every σ-compact Hausdorff manifold
without boundary carries a locally finite measure with a smooth positive density
(`TauCeti.exists_hasSmoothPositiveDensity`).

## Main results

* `TauCeti.exists_hasSmoothPositiveDensity`: a σ-compact Hausdorff manifold carries a locally
  finite measure with a smooth positive density.
* `TauCeti.exists_hasSmoothPositiveDensity_measurePreserving_smul`: a compact Lie group acting
  smoothly on a σ-compact Hausdorff manifold preserves a locally finite measure with a smooth
  positive density.
* `TauCeti.exists_hasSmoothPositiveDensity_measurePreserving_smul_of_finite`: the same for a finite
  group acting by smooth maps.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI, §2 (invariant Riemannian metrics for actions of compact Lie groups).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5 (invariant metrics and densities for `G`-equivariant operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Smooth positive densities exist.** A σ-compact Hausdorff manifold without boundary carries a
locally finite measure with a smooth positive density: the Riemannian volume of a smooth metric.
On a compact manifold such a measure is finite. -/
theorem exists_hasSmoothPositiveDensity :
    ∃ μ : Measure M, HasSmoothPositiveDensity E μ ∧ IsLocallyFiniteMeasure μ := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  exact ⟨riemannianVolume 𝓘(ℝ, E) M, hasSmoothPositiveDensity_riemannianVolume, inferInstance⟩

omit [T2Space M] in
/-- The Riemannian volume of a smooth metric preserved by an action by smooth maps has a smooth
positive density, is locally finite and is preserved by the action. -/
private theorem exists_hasSmoothPositiveDensity_measurePreserving_smul_of_inner_mfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M]
    (hG : ∀ (a : G) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a • ·) x w⟫_ℝ =
        ⟪v, w⟫_ℝ) :
    ∃ μ : Measure M, HasSmoothPositiveDensity E μ ∧ IsLocallyFiniteMeasure μ ∧
      ∀ a : G, MeasurePreserving (a • ·) μ μ := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  exact ⟨riemannianVolume 𝓘(ℝ, E) M, hasSmoothPositiveDensity_riemannianVolume, inferInstance,
    fun a ↦ measurePreserving_smul_riemannianVolume a (hG a)⟩

/-- **Invariant smooth positive densities of compact Lie group actions.** A compact group `G`
that is a smooth manifold, acting smoothly on a σ-compact Hausdorff manifold `M` without boundary,
preserves a locally finite measure on `M` with a smooth positive density: the Riemannian volume of
a `G`-invariant smooth metric. On a compact manifold such a measure is finite. -/
theorem exists_hasSmoothPositiveDensity_measurePreserving_smul
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ChartedSpace H' G] [IsManifold J ∞ G] [MulAction G M]
    [ContMDiffSMul J 𝓘(ℝ, E) ∞ G M] :
    ∃ μ : Measure M, HasSmoothPositiveDensity E μ ∧ IsLocallyFiniteMeasure μ ∧
      ∀ a : G, MeasurePreserving (a • ·) μ μ := by
  have := ContMDiffSMul.contMDiffConstSMul J (I' := 𝓘(ℝ, E)) (G := G) (M := M) (n := ∞)
  exact of_forall_riemannianBundle_inner_mfderiv (I := 𝓘(ℝ, E)) J G
    exists_hasSmoothPositiveDensity_measurePreserving_smul_of_inner_mfderiv

/-- **Invariant smooth positive densities of finite group actions.** A finite group `G` acting by
smooth maps on a σ-compact Hausdorff manifold `M` without boundary preserves a locally finite
measure on `M` with a smooth positive density: the Riemannian volume of the average of the
pullbacks of a smooth metric over `G`. On a compact manifold such a measure is finite. -/
theorem exists_hasSmoothPositiveDensity_measurePreserving_smul_of_finite
    (G : Type*) [Group G] [Finite G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ G M] :
    ∃ μ : Measure M, HasSmoothPositiveDensity E μ ∧ IsLocallyFiniteMeasure μ ∧
      ∀ a : G, MeasurePreserving (a • ·) μ μ := by
  have := Fintype.ofFinite G
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- Averaging a `C^n` metric needs the action to be `C^(n + 1)`; for `n = ∞` this is smoothness.
  have : ContMDiffConstSMul 𝓘(ℝ, E) (∞ + 1) G M := by
    rwa [ENat.coe_top_add_one]
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(averageRiemannianMetric G g).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle (averageRiemannianMetric G g)
  exact exists_hasSmoothPositiveDensity_measurePreserving_smul_of_inner_mfderiv
    (averageRiemannianMetric_inner_mfderiv G g)

end TauCeti
