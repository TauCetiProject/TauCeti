/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.Sobolev.Map
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChainRule
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Opens
import TauCeti.Geometry.Manifold.Sobolev.FirstOrder.Opens
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Topology.Algebra.Support.Proper

/-!
# Colocally weakly differentiable maps between manifolds

Let `M` and `N` be manifolds modelled on real normed spaces, with `N` finite-dimensional. A chart
almost-everywhere measurable map `u : M → N` is *colocally weakly differentiable*,
`TauCeti.IsColocallyWeaklyDifferentiable I J u`, when `φ ∘ u` is in `W^{1,1}_loc(M)` for every
compactly supported `C¹` function `φ : N → ℝ`. The map `u` need not be continuous, so no
expression of `u` in charts of `N` on an open subset of `M` is available, and no metric on `M` or
`N` and no embedding of `N` is used.

The condition is weaker than local integrability of a derivative of `u`: the map `x ↦ x⁻¹` of the
line is colocally weakly differentiable, although neither it nor its derivative is locally
integrable near `0` (`TauCeti.Examples.hasColocalWeakMFDeriv_inv`,
`TauCeti.Examples.not_memW1pLocM_inv`). It is not vacuous: the sign function of the line is not
colocally weakly differentiable (`TauCeti.Examples.not_isColocallyWeaklyDifferentiable_sign`).

The definition makes sense for every model of `N`, but it is meant for finite-dimensional `N`:
a compactly supported continuous function on a Hausdorff manifold modelled on an
infinite-dimensional space vanishes, so there the condition only says that `u` is chart
almost-everywhere measurable.

## Main results

* The notion does not see changes of `u` on null sets
  (`TauCeti.IsColocallyWeaklyDifferentiable.congr_ae`), it can be tested in the charts of any `C¹`
  atlas of `M` (`TauCeti.isColocallyWeaklyDifferentiable_iff_of_iUnion_source_eq_univ`), it passes
  to open subsets of `M` and it can be tested on an open cover
  (`TauCeti.isColocallyWeaklyDifferentiable_iff_of_iSup_eq_top`).
* Compactly supported `C¹` maps from `N` to a finite-dimensional space carry `u` to a member of
  `W^{1,1}_loc` (`TauCeti.IsColocallyWeaklyDifferentiable.memW1pLocM_comp`).
* A proper `C¹` map `g : N → P` carries colocally weakly differentiable maps to such maps
  (`TauCeti.IsColocallyWeaklyDifferentiable.contMDiff_comp_of_isProperMap`); so the notion is
  invariant under `C^n` diffeomorphisms of the target for `1 ≤ n`
  (`Diffeomorph.isColocallyWeaklyDifferentiable_diffeomorph_comp_iff`). Without properness this
  fails.
* Continuous Sobolev maps (`TauCeti.IsSobolevMap.isColocallyWeaklyDifferentiable`), `C¹` maps
  (`ContMDiff.isColocallyWeaklyDifferentiable`) and members of `W^{1,p}_loc(M; F)` for a
  normed space `F` (`TauCeti.MemW1pLocM.isColocallyWeaklyDifferentiable`) are
  colocally weakly differentiable.

The differential of a colocally weakly differentiable map is constructed in
`TauCeti.Geometry.Manifold.Sobolev.Colocal.WeakDifferential`.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), Definition 1.1.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E H M E' H' N E'' H'' P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [MeasurableSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [MeasurableSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : M → N}

variable (I J) in
/-- A map `u : M → N` is *colocally weakly differentiable* when it is chart almost-everywhere
measurable and `φ ∘ u` is in `W^{1,1}_loc(M)` for every compactly supported `C¹` function
`φ : N → ℝ`. The notion is meant for a finite-dimensional target. -/
def IsColocallyWeaklyDifferentiable (u : M → N) : Prop :=
  IsChartAEMeasurableMap I u ∧ ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
    MemW1pLocM I 1 (φ ∘ u)

/-- Unfolding characterization of `IsColocallyWeaklyDifferentiable`. -/
theorem isColocallyWeaklyDifferentiable_iff :
    IsColocallyWeaklyDifferentiable I J u ↔ IsChartAEMeasurableMap I u ∧
      ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ → MemW1pLocM I 1 (φ ∘ u) :=
  Iff.rfl

/-- A colocally weakly differentiable map is chart almost-everywhere measurable. -/
theorem IsColocallyWeaklyDifferentiable.isChartAEMeasurableMap
    (hu : IsColocallyWeaklyDifferentiable I J u) : IsChartAEMeasurableMap I u := hu.1

/-- The composition of a colocally weakly differentiable map with a compactly supported `C¹` map to
a finite-dimensional space is in `W^{1,1}_loc(M; F)`. -/
theorem IsColocallyWeaklyDifferentiable.memW1pLocM_comp [OpensMeasurableSpace E]
    [FiniteDimensional ℝ F] (hu : IsColocallyWeaklyDifferentiable I J u) {Φ : N → F}
    (hΦ : ContMDiff J 𝓘(ℝ, F) 1 Φ) (hΦc : HasCompactSupport Φ) : MemW1pLocM I 1 (Φ ∘ u) := by
  refine memW1pLocM_iff.2 fun x ↦ (Module.finBasis ℝ F).memW1pLoc_iff.2 fun i ↦ ?_
  let L : F →L[ℝ] ℝ := ((Module.finBasis ℝ F).coord i).toContinuousLinearMap
  exact memW1pLocM_iff.1 (hu.2 (L ∘ Φ) (L.contMDiff.comp hΦ) (hΦc.comp_left (map_zero L))) x

/-! ### Null sets, charts and open subsets of the source -/

section Source

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

/-- Changing a colocally weakly differentiable map on a null set of `M` keeps it colocally weakly
differentiable. -/
theorem IsColocallyWeaklyDifferentiable.congr_ae (hu : IsColocallyWeaklyDifferentiable I J u)
    (h : u =ᶠ[Manifold.ae I M] v) : IsColocallyWeaklyDifferentiable I J v :=
  ⟨hu.1.congr_ae h, fun φ hφ hφc ↦ (hu.2 φ hφ hφc).congr_ae (h.fun_comp φ)⟩

variable [I.Boundaryless]

/-- **Independence of the atlas of the source.** Colocal weak differentiability can be tested in
the charts of any `C¹` atlas of a manifold without boundary: a family of charts of the maximal
atlas whose sources cover it. -/
theorem isColocallyWeaklyDifferentiable_iff_of_iUnion_source_eq_univ {ι : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
    (hcover : ⋃ i, (e i).source = univ) :
    IsColocallyWeaklyDifferentiable I J u ↔ ∀ i,
      AEMeasurable (u ∘ ((e i).extend I).symm) (volume.restrict ((e i).extend I).target) ∧
        ∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
          MemW1pLoc 1 ⟨((e i).extend I).target, (e i).isOpen_extend_target⟩
            (φ ∘ u ∘ ((e i).extend I).symm) := by
  rw [isColocallyWeaklyDifferentiable_iff,
    isChartAEMeasurableMap_iff_of_iUnion_source_eq_univ he hcover, forall_and]
  refine and_congr_right fun _ ↦ ⟨fun h i φ hφ hφc ↦ ?_, fun h φ hφ hφc ↦ ?_⟩
  · exact (memW1pLocM_iff_of_iUnion_source_eq_univ he hcover).1 (h φ hφ hφc) i
  · exact (memW1pLocM_iff_of_iUnion_source_eq_univ he hcover).2 fun i ↦ h i φ hφ hφc

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M] [I.Boundaryless] in
/-- The restriction of a colocally weakly differentiable map to an open subset is colocally weakly
differentiable. -/
theorem IsColocallyWeaklyDifferentiable.comp_subtypeVal [OpensMeasurableSpace E]
    (hu : IsColocallyWeaklyDifferentiable I J u) (U : Opens M) :
    IsColocallyWeaklyDifferentiable I J (u ∘ ((↑) : U → M)) :=
  ⟨hu.1.comp_subtypeVal U, fun φ hφ hφc ↦ (hu.2 φ hφ hφc).comp_subtypeVal U⟩

/-- **Locality.** On a manifold without boundary covered by open sets `U i`, a map is colocally
weakly differentiable exactly when each of its restrictions is. -/
theorem isColocallyWeaklyDifferentiable_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    IsColocallyWeaklyDifferentiable I J u ↔
      ∀ i, IsColocallyWeaklyDifferentiable I J (u ∘ ((↑) : U i → M)) :=
  ⟨fun hu i ↦ hu.comp_subtypeVal (U i), fun h ↦
    ⟨(isChartAEMeasurableMap_iff_of_iSup_eq_top hU).2 fun i ↦ (h i).1,
      fun φ hφ hφc ↦ (memW1pLocM_iff_of_iSup_eq_top hU).2 fun i ↦ (h i).2 φ hφ hφc⟩⟩

end Source

/-! ### Composition with proper maps of the target -/

/-- **Composition with a proper `C¹` map.** If `u` is colocally weakly differentiable and
`g : N → P` is `C¹` and proper, then `g ∘ u` is colocally weakly differentiable: compactly supported
functions on `P` pull back to compactly supported functions on `N`. -/
theorem IsColocallyWeaklyDifferentiable.contMDiff_comp_of_isProperMap
    [OpensMeasurableSpace N] [BorelSpace P] (hu : IsColocallyWeaklyDifferentiable I J u)
    {g : N → P} (hg : ContMDiff J K 1 g) (hgp : IsProperMap g) :
    IsColocallyWeaklyDifferentiable I K (g ∘ u) :=
  ⟨hg.continuous.measurable.comp_isChartAEMeasurableMap hu.1, fun φ hφ hφc ↦
    hu.2 (φ ∘ g) (hφ.comp hg) (hφc.comp_isProperMap hgp)⟩

/-- **Invariance under diffeomorphisms of the target.** Composition with a `C^n` diffeomorphism of
the target, `1 ≤ n`, preserves and reflects colocal weak differentiability. -/
@[simp]
theorem _root_.Diffeomorph.isColocallyWeaklyDifferentiable_diffeomorph_comp_iff [BorelSpace N]
    [BorelSpace P] {n : WithTop ℕ∞} (g : N ≃ₘ^n⟮J, K⟯ P) (hn : 1 ≤ n) :
    IsColocallyWeaklyDifferentiable I K (g ∘ u) ↔ IsColocallyWeaklyDifferentiable I J u := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.contMDiff_comp_of_isProperMap (g.contMDiff.of_le hn) g.toHomeomorph.isProperMap⟩
  have h' := h.contMDiff_comp_of_isProperMap (g.symm.contMDiff.of_le hn)
    g.symm.toHomeomorph.isProperMap
  have hcomp : g.symm ∘ g ∘ u = u := funext fun x ↦ g.symm_apply_apply (u x)
  rwa [hcomp] at h'

/-! ### Sobolev and `C¹` maps -/

section Sobolev

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Continuous Sobolev maps are colocally weakly differentiable**, for every exponent
`p`. -/
theorem IsSobolevMap.isColocallyWeaklyDifferentiable [I.Boundaryless] [IsManifold I 1 M]
    [J.Boundaryless] [IsManifold J 1 N] [BorelSpace N] {p : ℝ≥0∞} (hu : IsSobolevMap I J p u) :
    IsColocallyWeaklyDifferentiable I J u :=
  ⟨hu.continuous.isChartAEMeasurableMap, fun _ hφ _ ↦
    (isSobolevMap_iff_memW1pLocM.1 (hu.contMDiff_comp hφ le_rfl)).2.memW1pLocM_one⟩

/-- A `C¹` map is colocally weakly differentiable. -/
theorem _root_.ContMDiff.isColocallyWeaklyDifferentiable [IsManifold I 1 M] [BorelSpace N]
    (hu : ContMDiff I J 1 u) : IsColocallyWeaklyDifferentiable I J u :=
  ⟨hu.continuous.isChartAEMeasurableMap, fun _ hφ _ ↦ (hφ.comp hu).memW1pLocM⟩

/-- A constant map is colocally weakly differentiable. -/
@[simp]
theorem isColocallyWeaklyDifferentiable_const (c : N) :
    IsColocallyWeaklyDifferentiable I J (fun _ : M ↦ c) :=
  ⟨isChartAEMeasurableMap_const c, fun φ _ _ ↦ memW1pLocM_const (φ c)⟩

/-- Members of `W^{1,p}_loc(M; F)` with values in a normed space are colocally weakly
differentiable, for every exponent `p`, continuous or not. -/
theorem MemW1pLocM.isColocallyWeaklyDifferentiable [MeasurableSpace F] [BorelSpace F]
    [I.Boundaryless] {p : ℝ≥0∞} {w : M → F} (hw : MemW1pLocM I p w) :
    IsColocallyWeaklyDifferentiable I 𝓘(ℝ, F) w := by
  refine ⟨hw.memLpLocM.isChartAEMeasurableMap, fun φ hφ hφc ↦ memW1pLocM_iff.2 fun x ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.contDiff.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  exact (memW1pLocM_iff.1 hw.memW1pLocM_one x).contDiff_comp_of_bounded_fderiv hφ.contDiff
    fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hC

end Sobolev

end TauCeti
