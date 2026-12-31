/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# One-forms and immersions into normed spaces

Let `e : M → F` be a map from a finite-dimensional manifold to a normed space, with injective
differentials. The differentials of `e` have left inverses which depend smoothly on the point, so
every one-form `β` on `M` factors through them: `β x = B x ∘ de x` for a map `B` from `M` to the
continuous linear maps on `F`, as regular as `β`. A one-form on `M` is in this way given by a map
into a fixed normed space.

## Main results

* `ContMDiff.exists_contMDiff_comp_mvfderiv_eq`: a one-form factors through the differential of an
  immersion into a normed space.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Function
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **One-forms factor through immersions.** Let `e : M → F` be a `C^(n+1)` map to a normed space
with injective differentials, on a finite-dimensional manifold. Every `C^n` one-form `β` on `M` with
values in `G` is `β x = B x ∘ de x` for a `C^n` map `B` into the continuous linear maps from `F` to
`G`. -/
theorem _root_.ContMDiff.exists_contMDiff_comp_mvfderiv_eq {n : ℕ∞} {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) (n + 1) e) (hinj : ∀ x, Injective (mvfderiv I e x))
    {β : ∀ x : M, TangentSpace I x →L[ℝ] G}
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' (E →L[ℝ] G) (E := fun x : M ↦ TangentSpace I x →L[ℝ] G) x (β x)) :
    ∃ B : M → F →L[ℝ] G, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) n B ∧
      ∀ x, (B x).comp (mvfderiv I e x) = β x := by
  obtain ⟨r, hr, hre⟩ :=
    he.contMDiff_totalSpaceMk_mvfderiv.exists_contMDiff_clm_bundle_leftInverse
    (W := Bundle.Trivial M F)
    fun x ↦ HasLeftInverse.of_injective_of_finiteDimensional_domain (hinj x)
  have hB := hβ.clm_bundle_comp (V₃ := Bundle.Trivial M G) hr
  refine ⟨fun x ↦ (β x).comp (r x), ?_, fun x ↦ ?_⟩
  · -- In the trivializations of the trivial bundles, `β x ∘ r x` is its own coordinate expression.
    refine fun x₀ ↦ ((contMDiffAt_hom_bundle _).1 (hB x₀)).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    ext v
    simp [inCoordinates, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      Bundle.Trivial.symmL_trivialization]
  · exact (ContinuousLinearMap.comp_assoc _ _ _).trans
      ((congrArg (β x).comp (hre x)).trans (comp_id _))

end TauCeti.Manifold
