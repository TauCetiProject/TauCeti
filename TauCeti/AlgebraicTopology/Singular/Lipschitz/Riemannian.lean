/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Filling.Volume
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Relative
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Contractible
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Subcomplex
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz
import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
import TauCeti.Geometry.Manifold.Topology

/-!
# Lipschitz singular chains compute the homology of a Riemannian manifold

Let `M` be a Hausdorff `σ`-compact `C¹` manifold, possibly with boundary or corners, modelled on a
finite-dimensional space, with a continuous Riemannian metric and its extended Riemannian distance.
This file proves that the inclusion of Lipschitz singular chains into singular chains is a
quasi-isomorphism on `M` and on its open subsets, which carry the restricted distance. The manifold
need not be connected.

An extended chart is locally Lipschitz with locally Lipschitz inverse. So an open set in the domain
of a chart whose image is convex has a locally Lipschitz contraction, and the comparison holds
there. These sets form a basis of the chart domain closed under intersections, and a first
Mayer–Vietoris induction gives the comparison on the open subsets of a chart domain. Those subsets
form a basis of `M` closed under intersections, and a second induction gives it on all open sets.

On a smooth manifold a smooth singular simplex is Lipschitz, so the inclusion of smooth into
singular chains factors through Lipschitz chains. Both comparisons being quasi-isomorphisms, so is
the inclusion of smooth into Lipschitz chains.

## Main results

* `TauCeti.quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_opens` and
  `TauCeti.quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι`: the comparison on open subsets
  of `M` and on `M`, for coefficients in an abelian category with exact countable coproducts.
* `TauCeti.TopCat.quasiIso_lipschitzSingularChainInclusion`: the comparison for the integral
  Lipschitz chain complex.
* `TauCeti.TopCat.quasiIso_relativeLipschitzSingularChainInclusion_of_isOpen`: the comparison for
  the chains of `M` relative to an open subset.
* `TauCeti.TopCat.lipschitzChainFillingVolume_lt_top_iff_exists_d_eq`: an integral Lipschitz cycle
  of `M` has finite filling volume exactly when it bounds a singular chain.
* `TauCeti.smoothSingularSubcomplex_le_lipschitzSingularSubcomplex` and
  `TauCeti.quasiIso_chainComplexMap_homOfLE_smoothSingularSubcomplex`: smooth simplices are
  Lipschitz, and the inclusion of smooth into Lipschitz chains is a quasi-isomorphism.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, proof of Theorem 18.7, for
  the corresponding induction for smooth chains.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set TopologicalSpace TopCat TauCeti.TopCat
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

section Comparison

/-- The comparison over an open set, stated for the subcomplex of the ambient space and for the
subspace. -/
private lemma quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff {M : Type u}
    [PseudoEMetricSpace M] {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C) (U : Opens M) :
    QuasiIso (SSet.chainComplexMap ((lipschitzSingularSubcomplex M).preimage
      (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R) ↔
      QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex U).ι R) := by
  rw [lipschitzSingularSubcomplex_preimage_subtypeVal]
  exact Iff.rfl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [PseudoEMetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] (R : C)

include I

/-- The comparison holds on an open set in the domain of an extended chart with convex image. -/
private lemma quasiIso_of_convex_image_extChartAt [Preadditive C] [CategoryWithHomology C]
    (x : M) {V : Opens M} (hV : (V : Set M) ⊆ (extChartAt I x).source)
    (hc : Convex ℝ (extChartAt I x '' V)) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex V).ι R) := by
  have hV' : extChartAt I x '' V ⊆ (extChartAt I x).target :=
    (image_mono hV).trans (extChartAt I x).image_source_eq_target.le
  have hinv (z : extChartAt I x '' V) : (extChartAt I x).symm z ∈ V := by
    obtain ⟨y, hy, hz⟩ := z.property
    rwa [← hz, (extChartAt I x).left_inv (hV hy)]
  have hf := ((Manifold.locallyLipschitzOn_extChartAt (I := I) x).mono hV).restrict
  have hg := ((Manifold.locallyLipschitzOn_extChartAt_symm (I := I) x).mono hV').restrict
  -- Distances in the subspaces are those of the ambient spaces, so `hf` and `hg` are the bounds for
  -- the maps between subspaces.
  exact quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_leftInverse_of_convex R hc
    (f := fun y : V ↦ ⟨extChartAt I x y, mem_image_of_mem _ y.property⟩)
    (g := fun z ↦ ⟨(extChartAt I x).symm z, hinv z⟩) (fun y ↦ hf y) (fun z ↦ hg z)
    fun y ↦ Subtype.ext ((extChartAt I x).left_inv (hV y.property))

variable [Abelian C] [HasExactColimitsOfShape (Discrete ℕ) C] [T2Space M]

/-- The comparison holds on the open subsets of the domain of an extended chart, by Mayer–Vietoris
induction over the open sets with convex image. -/
private lemma quasiIso_of_le_extChartAtOpens [LocallyCompactSpace M] [SecondCountableTopology M]
    (x : M) {U : Opens M} (hU : U ≤ I.extChartAtOpens x) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex U).ι R) := by
  have : LocallyCompactSpace (I.extChartAtOpens x) :=
    (I.extChartAtOpens x).isOpen.locallyCompactSpace
  rw [← quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff]
  refine quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_basis R _ (I.extChartAtOpens x)
    {V | Convex ℝ (extChartAt I x '' V)} (fun U hU y hy ↦ ?_)
    (fun V₁ h₁ hV₁ V₂ h₂ hV₂ _ ↦ ?_) (fun V hc hV _ ↦ ?_) U hU
  · obtain ⟨V, hVc, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.1 (I.isBasis_convex_image_extChartAt x)
      (U := Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ U) (x := ⟨y, hU hy⟩) hy
    refine ⟨⟨Subtype.val '' (V : Set (I.extChartAtOpens x)),
      (I.extChartAtOpens x).isOpen.isOpenMap_subtypeVal _ V.isOpen⟩, ?_, ⟨_, hyV, rfl⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, Opens.coe_mk, image_image]
      exact hVc
    · rintro _ ⟨z, hz, rfl⟩
      exact hVU hz
  · rw [Set.mem_ofPred_eq, Opens.coe_inf, ((extChartAt I x).injOn).image_inter hV₁ hV₂]
    exact h₁.inter h₂
  · rw [quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff]
    exact quasiIso_of_convex_image_extChartAt I R x hV hc

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M]

/-- **Lipschitz chains compute singular homology on open subsets.** Let `U` be an open subset of a
Hausdorff `σ`-compact finite-dimensional Riemannian manifold, with the restricted Riemannian
distance. The inclusion of Lipschitz into singular chains of `U`, with coefficients in `R`, is a
quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_opens (U : Opens M) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex U).ι R) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace (⊤ : Opens M) := (⊤ : Opens M).isOpen.locallyCompactSpace
  rw [← quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff]
  refine quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_basis R _ ⊤
    {V | ∃ x : M, V ≤ I.extChartAtOpens x}
    (fun U _ y hy ↦ ⟨U ⊓ I.extChartAtOpens y, ⟨y, inf_le_right⟩, ⟨hy, mem_extChartAt_source y⟩,
      inf_le_left⟩)
    (fun V₁ ⟨x, hx⟩ _ V₂ _ _ _ ↦ ⟨x, inf_le_left.trans hx⟩) (fun V ⟨x, hx⟩ _ _ ↦ ?_) U le_top
  rw [quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff]
  exact quasiIso_of_le_extChartAtOpens I R x hx

/-- **Lipschitz chains compute singular homology.** On a Hausdorff `σ`-compact finite-dimensional
Riemannian manifold with its extended Riemannian distance, the inclusion of Lipschitz into singular
chains, with coefficients in `R`, is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex M).ι R) := by
  rw [← quasiIso_chainComplexMap_preimage_subtypeVal_ι_top_iff,
    quasiIso_preimage_lipschitzSingularSubcomplex_ι_iff]
  exact quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_opens I R ⊤

end Comparison

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [PseudoEMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A smooth singular simplex of a Riemannian manifold is Lipschitz for the extended Riemannian
distance. -/
theorem smoothSingularSubcomplex_le_lipschitzSingularSubcomplex :
    smoothSingularSubcomplex I M ≤ lipschitzSingularSubcomplex M := by
  intro n σ hσ
  have hσ' := ((mem_smoothSingularSubcomplex_iff σ).1 hσ).of_le (m := 1) (by simp)
  obtain ⟨K, hK⟩ := hσ'.exists_lipschitzWith_of_isCompact_isPreconnected (isCompact_fullSimplex _)
    (convex_fullSimplex _).isPreconnected
  rw [mem_lipschitzSingularSubcomplex_iff]
  exact Convexity.StdSimplex.lipschitzWeights_of_lipschitzWith_comp_fullSimplexEquivStdSimplex hK

/-- On a Hausdorff `σ`-compact finite-dimensional smooth Riemannian manifold the inclusion of smooth
into Lipschitz singular chains, with coefficients in `R`, is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_homOfLE_smoothSingularSubcomplex
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
    [HasExactColimitsOfShape (Discrete ℕ) C] (R : C) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (smoothSingularSubcomplex_le_lipschitzSingularSubcomplex I M)) R) := by
  have := quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι I (M := M) R
  refine (quasiIso_iff_comp_right _
    (SSet.chainComplexMap (lipschitzSingularSubcomplex M).ι R)).1 ?_
  rw [← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι R

end Smooth

namespace TopCat

section Integral

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u) [PseudoEMetricSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M]

include I

/-- On a Hausdorff `σ`-compact finite-dimensional Riemannian manifold, the inclusion of the integral
Lipschitz chain complex into integral singular chains is a quasi-isomorphism. -/
theorem quasiIso_lipschitzSingularChainInclusion :
    QuasiIso (lipschitzSingularChainInclusion M) := by
  rw [lipschitzSingularChainInclusion_eq_chainComplexMap]
  exact quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι I _

variable {M} in
/-- For an open subset `A` of a Hausdorff `σ`-compact finite-dimensional Riemannian manifold `M`,
the comparison from relative Lipschitz to relative singular chains of `(M, A)` is a
quasi-isomorphism. -/
theorem quasiIso_relativeLipschitzSingularChainInclusion_of_isOpen {A : Set M} (hA : IsOpen A) :
    QuasiIso (relativeLipschitzSingularChainInclusion A) :=
  quasiIso_relativeLipschitzSingularChainInclusion A (quasiIso_lipschitzSingularChainInclusion I M)
    (by
      rw [lipschitzSingularChainInclusion_eq_chainComplexMap]
      exact quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_opens I _ ⟨A, hA⟩)

end Integral

section Filling

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [EMetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [SigmaCompactSpace M]

include I

/-- On a `σ`-compact finite-dimensional Riemannian manifold, an integral Lipschitz cycle has finite
filling volume exactly when it is the boundary of a singular chain, that is, when its class in
singular homology vanishes. -/
theorem lipschitzChainFillingVolume_lt_top_iff_exists_d_eq {n : ℕ}
    {c : (lipschitzSingularChainComplex M).X n}
    (hc : (lipschitzSingularChainComplex M).d n (n - 1) c = 0) :
    lipschitzChainFillingVolume c < ⊤ ↔
      ∃ b, (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (of M)).d (n + 1) n b =
          (lipschitzSingularChainInclusion M).f n c :=
  lipschitzChainFillingVolume_lt_top_iff_exists_d_eq_of_quasiIso
    (quasiIso_lipschitzSingularChainInclusion I M) hc

end Filling

end TopCat

end TauCeti
