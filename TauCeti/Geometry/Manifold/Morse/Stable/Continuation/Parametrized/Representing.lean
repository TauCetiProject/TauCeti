/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Chart
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Dense
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Collar
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Prod
import TauCeti.Data.Set.Image
import TauCeti.Data.Set.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# Representing parametrized chain systems of the Morse parametrized spaces

Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` on `M` and `f₁`
on `M'`, compact boundaryless manifolds, and let `Φ : [0, 1] × M → M'` be a homotopy agreeing on
`[0, 1] × M` with a smooth family `Ψ : ℝ → M → M'` which is Morse–Smale as a homotopy
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) and whose ends `Ψ 0` and `Ψ 1` are
Morse–Smale maps. Record broken half-trajectories on countably many levels `c₀` of `f₀` and `c₁` of
`f₁` that avoid the critical values and are dense between them. For a critical point `x` of `f₀`
and a critical point `r` of `f₁`, the parametrized space `H(x, r)` along `Φ`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) is compact, its unbroken configurations
form a manifold of dimension `ind x - ind r + 1`, and its boundary `∂H(x, r)` is assembled from four
kinds of faces: the continuation spaces `N₀(x, r)` and `N₁(x, r)` along `Φ 0` and `Φ 1` placed at
the two ends of the homotopy, the faces `L₀(x, z) × H(z, r)` at the source and the faces
`H(x, w) × L₁(w, r)` at the target.

This file assembles these facts into the hypotheses of the existence theorem for representing
parametrized chain systems of fundamental classes
(`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`). With coefficients
in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, let `S₀` and `S₁` be twisting
chain systems on the trajectory spaces of `X₀` and of `X₁`, and `T₀` and `T₁` continuation chain
systems from `S₀` to `S₁` along `Φ 0` and along `Φ 1`, all representing fundamental classes relative
to the boundaries. If every boundary `∂H(x, r)` of a parametrized space of positive dimension is a
collared manifold of dimension `ind x - ind r`, then the parametrized spaces carry fundamental
classes relative to their boundaries, and some parametrized chain system between `T₀` and `T₁`
represents them
(`IsParametrizedMorseSmaleMap.exists_parametrizedChainSystem_isRepresenting_of_isCollared`). Its
push-forward along the evaluation into Moore loops is the parametrized cocycle
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle`), whose homotopy is a chain homotopy
between the continuation maps of DG Morse complexes along `Φ 0` and along `Φ 1`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexParametrizedHomotopy`): the comparison of
Barraud, Damian, Humilière and Oancea, Chapter 6, which makes DG Morse homology independent of the
choices up to the continuation maps.

Every hypothesis of the existence theorem except the charts and collars of the boundaries holds in
every dimension:

* the unbroken configurations form a manifold of dimension `ind x - ind r + 1`
  (`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary`), and
  the parametrized spaces of dimension at most zero have empty boundary
  (`IsParametrizedMorseSmaleMap.morseParametrizedSpaceBoundary_eq_empty`);
* the boundary is closed, and the ends and the faces are open embeddings of their unbroken parts
  into it (`IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceIncl_compl` and its companions);
* these interiors are dense in the boundary
  (`IsParametrizedMorseSmaleMap.dense_morseParametrizedSpaceFaceInterior`), and each face misses
  the interior of every other face
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseParametrizedSpaceSourceComp_image` and its
  companions);
* each face map carries the boundary of its source off the interior of its face
  (`TauCeti.IsAdaptedPseudoGradient.mapsTo_codRestrict_morseParametrizedSpaceSourceComp` and its
  companions).

Along a smooth Morse–Smale family `F` of diffeomorphisms of `M` whose edges are transverse, so that
`F 0` and `F 1` are Morse–Smale maps (`HasTransverseEdges.isMorseSmaleMap`), the boundaries of the
one-dimensional parametrized spaces are finite and collared
(`IsParametrizedMorseSmalePair.isCollared_morseParametrizedSpaceBoundary`), and only the boundaries
of the parametrized spaces of dimension at least two remain as hypotheses
(`IsParametrizedMorseSmalePair.exists_parametrizedChainSystem_isRepresenting_of_isCollared`).

The statements in the namespaces `IsMorseSmale`, `IsParametrizedMorseSmaleMap`,
`IsParametrizedMorseSmalePair` and `HasTransverseEdges` are in
`TauCeti.IsAdaptedPseudoGradient`.

## Main results

* `IsParametrizedMorseSmaleMap.existsUnique_isFundamentalClassRel_of_isCollared`: the fundamental
  class of a parametrized space relative to a collared boundary is unique, in every dimension.
* `IsParametrizedMorseSmaleMap.exists_parametrizedChainSystem_isRepresenting_of_isCollared`:
  fundamental classes of the parametrized spaces relative to their boundaries exist and are
  represented by a parametrized chain system between two representing continuation chain systems,
  when the boundaries in positive dimension are collared manifolds.
* `IsParametrizedMorseSmalePair.exists_parametrizedChainSystem_isRepresenting_of_isCollared`: the
  same along a Morse–Smale family of diffeomorphisms with transverse edges, with hypotheses on the
  boundaries in dimension at least two only.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 6
  (the parametrized spaces of continuation trajectories and the chain homotopies between
  continuation maps).
-/

public section

open CategoryTheory Function Set Topology unitInterval
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The face maps carry the boundaries of their sources off the interiors of their faces -/

section MapsTo

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {Φ : C(I × M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}

/-- The inclusion of the continuation space along `Φ t` at the parameter `t` carries its broken
configurations off the unbroken ones placed at `t`. -/
theorem mapsTo_codRestrict_morseParametrizedSpaceIncl (t : I) (p : M) (r : M')
    (hB : ∀ q, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r)))ᶜ) :
    MapsTo (TopCat.ofHom (X := TopCat.of
        (hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r))
        ((hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r).codRestrict _ hB))
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ p r)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r)))ᶜ
      (Subtype.val ⁻¹' range fun q :
          ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ p r)ᶜ ↦
        hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r q.val)ᶜ := by
  rintro q hq ⟨q', hq'⟩
  refine hq ⟨q', (isClosedEmbedding_morseParametrizedSpaceIncl t p r).injective ?_⟩
  exact hq'.trans (ContinuousMap.coe_codRestrict_apply _ _ _ _)

open MonoidalCategory in
/-- Composition at the source carries the boundary of a product of a trajectory space and a
parametrized space off the pairs of unbroken pieces. -/
theorem mapsTo_codRestrict_morseParametrizedSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x z : criticalPoints 𝓘(ℝ, E) f₀)
    (r : M')
    (hB : ∀ q, hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ →
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r)))ᶜ :
              Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r)))).fst))
        ((hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r).codRestrict _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ →
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r)))ᶜ :
              Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r)))))
      (Subtype.val ⁻¹' range fun q : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
        hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (q.1.val, q.2.val))ᶜ := by
  rintro q hq ⟨q', hq'⟩
  obtain rfl : q = (q'.1.val, q'.2.val) :=
    (isEmbedding_morseParametrizedSpaceSourceComp hc₀ x z r).injective
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hq'.symm)
  exact TopPair.mapsTo_prodSubspace_compl_range_prodMap hq ⟨q', rfl⟩

open MonoidalCategory in
/-- Composition at the target carries the boundary of a product of a parametrized space and a
trajectory space off the pairs of unbroken pieces. -/
theorem mapsTo_codRestrict_morseParametrizedSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x) (p : M)
    (w r : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ q, hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r)))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p w)ᶜ →
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p w)))ᶜ :
              Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p w)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w r)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w r)))).fst))
        ((hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w r).codRestrict _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p w)ᶜ →
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p w)))ᶜ :
              Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p w)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w r)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w r)))))
      (Subtype.val ⁻¹' range fun q :
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
        hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w r (q.1.val, q.2.val))ᶜ := by
  rintro q hq ⟨q', hq'⟩
  obtain rfl : q = (q'.1.val, q'.2.val) :=
    (isEmbedding_morseParametrizedSpaceTargetComp hc₁ p w r).injective
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hq'.symm)
  exact TopPair.mapsTo_prodSubspace_compl_range_prodMap hq ⟨q', rfl⟩

end MapsTo

/-! ### The interiors of the faces as open embeddings into the boundary -/

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {Φ : C(I × M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}

variable [Countable ι] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- For `{t, s} = {0, 1}`, the inclusion of the unbroken continuation configurations along `Φ t` at
the parameter `t` is an open embedding into the boundary, written as the complement of the
unbroken configurations. -/
theorem isOpenEmbedding_codRestrict_morseParametrizedSpaceIncl {t s : I} (ht : t = 0 ∨ t = 1)
    (hs : s = 0 ∨ s = 1) (hts : t ≠ s) (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ q, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ) :
    IsOpenEmbedding fun q : ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ ↦
      (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r).codRestrict _ hB q.val := by
  convert (Homeomorph.setCongr compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
    (isOpenEmbedding_morseParametrizedSpaceIncl_compl hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ ht hs hts
      x r) using 1
  funext q
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- On pairs of an unbroken trajectory and an unbroken configuration, composition at the source is
an open embedding into the boundary, written as the complement of the unbroken configurations. -/
theorem isOpenEmbedding_codRestrict_morseParametrizedSpaceSourceComp
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ q, hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ) :
    IsOpenEmbedding fun q : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
      (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r).codRestrict _ hB
        (q.1.val, q.2.val) := by
  convert (Homeomorph.setCongr compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
    (isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl hc₀ hc₁ h₀ h₁ hf₀ hdense₀
      hdense₁ x z r) using 1
  funext q
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- On pairs of an unbroken configuration and an unbroken trajectory, composition at the target is
an open embedding into the boundary, written as the complement of the unbroken configurations. -/
theorem isOpenEmbedding_codRestrict_morseParametrizedSpaceTargetComp
    (x : criticalPoints 𝓘(ℝ, E) f₀) (w r : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ q, hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r q ∈
      (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ) :
    IsOpenEmbedding fun q : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
      (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r).codRestrict _ hB
        (q.1.val, q.2.val) := by
  convert (Homeomorph.setCongr compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
    (isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl hc₀ hc₁ h₀ h₁ hf₀ hdense₀
      hdense₁ x w r) using 1
  funext q
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

end IsMorseSmale

/-! ### Representing parametrized chain systems along a Morse–Smale homotopy -/

namespace IsParametrizedMorseSmaleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ} {Φ : C(I × M, M')} {Ψ : ℝ → M → M'}

variable [Countable ι] (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
  (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y))
  (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h hΨΦ h₀ h₁ hf₀ hc₀ hc₁ in
/-- **Fundamental classes of the parametrized spaces relative to a closed collared boundary**,
relative to any subset `A` equal to the boundary written as the complement of the unbroken
configurations. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ)) (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    {A : Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))}
    (hB : IsClosed (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r))
    (hA : (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
      TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ = A)
    (hcol : IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)) :
    ∃! θ : ((TopPair.ofSubset A).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat,
      IsFundamentalClassRel θ := by
  subst hA
  have := IsMorseSmale.compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x r
  obtain ⟨C⟩ := h.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary hΨΦ hf₀ hΨ hf₁ c₀ c₁
    (p := x) (r := r)
    (d := ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat)
    fun _ ↦ by omega
  exact TauCeti.existsUnique_isFundamentalClassRel k finrank_euclideanSpace_fin
    (IsOpen.isOpenEmbedding_subtypeVal hB.isOpen_compl) (compl_compl _).symm
    (by rwa [compl_range_subtypeVal_compl])

include h hΨΦ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Fundamental classes of the parametrized spaces with collared boundary.** Along a homotopy
`Φ` agreeing on `[0, 1] × M` with a Morse–Smale homotopy `Ψ` of class `C¹`, with levels dense
between the critical values, if the boundary of the parametrized space `H(x, r)` is collared, then
with coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, exactly one
class of `H_{ind x - ind r + 1}(H(x, r), ∂H(x, r); k)` generates the local homology at every
unbroken configuration, in every dimension. -/
theorem existsUnique_isFundamentalClassRel_of_isCollared
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ)) (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hcol : IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)) :
    ∃! θ : ((TopPair.ofSubset (X := TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
        (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat,
      IsFundamentalClassRel θ :=
  existsUnique_isFundamentalClassRel_of_compl_range_eq h hΨΦ h₀ h₁ hf₀ hc₀ hc₁ hΨ k
    (IsMorseSmale.isClosed_morseParametrizedSpaceBoundary hc₀ hc₁ h₀ h₁ hf₀ x r (hdense₀ x)
      fun y ↦ hdense₁ y r)
    compl_range_subtypeVal_compl hcol

omit [Countable ι] in
include h hΨΦ h0 h1 h₀ h₁ hf₀ in
/-- The boundary of a parametrized space, written as the complement of the unbroken
configurations, is a manifold of dimension `ind x - ind r`, written as a natural number, given its
charts in positive dimension: in dimension at most zero it is empty. -/
private theorem nonempty_chartedSpace_compl_range_subtypeVal_compl
    (hchart : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat))
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat))
      ↥(range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ) := by
  rw [compl_range_subtypeVal_compl]
  by_cases hrx : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x
  · exact hchart x r hrx
  · -- In dimension at most zero no configuration lies at an end or is broken.
    have : IsEmpty ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
      rw [h.morseParametrizedSpaceBoundary_eq_empty hΨΦ h0 h1 h₀ h₁ hf₀ (by omega)]
      infer_instance
    exact ⟨ChartedSpace.empty _ _⟩

omit [Countable ι] in
include h hΨΦ h0 h1 h₀ h₁ hf₀ in
/-- The boundary of a parametrized space is collared, given its collar in positive dimension: in
dimension at most zero it is empty. -/
private theorem isCollared_morseParametrizedSpaceBoundary
    (hcol : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) := by
  by_cases hrx : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x
  · exact hcol x r hrx
  · -- In dimension at most zero no configuration lies at an end or is broken.
    have : IsEmpty ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
      rw [h.morseParametrizedSpaceBoundary_eq_empty hΨΦ h0 h1 h₀ h₁ hf₀ (by omega)]
      infer_instance
    exact isCollared_of_isEmpty _

omit [Countable ι] in
include h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The interiors of the faces, the unbroken continuation configurations at the two ends and the
configurations broken exactly once, are dense in the boundary of a parametrized space, written as
the complement of the unbroken configurations, in the form of the hypothesis `hU` of
`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`, with the indices of
the critical points at which the faces break. -/
private theorem dense_setOf_mem_range
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Dense {a : ↥(range (Subtype.val :
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
          TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ |
      (a : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
          (range fun q : ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r q.val) ∨
        (a : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
          (range fun q : ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r q.val) ∨
        (∃ z : criticalPoints 𝓘(ℝ, E) f₀,
          (manifoldMorseIndex 𝓘(ℝ, E') f₁ r : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 ∧
          (manifoldMorseIndex 𝓘(ℝ, E) f₀ z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₀ x ∧
          (a : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
            range fun q : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
                ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
              hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (q.1.val, q.2.val)) ∨
        ∃ w : criticalPoints 𝓘(ℝ, E') f₁,
          (manifoldMorseIndex 𝓘(ℝ, E') f₁ r : ℤ) < manifoldMorseIndex 𝓘(ℝ, E') f₁ w ∧
          (manifoldMorseIndex 𝓘(ℝ, E') f₁ w : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 ∧
          (a : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
            range fun q : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
                ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
              hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r (q.1.val, q.2.val)} := by
  -- Read the boundary through its identification with the complement of the unbroken part.
  let e := Homeomorph.setCongr (compl_range_subtypeVal_compl
    (α := TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
    (s := hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r))
  refine ((h.dense_morseParametrizedSpaceFaceInterior hΨΦ h0 h1 h₀ h₁ hf₀ hf₁ hΨ hc₀ hc₁
    (hdense₀ x) fun w ↦ hdense₁ w r).preimage e.isOpenMap).mono fun a ha ↦ ?_
  rcases (mem_morseParametrizedSpaceFaceInterior hc₀ hc₁).1 ha with
    ⟨uv, huv, hq⟩ | ⟨uv, huv, hq⟩ | ⟨z, b, d, hb, hd, hq⟩ | ⟨w, d, b, hd, hb, hq⟩
  · exact Or.inl ⟨⟨uv, huv⟩, hq⟩
  · exact Or.inr (Or.inl ⟨⟨uv, huv⟩, hq⟩)
  · -- The parametrized space `H(z, r)` of the face is nonempty, so `ind r ≤ ind z + 1`.
    have hzr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 :=
      not_lt.1 fun hlt ↦ (h.isEmpty_morseParametrizedSpace hΨΦ h0 h1 h₀ h₁ hf₀ hlt).false d
    exact Or.inr (Or.inr (Or.inl ⟨z, by omega, Nat.cast_lt.2
      (h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ b.property),
      (⟨b, hb⟩, ⟨d, hd⟩), hq⟩))
  · -- The parametrized space `H(x, w)` of the face is nonempty, so `ind w ≤ ind x + 1`.
    have hxw : manifoldMorseIndex 𝓘(ℝ, E') f₁ w ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 :=
      not_lt.1 fun hlt ↦ (h.isEmpty_morseParametrizedSpace hΨΦ h0 h1 h₀ h₁ hf₀ hlt).false d
    exact Or.inr (Or.inr (Or.inr ⟨w, Nat.cast_lt.2
      (h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.property), by omega,
      (⟨d, hd⟩, ⟨b, hb⟩), hq⟩))

section Representing

variable (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ))
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
  [CommRing k] [Subsingleton kˣ]
  (hchart : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat))
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)))
  (hcol : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
        hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))

section ComplRange

variable {B₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))}
  (hB₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    (range (Subtype.val : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ →
      TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y)))ᶜ = B₀ x y)
  {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (B₀ x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
  (hμ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    manifoldMorseIndex 𝓘(ℝ, E) f₀ y < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μ₀ x y))
  {S₀ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
    (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
  (hS₀ : S₀.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) B₀ μ₀)
  {B₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))}
  (hB₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    (range (Subtype.val : ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ →
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y)))ᶜ = B₁ x y)
  {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (B₁ x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1).toNat}
  (hμ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    manifoldMorseIndex 𝓘(ℝ, E') f₁ y < manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
      IsFundamentalClassRel (μ₁ x y))
  {S₁ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
    (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
  (hS₁ : S₁.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁) B₁ μ₁)
  {C₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    Set (TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))}
  (hC₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    (range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)))ᶜ = C₀ x r)
  {ν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (C₀ x r)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat}
  (hν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (ν₀ x r))
  {T₀ : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT₀ : T₀.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)) C₀ ν₀)
  {C₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    Set (TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))}
  (hC₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    (range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)))ᶜ = C₁ x r)
  {ν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (C₁ x r)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat}
  (hν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (ν₁ x r))
  {T₁ : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT₁ : T₁.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)) C₁ ν₁)
  {A : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    Set (TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))}
  (hA : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    (range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
      TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ = A x r)

include h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hΨ hcol hB₀ hμ₀ hS₀ hB₁ hμ₁ hS₁ hC₀ hν₀ hT₀
  hC₁ hν₁ hT₁ hA in
/-- Given fundamental classes of the parametrized spaces relative to their boundaries and the charts
of the spaces of the system, some parametrized chain system represents these classes: the
hypotheses of `TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units` on the
faces, discharged one at a time, for families of subsets equal to the boundaries written as the
complements of the ranges of the inclusions of their unbroken parts. -/
private theorem exists_isRepresenting_of_isFundamentalClassRel
    [∀ x y : criticalPoints 𝓘(ℝ, E) f₀, ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ]
    [∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁), ChartedSpace
      (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat))
      ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ]
    [∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁), ChartedSpace
      (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat))
      ↥(range (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ →
        TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r)))ᶜ]
    {θ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
      ((TopPair.ofSubset (A x r)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat}
    (hθ : ∀ x r, IsFundamentalClassRel (θ x r)) :
    ∃ η : ParametrizedChainSystem
        (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
          TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
        (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
          hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
        (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
          hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
        (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r)
        (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) T₀ T₁,
      η.IsRepresenting A θ := by
  obtain rfl := funext₂ hB₀
  obtain rfl := funext₂ hB₁
  obtain rfl := funext₂ hC₀
  obtain rfl := funext₂ hC₁
  obtain rfl := funext₂ hA
  have hjB (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :=
    compl_range_subtypeVal_compl
      (α := TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
      (s := hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)
  have hB (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :=
    IsMorseSmale.isClosed_morseParametrizedSpaceBoundary (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x
      r (hdense₀ x) fun y ↦ hdense₁ y r
  have (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :=
    IsMorseSmale.compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
      (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) (x : M) (r : M')
  -- The hypotheses of the abstract existence theorem, discharged one at a time in its order, each
  -- labelled by its name there: the spaces and their classes, the charts and collars, the
  -- composition laws, the faces as open embeddings, their density and disjointness, and the
  -- face maps on the boundaries of their sources.
  refine ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (M' := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (N₀ := fun x r ↦ TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
    (N₁ := fun x r ↦ TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
    (H := fun x r ↦ TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) (ι' := hX₁.morseBrokenTrajectorySpaceComp hc₁)
    (O := fun x y ↦ ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ)
    (o := fun _ _ ↦ Subtype.val)
    (O' := fun x y ↦ ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ)
    (o' := fun _ _ ↦ Subtype.val)
    (O₀ := fun x r ↦ ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ)
    (o₀ := fun _ _ ↦ Subtype.val)
    (O₁ := fun x r ↦ ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ)
    (o₁ := fun _ _ ↦ Subtype.val)
    (W := fun x r ↦ ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ)
    (j := fun _ _ ↦ Subtype.val)
    (F := fun x y ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
    (G := fun x r ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat))
    (E := fun x r ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat))
    (μ := μ₀) (μ' := μ₁) (ν₀ := ν₀) (ν₁ := ν₁) (θ := θ)
    ?_ ?_ ?_ hS₀ ?_ ?_ hS₁ ?_ ?_ hT₀ ?_ ?_ hT₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  -- `ho`
  · exact fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₀.isClosed_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hdense₀ x y).isOpen_compl
  -- `hF`
  · exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  -- `hμ`
  · exact fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ₀ x y (Nat.cast_lt.1 hyx))
  -- `ho'`
  · exact fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₁.isClosed_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hdense₁ x y).isOpen_compl
  -- `hμ'`
  · exact fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1
      (hμ₁ x y (Nat.cast_lt.1 hyx))
  -- `ho₀`
  · exact fun x r ↦ IsOpen.isOpenEmbedding_subtypeVal
      (IsMorseSmale.isClosed_morseContinuationSpaceBoundary (φ := Φ.curry 0) (hf₁ := hf₁) hc₀ hc₁
        h₀ h₁ hf₀ x r (hdense₀ x) fun w ↦ hdense₁ w r).isOpen_compl
  -- `hν₀`
  · exact fun x r hrx ↦ (isFundamentalClassRel_compl_range_iff _).1
      (hν₀ x r (Nat.cast_le.1 hrx))
  -- `ho₁`
  · exact fun x r ↦ IsOpen.isOpenEmbedding_subtypeVal
      (IsMorseSmale.isClosed_morseContinuationSpaceBoundary (φ := Φ.curry 1) (hf₁ := hf₁) hc₀ hc₁
        h₀ h₁ hf₀ x r (hdense₀ x) fun w ↦ hdense₁ w r).isOpen_compl
  -- `hν₁`
  · exact fun x r hrx ↦ (isFundamentalClassRel_compl_range_iff _).1
      (hν₁ x r (Nat.cast_le.1 hrx))
  -- `hj`
  · exact fun x r ↦ IsOpen.isOpenEmbedding_subtypeVal (hB x r).isOpen_compl
  -- `hG`
  · exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  -- `hE`
  · exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  -- `hcol`
  · exact fun x r _ ↦ (hjB x r).symm ▸
      isCollared_morseParametrizedSpaceBoundary h hΨΦ h0 h1 h₀ h₁ hf₀ hcol x r
  -- `hθ`
  · exact fun x r _ ↦ (isFundamentalClassRel_compl_range_iff _).1 (hθ x r)
  -- `hκH`
  · exact fun x w z y a b d ↦
      hX₀.morseParametrizedSpaceSourceComp_assoc Φ hX₁ hf₁ hc₀ x w z y a b d
  -- `hκHκH'`
  · exact fun x w z y a b d ↦
      hX₀.morseParametrizedSpaceTargetComp_sourceComp Φ hX₁ hf₁ hc₀ hc₁ x w z y a b d
  -- `hκH'`
  · exact fun x w z y a b d ↦
      hX₀.morseParametrizedSpaceTargetComp_assoc Φ hX₁ hf₁ hc₁ x w z y a b d
  -- `hj₀κ`
  · exact fun x z y u v ↦
      hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp Φ hX₁ hf₁ hc₀ 0 x z y u v
  -- `hj₀κ'`
  · exact fun x z y u v ↦
      hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp Φ hX₁ hf₁ hc₁ 0 x z y u v
  -- `hj₁κ`
  · exact fun x z y u v ↦
      hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp Φ hX₁ hf₁ hc₀ 1 x z y u v
  -- `hj₁κ'`
  · exact fun x z y u v ↦
      hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp Φ hX₁ hf₁ hc₁ 1 x z y u v
  -- `hj₀C`
  · exact fun x r _ q ↦ (hjB x r).symm ▸
      morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary (Or.inl rfl) q
  -- `hj₁C`
  · exact fun x r _ q ↦ (hjB x r).symm ▸
      morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary (Or.inr rfl) q
  -- `hκHC`
  · exact fun x z r _ _ q ↦ (hjB x r).symm ▸
      morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary hc₀ (hdense₀ x z) q
  -- `hκH'C`
  · exact fun x w r _ _ q ↦ (hjB x r).symm ▸
      morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁ (hdense₁ w r) q
  -- `hj₀j`
  · exact fun x r _ ↦ IsMorseSmale.isOpenEmbedding_codRestrict_morseParametrizedSpaceIncl h₀ h₁
      hf₀ hc₀ hc₁ hdense₀ hdense₁ (Or.inl rfl) (Or.inr rfl) zero_ne_one x r _
  -- `hj₁j`
  · exact fun x r _ ↦ IsMorseSmale.isOpenEmbedding_codRestrict_morseParametrizedSpaceIncl h₀ h₁
      hf₀ hc₀ hc₁ hdense₀ hdense₁ (Or.inr rfl) (Or.inl rfl) one_ne_zero x r _
  -- `hκHj`
  · exact fun x z r _ _ ↦ IsMorseSmale.isOpenEmbedding_codRestrict_morseParametrizedSpaceSourceComp
      h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ x z r _
  -- `hκH'j`
  · exact fun x w r _ _ ↦
      IsMorseSmale.isOpenEmbedding_codRestrict_morseParametrizedSpaceTargetComp h₀ h₁ hf₀ hc₀ hc₁
        hdense₀ hdense₁ x w r _
  -- `hU`
  · exact fun x r _ ↦ dense_setOf_mem_range h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hΨ x r
  -- `hV₀j₁`
  · exact fun x r _ ↦ (disjoint_range_morseParametrizedSpaceIncl_zero_one (x : M)
      (r : M')).symm.mono_right (range_comp_subset_range _ _)
  -- `hV₀κH`
  · intro x z r _ _
    rw [← image_eq_range]
    exact disjoint_range_morseParametrizedSpaceSourceComp_image_incl hc₀ 0 (hdense₀ x z)
  -- `hV₀κH'`
  · intro x w r _ _
    rw [← image_eq_range]
    exact disjoint_range_morseParametrizedSpaceTargetComp_image_incl hc₁ 0 (hdense₁ w r)
  -- `hV₁j₀`
  · exact fun x r _ ↦ (disjoint_range_morseParametrizedSpaceIncl_zero_one (x : M)
      (r : M')).mono_right (range_comp_subset_range _ _)
  -- `hV₁κH`
  · intro x z r _ _
    rw [← image_eq_range]
    exact disjoint_range_morseParametrizedSpaceSourceComp_image_incl hc₀ 1 (hdense₀ x z)
  -- `hV₁κH'`
  · intro x w r _ _
    rw [← image_eq_range]
    exact disjoint_range_morseParametrizedSpaceTargetComp_image_incl hc₁ 1 (hdense₁ w r)
  -- `hUj₀`
  · intro x z r _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀ (Or.inl rfl)).mono_right
      (image_mono (prod_mono (subset_univ _) subset_rfl))
  -- `hUj₁`
  · intro x z r _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀ (Or.inr rfl)).mono_right
      (image_mono (prod_mono (subset_univ _) subset_rfl))
  -- `hUκH`
  · intro x z z' r _ _ hz
    rw [range_restrict_prod]
    exact disjoint_range_morseParametrizedSpaceSourceComp_image hc₀ hdense₀ hz
  -- `hUκH'`
  · intro x z w r _ _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceTargetComp_image_sourceComp hc₀ hc₁
      (hdense₁ w r)).mono_right (image_mono (prod_mono (subset_univ _) subset_rfl))
  -- `hU'j₀`
  · intro x w r _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁ (Or.inl rfl)).mono_right
      (image_mono (prod_mono subset_rfl (subset_univ _)))
  -- `hU'j₁`
  · intro x w r _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁ (Or.inr rfl)).mono_right
      (image_mono (prod_mono subset_rfl (subset_univ _)))
  -- `hU'κH`
  · intro x w z r _ _
    rw [range_restrict_prod]
    exact (disjoint_range_morseParametrizedSpaceSourceComp_image_targetComp hc₀ hc₁
      (hdense₀ x z)).mono_right (image_mono (prod_mono subset_rfl (subset_univ _)))
  -- `hU'κH'`
  · intro x w w' r _ _ hw
    rw [range_restrict_prod]
    exact disjoint_range_morseParametrizedSpaceTargetComp_image hc₁ hdense₁ hw
  -- `hV₀B`
  · exact fun x r _ ↦ mapsTo_codRestrict_morseParametrizedSpaceIncl (hX₀ := hX₀) (Φ := Φ)
      (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) 0 x r _
  -- `hV₁B`
  · exact fun x r _ ↦ mapsTo_codRestrict_morseParametrizedSpaceIncl (hX₀ := hX₀) (Φ := Φ)
      (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) 1 x r _
  -- `hUC`
  · exact fun x z r _ _ ↦ mapsTo_codRestrict_morseParametrizedSpaceSourceComp (hX₀ := hX₀)
      (Φ := Φ) (hX₁ := hX₁) (hf₁ := hf₁) (c₁ := c₁) hc₀ x z r _
  -- `hU'C`
  · exact fun x w r _ _ ↦ mapsTo_codRestrict_morseParametrizedSpaceTargetComp (hX₀ := hX₀)
      (Φ := Φ) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) hc₁ x w r _


include h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hΨ hchart hcol hB₀ hμ₀ hS₀ hB₁ hμ₁ hS₁ hC₀ hν₀
  hT₀ hC₁ hν₁ hT₁ hA in
/-- The existence of representing parametrized chain systems, for families of subsets `B₀`, `B₁`,
`C₀`, `C₁` and `A` equal to the boundaries of the trajectory spaces of `X₀` and of `X₁`, of the
continuation spaces along `Φ 0` and `Φ 1` and of the parametrized spaces, written as the
complements of the ranges of the inclusions of their unbroken parts: the form in which
`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units` consumes and produces
them. -/
private theorem exists_isRepresenting_compl_range :
    ∃ θ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset (A x r)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat,
      (∀ x r, IsFundamentalClassRel (θ x r)) ∧
      ∃ η : ParametrizedChainSystem
          (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) T₀ T₁,
        η.IsRepresenting A θ := by
  have hΨ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ) := hΨ.of_le (by simp)
  have hB (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :=
    IsMorseSmale.isClosed_morseParametrizedSpaceBoundary (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x
      r (hdense₀ x) fun y ↦ hdense₁ y r
  -- The charts on the unbroken trajectories of `X₀`, on the unbroken configurations and on the
  -- boundaries of the parametrized spaces.
  let (x y : criticalPoints 𝓘(ℝ, E) f₀) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ :=
    (h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀
      hdense₀ fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) : ChartedSpace
      (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat))
      ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary hΨΦ hf₀ hΨ₁ hf₁ c₀ c₁
      (p := x) (r := r) fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :=
    (nonempty_chartedSpace_compl_range_subtypeVal_compl h hΨΦ h0 h1 h₀ h₁ hf₀ hchart x r).some
  -- The fundamental classes relative to the boundaries.
  choose θ hθ using fun x r ↦ (existsUnique_isFundamentalClassRel_of_compl_range_eq h hΨΦ h₀ h₁
    hf₀ hc₀ hc₁ hΨ₁ k (hB x r) (hA x r)
    (isCollared_morseParametrizedSpaceBoundary h hΨΦ h0 h1 h₀ h₁ hf₀ hcol x r)).exists
  exact ⟨θ, hθ, exists_isRepresenting_of_isFundamentalClassRel h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ hΨ k hcol hB₀ hμ₀ hS₀ hB₁ hμ₁ hS₁ hC₀ hν₀ hT₀ hC₁ hν₁ hT₁ hA hθ⟩

end ComplRange

variable {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
  (hμ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
    manifoldMorseIndex 𝓘(ℝ, E) f₀ y < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μ₀ x y))
  {S₀ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
    (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
  (hS₀ : S₀.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀)
    (fun x y ↦ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y) μ₀)
  {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1).toNat}
  (hμ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁,
    manifoldMorseIndex 𝓘(ℝ, E') f₁ y < manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
      IsFundamentalClassRel (μ₁ x y))
  {S₁ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
    (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
  (hS₁ : S₁.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
      TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁)
    (fun x y ↦ hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y) μ₁)
  {ν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
      (hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x
        r)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat}
  (hν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (ν₀ x r))
  {T₀ : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT₀ : T₀.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
    (fun x r ↦ hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r) ν₀)
  {ν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
      (hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x
        r)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r).toNat}
  (hν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
    manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (ν₁ x r))
  {T₁ : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT₁ : T₁.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
    (fun x r ↦ hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r) ν₁)

include h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hΨ hchart hcol hμ₀ hS₀ hμ₁ hS₁ hν₀ hT₀ hν₁
  hT₁ in
/-- **Representing parametrized chain systems of the Morse parametrized spaces.** Let `X₀` and `X₁`
be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` on `M` and `f₁` on `M'`, and let
`Φ : [0, 1] × M → M'` agree on `[0, 1] × M` with a smooth Morse–Smale homotopy `Ψ` whose ends
`Ψ 0` and `Ψ 1` are Morse–Smale maps. Record broken half-trajectories on countably many levels
`c₀` and `c₁` that avoid the critical values and are dense between them. Suppose that the boundary
`∂H(x, r)` of every parametrized space of positive dimension, `ind r ≤ ind x`, is a collared
manifold of dimension `ind x - ind r`. Let `k` be a commutative ring whose only unit is `1`, such
as `ZMod 2`, let `S₀` and `S₁` be twisting chain systems on the trajectory spaces of `X₀` and of
`X₁`, and `T₀` and `T₁` continuation chain systems from `S₀` to `S₁` along `Φ 0` and along `Φ 1`,
all representing fundamental classes relative to the boundaries.

Then every parametrized space `H(x, r)` has a class `θ x r` of
`H_{ind x - ind r + 1}(H(x, r), ∂H(x, r); k)` whose image in the local homology at every unbroken
configuration generates it, the fundamental class relative to the boundary with coefficients in
`k`, and some parametrized chain system between `T₀` and `T₁` represents these classes. Its
parametrized cocycle (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle`) is a chain
homotopy between the continuation maps along `Φ 0` and along `Φ 1`. -/
theorem exists_parametrizedChainSystem_isRepresenting_of_isCollared :
    ∃ θ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset (X := TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1).toNat,
      (∀ x r, IsFundamentalClassRel (θ x r)) ∧
      ∃ η : ParametrizedChainSystem
          (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) T₀ T₁,
        η.IsRepresenting
          (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (fun x r ↦ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) θ :=
  exists_isRepresenting_compl_range h hΨΦ h0 h1 h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hΨ k hchart hcol
    (fun _ _ ↦ compl_range_subtypeVal_compl) hμ₀ hS₀ (fun _ _ ↦ compl_range_subtypeVal_compl) hμ₁
    hS₁ (fun _ _ ↦ compl_range_subtypeVal_compl) hν₀ hT₀ (fun _ _ ↦ compl_range_subtypeVal_compl)
    hν₁ hT₁ fun _ _ ↦ compl_range_subtypeVal_compl

end Representing

end IsParametrizedMorseSmaleMap

/-! ### Along a Morse–Smale family of diffeomorphisms, the parametrized spaces of dimension one -/

namespace IsParametrizedMorseSmalePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ} {Φ : C(I × M, M)} {F G : ℝ → M → M}

variable [Countable ι] (h : IsParametrizedMorseSmalePair hX₀ hX₁ F) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦF : ∀ q : I × M, Φ q = F q.1 q.2)
  (hF : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry F))
  (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry G)) (hGF : ∀ s y, G s (F s y) = y)
  (hFG : ∀ s w, F s (G s w) = w) (hedge : HasTransverseEdges hX₀ hX₁ F)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, Iio (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E) f₁, Ioi (f₁ y) ⊆ closure (range c₁))

include h h₀ h₁ hf₀ hΦF hF hG hGF hFG hedge hc₀ hc₁ hdense₀ hdense₁ in
/-- **Representing parametrized chain systems along a Morse–Smale family of diffeomorphisms.** Let
`X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold `M`, and let `Φ : [0, 1] × M → M` agree on `[0, 1] × M` with a smooth Morse–Smale family
`F` of diffeomorphisms of `M`, with a smooth family of inverses, whose edges are transverse. Record
broken half-trajectories on countably many levels `c₀` and `c₁` that avoid the critical values,
with `c₀` dense below every critical value of `f₀` and `c₁` dense above every critical value of
`f₁`. Then the boundaries of the one-dimensional parametrized spaces are finite and collared, and
the conclusion of
`IsParametrizedMorseSmaleMap.exists_parametrizedChainSystem_isRepresenting_of_isCollared` holds as
soon as the boundary `∂H(x, r)` of every parametrized space of dimension at least two,
`ind r < ind x`, is a collared manifold of dimension `ind x - ind r`. -/
theorem exists_parametrizedChainSystem_isRepresenting_of_isCollared
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] (k : Type)
    [CommRing k] [Subsingleton kˣ]
    (hchart : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) f₁ r).toNat))
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)))
    (hcol : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsCollared (Subtype.val : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) →
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
    {μ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      ((TopPair.ofSubset (X := TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
        (hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat}
    (hμ₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ y < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μ₀ x y))
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
    (hS₀ : S₀.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀)
      (fun x y ↦ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y) μ₀)
    {μ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      ((TopPair.ofSubset (X := TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
        (hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y - 1).toNat}
    (hμ₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁,
      manifoldMorseIndex 𝓘(ℝ, E) f₁ y < manifoldMorseIndex 𝓘(ℝ, E) f₁ x →
        IsFundamentalClassRel (μ₁ x y))
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
    (hS₁ : S₁.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (ι := hX₁.morseBrokenTrajectorySpaceComp hc₁)
      (fun x y ↦ hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y) μ₁)
    {ν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
        (hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x
          r)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ r).toNat}
    (hν₀ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (ν₀ x r))
    {T₀ : ContinuationChainSystem
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
    (hT₀ : T₀.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r))
      (fun x r ↦ hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r) ν₀)
    {ν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
        (hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x
          r)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ r).toNat}
    (hν₁ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (ν₁ x r))
    {T₁ : ContinuationChainSystem
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
        hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
    (hT₁ : T₁.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r))
      (fun x r ↦ hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r) ν₁) :
    ∃ θ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁),
        ((TopPair.ofSubset (X := TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1).toNat,
      (∀ x r, IsFundamentalClassRel (θ x r)) ∧
      ∃ η : ParametrizedChainSystem
          (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
            hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) T₀ T₁,
        η.IsRepresenting
          (H := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) ↦
            TopCat.of (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r))
          (fun x r ↦ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) θ := by
  have hd (l : ℝ) (y : M) : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry F) (l, y) :=
    hF.mdifferentiableAt (by simp)
  refine h.isParametrizedMorseSmaleMap.exists_parametrizedChainSystem_isRepresenting_of_isCollared
    (fun t y ↦ (hΦF (t, y)).symm) (hedge.isMorseSmaleMap (Or.inl rfl) (hd 0))
    (hedge.isMorseSmaleMap (Or.inr rfl) (hd 1)) h₀ h₁ hf₀ hc₀ hc₁
    (fun x _ ↦ Ioo_subset_Iio_self.trans (hdense₀ x)) (fun _ y ↦ Ioo_subset_Ioi_self.trans
      (hdense₁ y)) hF k (fun x r hrx ↦ ?_) (fun x r hrx ↦ ?_) hμ₀ hS₀ hμ₁ hS₁ hν₀ hT₀ hν₁ hT₁
  · rcases hrx.lt_or_eq with hlt | heq
    · exact hchart x r hlt
    · -- In dimension one the boundary is finite, hence discrete.
      rw [show ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ r).toNat = 0
        by omega]
      have := (h.finite_morseParametrizedSpaceBoundary (hf₁ := hf₁) (p := x) (r := r) h₀ h₁ hf₀ hΦF
        hF hG hGF hFG hedge hc₀ hc₁ (hdense₀ x) (hdense₁ r) heq.symm).to_subtype
      exact ⟨ChartedSpace.ofDiscreteTopology⟩
  · rcases hrx.lt_or_eq with hlt | heq
    · exact hcol x r hlt
    · exact h.isCollared_morseParametrizedSpaceBoundary (hf₁ := hf₁) (p := x) (r := r) h₀ h₁ hf₀
        hΦF hF hG hGF hFG hedge hc₀ hc₁ (hdense₀ x) (hdense₁ r) heq.symm

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
