/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Dense
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Prod
import TauCeti.Data.Set.Image
import TauCeti.Data.Set.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# Representing continuation chain systems of the Morse continuation spaces

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, let `φ : M → M'` be a map which is
Morse–Smale for them (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`), and record broken
half-trajectories on countably many levels `c₀` of `f₀` and `c₁` of `f₁` containing no critical
value. For a critical point `x` of `f₀` and a critical point `y` of `f₁`, the continuation space
`N(x, y)` along `φ` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is compact, its
unbroken configurations form a manifold of dimension `ind x - ind y`, and its boundary `∂N(x, y)`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary`) is made of the broken
configurations, assembled from the faces `L₀(x, z) × N(z, y)` at the source and
`N(x, w) × L₁(w, y)` at the target. For `φ` the identity of `M` and a Morse–Smale pair of
pseudo-gradients (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), through
`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff` and `contMDiff_id`, these are the spaces
of the continuation maps comparing two choices of Morse data; for a general `φ` they give
the direct maps `φ_*` of DG Morse homology.

The existence of representing systems needs the levels to be dense between any two critical values,
`c₀` for `f₀` and `c₁` for `f₁`. The results on a single space `N(x, y)` with broken configurations
need only that `c₀` is dense in `(f₀ z, f₀ x)` for every critical point `z` of `f₀` and `c₁` in
`(f₁ y, f₁ w)` for every critical point `w` of `f₁`. The results that need no density say so.

This file assembles these facts into the hypotheses of the existence theorem for representing
continuation chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`). Given twisting
chain systems `S₀` and `S₁` on the trajectory spaces of `X₀` and of `X₁` representing their
fundamental classes relative to the boundaries, with coefficients in a commutative ring `k` whose
only unit is `1`, such as `ZMod 2`, and `φ` of class `C¹`, the continuation spaces carry unique
fundamental classes relative to their boundaries
(`IsMorseSmaleMap.existsUnique_isFundamentalClassRel`), and some continuation chain system from `S₀`
to `S₁` represents them (`IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting`), whatever
the indices of the critical points. Its push-forward along the evaluation into Moore paths is the
continuation cocycle, and so the continuation map of DG Morse complexes along `φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`), the comparison of Barraud,
Damian, Humilière and Oancea, Chapter 6, when `φ` is the identity.

The boundaries satisfy the hypotheses of the existence theorem in every dimension:

* the boundary is closed (`IsMorseSmale.isClosed_morseContinuationSpaceBoundary`), the interiors of
  its faces are open embeddings of products of unbroken spaces
  (`IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl` and its
  companion at the target), they are dense in it
  (`TauCeti.IsAdaptedPseudoGradient.dense_morseContinuationSpaceFaceInterior`, since the unbroken
  configurations are dense in the continuation spaces of the faces, by their collars), and
  the interior of each face misses every other face;
* since the continuation spaces are manifolds with corners, whose strata are given by the breaks,
  the boundary is a manifold of dimension `ind x - ind y - 1`, corners included
  (`IsMorseSmaleMap.nonempty_chartedSpace_morseContinuationSpaceBoundary`), and it is collared
  (`IsMorseSmaleMap.isCollared_morseContinuationSpaceBoundary`).

In dimension zero the continuation space is the finite set of rigid continuation
trajectories, and the `0`-chains of a representing system are their mod-two counts
(`IsMorseSmaleMap.zeroEquiv_chain_apply_eq_one_of_isRepresenting`, along any Morse–Smale map of
class `C¹`), the coefficients of the classical continuation map and of the direct map. When every
continuation space is rigid, `ind x ≤ ind y`, as for the inclusion of a point, there is nothing to
glue, and representing systems exist between any two twisting chain systems, with no density of
the levels, over any commutative ring and with any prescribed unit coefficients on the rigid
configurations, such as signs given by orientations over `ℤ`
(`IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_forall_le`). A fundamental
class of a finite discrete space is determined by the unit coefficients of its points
(`TauCeti.IsRepresentingChain.isFundamentalClassRel_iff`), so no uniqueness of the classes, and no
condition on the units of `k`, is needed there.

The statements in the namespace `IsMorseSmaleMap` are in `TauCeti.IsAdaptedPseudoGradient`.

## Main results

* `IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting`: along a Morse–Smale map of class
  `C¹`, fundamental classes of the continuation spaces relative to their boundaries exist and are
  represented by a continuation chain system between two representing twisting chain systems, in
  every dimension, if the levels are dense between any two critical values.
* `IsMorseSmaleMap.existsUnique_isFundamentalClassRel`: in every dimension, along any Morse–Smale
  map of class `C¹`, the fundamental class of a continuation space relative to its boundary is
  unique; `IsMorseSmaleMap.existsUnique_isFundamentalClassRel_of_eq_empty` covers an empty boundary
  with no density of the levels.
* `IsMorseSmaleMap.zeroEquiv_chain_apply_eq_one_of_isRepresenting`: the `0`-chains of a
  representing continuation chain system along a Morse–Smale map give every rigid continuation
  trajectory the coefficient `1`.
* `IsMorseSmaleMap.augment_chain_eq_natCard_of_isRepresenting`: so their augmentations count the
  rigid continuation trajectories.
* `IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_forall_le`: along a
  Morse–Smale map of class `C¹` all of whose continuation spaces are rigid, over any commutative
  ring, fundamental classes of the continuation spaces exist and are represented by a continuation
  chain system between any two twisting chain systems, whose `0`-chains have any prescribed unit
  coefficients.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 6
  (the continuation cocycles and their representing chain systems).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}

namespace IsMorseSmaleMap

/-- **Representing continuation chain systems count rigid configurations with coefficient `1`.**
Along a Morse–Smale map `φ` of class `C¹`, with coefficients in a commutative ring `k` whose only
unit is `1`, such as `ZMod 2`, a continuation chain system representing fundamental classes of the
continuation spaces relative to their boundaries gives every configuration between critical points
of equal index the coefficient `1`: its `0`-chains are the mod-two counts of the rigid continuation
trajectories, the coefficients of the classical continuation map for `φ` the identity and of the
direct map `φ_*` in general. -/
theorem zeroEquiv_chain_apply_eq_one_of_isRepresenting (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
    [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type) [CommRing k] [Subsingleton kˣ]
    {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
    {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x}
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
    {ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
    {T : ContinuationChainSystem
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E') f₁ y)
    (hν : IsFundamentalClassRel (ν x y)) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ k (T.chain x y 0) w = 1 := by
  -- The continuation space is discrete with empty boundary.
  have := h.discreteTopology_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
    hφ hxy.le
  have hw : w ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y := by
    rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hxy.le]
    exact notMem_empty w
  have ha := (ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y (by omega)
  -- The class has degree `(ind x - ind y).toNat = 0`.
  generalize ν x y = μ at ha hν
  generalize hn : ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
    manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat = n at μ ha hν
  obtain rfl : n = 0 := by omega
  exact isUnit_iff_eq_one.1 (ha.isFundamentalClassRel_iff.1 hν w hw)

/-- **Representing continuation chain systems count the rigid configurations.** Over a commutative
ring `k` whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T` along the
Morse–Smale map `φ` of class `C¹` represent fundamental classes of the continuation spaces. If
`ind x ≤ ind y`, the augmentation of the `0`-dimensional part of the chain `T(x, y)` is the number
of configurations from `x` to `y`: there are none if `ind x < ind y`, and in equal indices each
has the coefficient `1` (`zeroEquiv_chain_apply_eq_one_of_isRepresenting`). -/
theorem augment_chain_eq_natCard_of_isRepresenting (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
    [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type) [CommRing k] [Subsingleton kˣ]
    {hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x}
    {hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x}
    {S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
    {S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
    {ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
    {T : ContinuationChainSystem
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ y)
    (hν : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E') f₁ y →
      IsFundamentalClassRel (ν x y)) :
    NormalizedCubicalChain.augment _ k (T.chain x y 0) =
      (Nat.card (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) : k) := by
  rcases hxy.lt_or_eq with hlt | heq
  · -- The continuation space is empty, so its chain vanishes.
    have := h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hlt
    rw [Subsingleton.elim (T.chain x y) 0, Nat.card_of_isEmpty]
    simp
  · -- Every configuration has the coefficient `1`.
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hφ hxy
    exact NormalizedCubicalChain.augment_eq_natCard_of_forall_zeroEquiv_eq_one _
      (h.zeroEquiv_chain_apply_eq_one_of_isRepresenting h₀ h₁ hf₀ hφ k hT heq (hν heq))

variable [Countable ι] (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

include h₀ h₁ hf₀ hc₀ hc₁ in
/-- The continuation spaces are compact. -/
private theorem compactSpace (x : M) (y : M') :
    CompactSpace (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) :=
  h₀.compactSpace_morseContinuationSpace φ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) x y

omit [Countable ι] in
include h hf₀ hφ in
/-- The unbroken configurations of a continuation space form a manifold of dimension
`ind x - ind y`, written as a natural number, with a junk value when `ind x < ind y`. -/
private theorem nonempty_chartedSpace_compl_boundary (x : M) (y : M') :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat))
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ) :=
  h.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀ hφ hf₁ c₀ c₁ fun _ ↦ by omega

include h h₀ h₁ hf₀ hφ hc₀ hc₁ in
/-- **Fundamental classes of the continuation spaces relative to a closed collared boundary**,
relative to any subset `A` equal to the boundary written as the complement of the unbroken
configurations. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    {A : Set (TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))}
    (hB : IsClosed (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y))
    (hA : (range (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ = A)
    (hcol : IsCollared (Subtype.val :
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) →
        hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)) :
    ∃! ν : ((TopPair.ofSubset A).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      IsFundamentalClassRel ν := by
  subst hA
  have := compactSpace h₀ h₁ hf₀ hc₀ hc₁ (φ := φ) (hf₁ := hf₁) x y
  obtain ⟨C⟩ := nonempty_chartedSpace_compl_boundary h hf₀ hφ (c₀ := c₀) (c₁ := c₁) x y
  exact TauCeti.existsUnique_isFundamentalClassRel k finrank_euclideanSpace_fin
    (IsOpen.isOpenEmbedding_subtypeVal hB.isOpen_compl) (compl_compl _).symm
    (by rwa [compl_range_subtypeVal_compl])

include h h₀ h₁ hf₀ hφ hc₀ hc₁ in
/-- **Fundamental classes of the continuation spaces relative to their boundaries.** Along a
Morse–Smale map `φ` of class `C¹`, with levels dense between `f₀ x` and the critical values of `f₀`
below it and between `f₁ y` and those of `f₁` above it, and with coefficients in a commutative ring
`k` whose only unit is `1`, such as `ZMod 2`, exactly one class of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` generates the local homology at every unbroken
configuration, in every dimension. If the levels are dense between any two critical values, some
continuation chain system represents these classes, by
`IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting`. For `φ` the identity,
`isMorseSmaleMap_id_iff` and `contMDiff_id` supply the first hypotheses from a Morse–Smale pair. -/
theorem existsUnique_isFundamentalClassRel (k : Type) [CommRing k] [Subsingleton kˣ]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) :
    ∃! ν : ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      IsFundamentalClassRel ν :=
  existsUnique_isFundamentalClassRel_of_compl_range_eq h h₀ h₁ hf₀ hφ hc₀ hc₁ k
    (IsMorseSmale.isClosed_morseContinuationSpaceBoundary hc₀ hc₁ h₀ h₁ hf₀ x y hdense₀ hdense₁)
    compl_range_subtypeVal_compl
    (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁)

include h h₀ h₁ hf₀ hφ hc₀ hc₁ in
/-- **The fundamental class of a continuation space without broken configurations.** Along a
Morse–Smale map `φ` of class `C¹`, if the continuation space `N(x, y)` has empty boundary, then
with coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, exactly one
class of `H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` generates the local homology at every
configuration: the mod `2` fundamental class of the closed manifold `N(x, y)`, in every dimension.
No density of the levels is needed. -/
theorem existsUnique_isFundamentalClassRel_of_eq_empty (k : Type) [CommRing k] [Subsingleton kˣ]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hb : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y = ∅) :
    ∃! ν : ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      IsFundamentalClassRel ν := by
  -- The boundary is empty, so it is closed and collared.
  have : IsEmpty ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) := by
    rw [hb]
    infer_instance
  exact existsUnique_isFundamentalClassRel_of_compl_range_eq h h₀ h₁ hf₀ hφ hc₀ hc₁ k
    (hb ▸ isClosed_empty)
    compl_range_subtypeVal_compl
    (isCollared_of_isEmpty _)

omit [Countable ι] in
include h h₀ h₁ hf₀ hφ hc₀ hc₁ in
/-- **Representing continuation chain systems of rigid continuation spaces.** Let `φ` be a
Morse–Smale map of class `C¹` along which every continuation space `N(x, y)` has dimension at most
zero, `ind x ≤ ind y`, as for the inclusion of a point. Let `k` be a commutative ring, such as `ℤ`
or `ZMod 2`, and prescribe a unit `u x y w` of `k` at every configuration `w` of every continuation
space `N(x, y)`. Then every continuation space `N(x, y)` has a class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` whose image in the local homology at every configuration
generates it, a fundamental class relative to the (empty) boundary, and for any twisting chain
systems `S₀` and `S₁` on the trajectory spaces of `X₀` and of `X₁` some continuation chain system
from `S₀` to `S₁` represents these classes, with `0`-chains giving every configuration `w` the
coefficient `u x y w`. With integral coefficients the units are signs, so the `0`-chains are the
signed counts of the rigid configurations for any choice of orientations.

No density of the levels is needed, and neither `S₀` nor `S₁` has to represent fundamental classes:
the rigid configurations never break, and the continuation equation constrains only the chains of
positive dimension. -/
theorem exists_continuationChainSystem_isRepresenting_of_forall_le
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
    [CommRing k]
    (hind : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ y)
    (u : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y → kˣ)
    (S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k)
    (S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset
          (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν ∧
        ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁)
          (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ k (T.chain x y 0) w = u x y w := by
  -- Every continuation space is finite and discrete with empty boundary, so it has a fundamental
  -- class whose representing chains have the prescribed coefficients.
  have hν (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) := by
    have := h.discreteTopology_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀)
      (c₁ := c₁) hφ (hind x y)
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hφ
      (hind x y)
    exact exists_isFundamentalClassRel_forall_isRepresentingChain_zeroEquiv_eq
      (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (B := hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) (Set.toFinite _) (u x y)
      (n := ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat)
      (by have := hind x y; omega)
  choose ν hν hu using hν
  -- In index difference at most zero the gluing condition is vacuous.
  obtain ⟨T, hT⟩ := ContinuationChainSystem.exists_isRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (A := fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) (μ := ν)
    (fun x y z ↦ hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun x y z ↦ hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁
    fun _ x y m hm ↦ absurd hm (by have := hind x y; omega)
  refine ⟨ν, hν, T, hT, fun x y w ↦ ?_⟩
  -- The continuation spaces of negative dimension are empty; the others are represented.
  rcases (hind x y).lt_or_eq with hlt | heq
  · exact (h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ hlt).elim w
  · refine hu x y _ ((ContinuationChainSystem.isRepresenting_iff _ _).1 hT x y (by omega)) w ?_
    rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ (hind x y)]
    exact Set.notMem_empty w

end IsMorseSmaleMap

namespace IsMorseSmale

variable [Countable ι] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- On pairs of an unbroken trajectory and an unbroken configuration, composition at the source is
an open embedding into the boundary, written as the complement of the unbroken configurations. -/
theorem isOpenEmbedding_codRestrict_morseContinuationSpaceSourceComp
    (x z : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ p, hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ) :
    IsOpenEmbedding fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
      (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y).codRestrict _
        hB (r.1.val, r.2.val) := by
  convert (Homeomorph.setCongr
    compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
      (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl hc₀ hc₁ h₀ h₁
        hf₀ hdense₀ hdense₁ x z y) using 1
  funext r
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- On pairs of an unbroken configuration and an unbroken trajectory, composition at the target is
an open embedding into the boundary, written as the complement of the unbroken configurations. -/
theorem isOpenEmbedding_codRestrict_morseContinuationSpaceTargetComp
    (x : criticalPoints 𝓘(ℝ, E) f₀)
    (w y : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ p, hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ) :
    IsOpenEmbedding fun r :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
      (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y).codRestrict _
        hB (r.1.val, r.2.val) := by
  convert (Homeomorph.setCongr
    compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
      (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl hc₀ hc₁ h₀ h₁
        hf₀ hdense₀ hdense₁ x w y) using 1
  funext r
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

end IsMorseSmale

section MapsTo

open MonoidalCategory in
/-- Composition at the source carries the boundary of a product of a trajectory space and a
continuation space off the pairs of unbroken pieces. -/
theorem mapsTo_codRestrict_morseContinuationSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x z : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ p, hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z y)))ᶜ :
              Set (TopCat.of
                (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z y)))).fst))
        ((hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y).codRestrict
          _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ →
            TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))ᶜ :
              Set (TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x z)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z y)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z y)))ᶜ :
              Set (TopCat.of
                (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z y)))))
      (Subtype.val ⁻¹' range fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y
          (r.1.val, r.2.val))ᶜ := by
  rintro p hp ⟨r, hr⟩
  obtain rfl : p = (r.1.val, r.2.val) :=
    (isEmbedding_morseContinuationSpaceSourceComp hc₀ x z (y : M')).injective
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
  exact TopPair.mapsTo_prodSubspace_compl_range_prodMap hp ⟨r, rfl⟩

open MonoidalCategory in
/-- Composition at the target carries the boundary of a product of a continuation space and a
trajectory space off the pairs of unbroken pieces. -/
theorem mapsTo_codRestrict_morseContinuationSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x) (x : criticalPoints 𝓘(ℝ, E) f₀)
    (w y : criticalPoints 𝓘(ℝ, E') f₁)
    (hB : ∀ p, hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y p ∈
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x w)))ᶜ :
              Set (TopCat.of
                (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x w)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))).fst))
        ((hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y).codRestrict
          _ hB))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ →
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x w)))ᶜ :
              Set (TopCat.of
                (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x w)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ →
            TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))ᶜ :
              Set (TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ w y)))))
      (Subtype.val ⁻¹' range fun r :
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y
          (r.1.val, r.2.val))ᶜ := by
  rintro p hp ⟨r, hr⟩
  obtain rfl : p = (r.1.val, r.2.val) :=
    (isEmbedding_morseContinuationSpaceTargetComp hc₁ (x : M) w y).injective
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
  exact TopPair.mapsTo_prodSubspace_compl_range_prodMap hp ⟨r, rfl⟩

end MapsTo

namespace IsMorseSmaleMap

variable [Countable ι] (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h h₀ h₁ hf₀ hφ hc₀ hc₁ in
/-- The interiors of the faces, the configurations broken exactly once, are dense in the boundary
of a continuation space, written as the complement of the unbroken configurations, in the form of
the hypothesis `hU` of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` and of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`. -/
theorem dense_setOf_mem_range_morseContinuationSpaceSourceComp_or_morseContinuationSpaceTargetComp
    {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) :
    Dense {a : ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ |
      (∃ z : criticalPoints 𝓘(ℝ, E) f₀,
        (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z ∧
        (manifoldMorseIndex 𝓘(ℝ, E) f₀ z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f₀ x ∧
        (a : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) ∈
          range fun r : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
              ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z y)ᶜ ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z y
              (r.1.val, r.2.val)) ∨
      ∃ w : criticalPoints 𝓘(ℝ, E') f₁,
        (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E') f₁ w ∧
        (manifoldMorseIndex 𝓘(ℝ, E') f₁ w : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x ∧
        (a : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) ∈
          range fun r : ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁
              x w)ᶜ × ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w y)ᶜ ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w y
              (r.1.val, r.2.val)} := by
  -- The unbroken configurations are dense in the continuation spaces of the faces, which are
  -- collared.
  have hu {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
      (hp : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ p) ⊆ closure (range c₀))
      (hr : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁)) :
      Dense (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ := by
    simpa only [Subtype.range_coe] using
      (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁ hp hr).dense_compl_range
  -- Read the boundary through its identification with the complement of the unbroken part.
  let e := Homeomorph.setCongr (compl_range_subtypeVal_compl
    (α := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (s := hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y))
  refine ((dense_morseContinuationSpaceFaceInterior hc₀ hc₁ hdense₀ hdense₁
    (fun _ hz ↦ hu (fun z ↦ (Ioo_subset_Ioo_right hz.le).trans (hdense₀ z)) hdense₁)
    fun _ hw ↦ hu hdense₀ fun w ↦ (Ioo_subset_Ioo_left hw.le).trans (hdense₁ w)).preimage
      e.isOpenMap).mono fun a ha ↦ ?_
  rcases (mem_morseContinuationSpaceFaceInterior hc₀ hc₁).1 ha with
    ⟨z, b, d, hb, hd, hbd⟩ | ⟨w, d, b, hd, hb, hdb⟩
  · exact Or.inl ⟨z, Nat.cast_le.2 (h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀
      h₁ hf₀ ⟨d⟩), Nat.cast_lt.2 (h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀
        b.property), (⟨b, hb⟩, ⟨d, hd⟩), hbd⟩
  · exact Or.inr ⟨w, Nat.cast_lt.2 (h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁
      b.property), Nat.cast_le.2 (h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀
        h₁ hf₀ ⟨d⟩), (⟨d, hd⟩, ⟨b, hb⟩), hdb⟩

include h h₀ h₁ hf₀ hc₀ hc₁ in
/-- The boundary of a continuation space along a Morse–Smale map of class `C¹`, written as the
complement of the unbroken configurations, is a manifold of dimension `ind x - ind y - 1`, written
as a natural number, with a junk value when `ind x ≤ ind y`. -/
theorem nonempty_chartedSpace_compl_range_subtypeVal_compl_morseContinuationSpaceBoundary
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) {x : criticalPoints 𝓘(ℝ, E) f₀}
    {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1).toNat))
      ↥(range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ) := by
  rw [compl_range_subtypeVal_compl]
  exact h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁
    fun _ ↦ by omega

include h h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁ in
/-- The existence of representing continuation chain systems along `φ`, for families of subsets
`B₀`, `B₁` and `A` equal to the boundaries of the trajectory spaces of `X₀` and of `X₁` and of the
continuation spaces, written as the complements of the ranges of the inclusions of their unbroken
parts: the form in which
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` consumes and produces
them. -/
private theorem exists_isRepresenting_compl_range [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
    [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type) [CommRing k] [Subsingleton kˣ]
    {B₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀,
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
    {A : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      Set (TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))}
    (hA : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (range (Subtype.val :
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ →
          TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y)))ᶜ =
        A x y) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting A ν := by
  obtain rfl := funext₂ hB₀
  obtain rfl := funext₂ hB₁
  obtain rfl := funext₂ hA
  have hjB (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :=
    compl_range_subtypeVal_compl
      (α := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (s := hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)
  have (x : M) (y : M') := compactSpace h₀ h₁ hf₀ hc₀ hc₁ (φ := φ) (hf₁ := hf₁) x y
  have hcol (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :=
    h.isCollared_morseContinuationSpaceBoundary (hf₁ := hf₁) h₀ h₁ hf₀ hφ hc₀ hc₁
      (hdense₀ x) fun w ↦ hdense₁ w y
  -- The charts on the unbroken trajectories of `X₀`, on the unbroken configurations and on the
  -- boundaries of the continuation spaces.
  let (x y : criticalPoints 𝓘(ℝ, E) f₀) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
      ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ :=
    (h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀
      hdense₀ fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :=
    (nonempty_chartedSpace_compl_boundary h hf₀ hφ (hf₁ := hf₁) (c₀ := c₀)
      (c₁ := c₁) x y).some
  let (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :=
    (h.nonempty_chartedSpace_compl_range_subtypeVal_compl_morseContinuationSpaceBoundary h₀ h₁ hf₀
      (hf₁ := hf₁) hc₀ hc₁ hφ (hdense₀ x) fun w ↦ hdense₁ w y).some
  -- The fundamental classes relative to the boundaries.
  choose ν hν using fun x y ↦ (existsUnique_isFundamentalClassRel_of_compl_range_eq h h₀ h₁ hf₀
    hφ hc₀ hc₁ k (IsMorseSmale.isClosed_morseContinuationSpaceBoundary hc₀ hc₁ h₀ h₁ hf₀ x y
      (hdense₀ x) fun w ↦ hdense₁ w y) rfl (hcol x y)).exists
  -- The rest discharges the hypotheses of the abstract existence theorem one at a time, in its
  -- order: the trajectory spaces of `X₀` and `X₁` and their classes, the continuation spaces, their
  -- charts, collars and classes, the associativity of the composition maps, and the faces.
  refine ⟨ν, hν, ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (M' := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (ι := hX₀.morseBrokenTrajectorySpaceComp hc₀) (ι' := hX₁.morseBrokenTrajectorySpaceComp hc₁)
    (O := fun x y ↦ ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x y)ᶜ)
    (o := fun _ _ ↦ Subtype.val)
    (O' := fun x y ↦ ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y)ᶜ)
    (o' := fun _ _ ↦ Subtype.val)
    (W := fun x y ↦
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)ᶜ)
    (j := fun _ _ ↦ Subtype.val)
    (F := fun x y ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) f₀ y - 1).toNat))
    (G := fun x y ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat))
    (E := fun x y ↦ EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1).toNat))
    (μ := μ₀) (μ' := μ₁) (ν := ν)
    ?_ ?_ ?_ hS₀ ?_ ?_ hS₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · -- `ho`
    exact fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₀.isClosed_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hdense₀ x y).isOpen_compl
  · -- `hF`
    exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  · -- `hμ`
    exact fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ₀ x y (Nat.cast_lt.1 hyx))
  · -- `ho'`
    exact fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h₁.isClosed_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hdense₁ x y).isOpen_compl
  · -- `hμ'`
    exact fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ₁ x y (Nat.cast_lt.1 hyx))
  · -- `hj`
    exact fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (IsMorseSmale.isClosed_morseContinuationSpaceBoundary hc₀ hc₁ h₀ h₁ hf₀ (φ := φ) x y
        (hdense₀ x) fun w ↦ hdense₁ w y).isOpen_compl
  · -- `hG`
    exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  · -- `hE`
    exact fun _ _ _ ↦ finrank_euclideanSpace_fin
  · -- `hcol`
    exact fun x y _ ↦ (hjB x y).symm ▸ hcol x y
  · -- `hν`
    exact fun x y _ ↦ (isFundamentalClassRel_compl_range_iff _).1 (hν x y)
  · -- `hκ`
    exact fun x w z y a b d ↦ hX₀.morseContinuationSpaceSourceComp_assoc _ hX₁ hf₁ hc₀ x w z y a b d
  · -- `hκκ'`
    exact fun x w z y a b d ↦
      hX₀.morseContinuationSpaceTargetComp_sourceComp _ hX₁ hf₁ hc₀ hc₁ x w z y a b d
  · -- `hκ'`
    exact fun x w z y a b d ↦ hX₀.morseContinuationSpaceTargetComp_assoc _ hX₁ hf₁ hc₁ x w z y a b d
  · -- `hκB`
    exact fun x z y _ _ p ↦ (hjB x y).symm ▸
      morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀
        (hdense₀ x z) p
  · -- `hκ'B`
    exact fun x w y _ _ p ↦ (hjB x y).symm ▸
      morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁
        (hdense₁ w y) p
  · -- `hκj`
    exact fun x z y _ _ ↦ h₀.isOpenEmbedding_codRestrict_morseContinuationSpaceSourceComp h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ x z y _
  · -- `hκ'j`
    exact fun x w y _ _ ↦ h₀.isOpenEmbedding_codRestrict_morseContinuationSpaceTargetComp h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ x w y _
  · -- `hU`
    exact fun x y _ ↦
      h.dense_setOf_mem_range_morseContinuationSpaceSourceComp_or_morseContinuationSpaceTargetComp
        h₀ h₁ hf₀ hφ hc₀ hc₁ (hdense₀ x) fun w ↦ hdense₁ w y
  · -- `hUκ`
    intro x z z' y _ _ hz
    rw [Set.range_restrict_prod]
    exact disjoint_range_morseContinuationSpaceSourceComp_image hc₀ hdense₀ hz
  · -- `hUκ'`
    intro x z w y _ _
    rw [Set.range_restrict_prod]
    exact (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp hc₀ hc₁
      (hdense₁ w y)).mono_right (image_mono (prod_mono (subset_univ _) subset_rfl))
  · -- `hU'κ`
    intro x w z y _ _
    rw [Set.range_restrict_prod]
    exact (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp hc₀ hc₁
      (hdense₀ x z)).mono_right (image_mono (prod_mono subset_rfl (subset_univ _)))
  · -- `hU'κ'`
    intro x w w' y _ _ hw
    rw [Set.range_restrict_prod]
    exact disjoint_range_morseContinuationSpaceTargetComp_image hc₁ hdense₁ hw
  · -- `hUB`
    exact fun x z y _ _ ↦ mapsTo_codRestrict_morseContinuationSpaceSourceComp hc₀ x z y _
  · -- `hU'B`
    exact fun x w y _ _ ↦ mapsTo_codRestrict_morseContinuationSpaceTargetComp hc₁ x w y _

include h h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Representing continuation chain systems along a Morse–Smale map**, in every dimension. Let `φ`
be a map of class `C¹` which is Morse–Smale for the Morse–Smale pseudo-gradients `X₀` and `X₁`
adapted to Morse functions `f₀` and `f₁`, and record broken half-trajectories on countably many
levels `c₀` and `c₁` that avoid the critical values, dense between the critical values of `f₀` and
of `f₁`. Let `k`
be a commutative ring whose only unit is `1`, such as `ZMod 2`, and let `S₀` and `S₁` be twisting
chain systems on the trajectory spaces of `X₀` and of `X₁` representing their fundamental classes
relative to the boundaries.

Then every continuation space `N(x, y)` has a class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` whose image in the local homology at every unbroken
configuration generates it, the fundamental class relative to the boundary with coefficients in
`k`, and some continuation chain system from `S₀` to `S₁` along `φ` represents these classes. Its
continuation cocycle gives the direct map of DG Morse complexes along `φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`); for `φ` the identity, where
`isMorseSmaleMap_id_iff` and `contMDiff_id` supply the first hypotheses from a Morse–Smale pair, it
compares the Barraud–Cornea cocycles of two choices of Morse data. -/
theorem exists_continuationChainSystem_isRepresenting
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
    [CommRing k] [Subsingleton kˣ]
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
      (fun x y ↦ hX₁.morseBrokenTrajectorySpaceBoundary c₁ x y) μ₁) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset
          (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν :=
  exists_isRepresenting_compl_range h h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁ k
    (fun _ _ ↦ compl_range_subtypeVal_compl) hμ₀ hS₀
    (fun _ _ ↦ compl_range_subtypeVal_compl) hμ₁ hS₁
    fun _ _ ↦ compl_range_subtypeVal_compl

end IsMorseSmaleMap

end

end IsAdaptedPseudoGradient

end TauCeti
