/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Corners.Boundary
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Corners.Collar

/-!
# Fundamental chains of compact manifolds with corners

Let `X` be a compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, a compact
topological manifold with corners of dimension `n + 1`, with boundary `∂X`, the points read with a
vanishing coordinate in a chart. No smoothness of the transition maps is assumed. Let `k` be a
commutative ring whose only unit is `1`, such as `ZMod 2`. This file proves the lemma of Barraud
and Cornea on fundamental chains of manifolds with corners in this setting.

* Exactly one class `[X, ∂X]` of the relative cubical homology `Hₙ₊₁(X, ∂X; k)` is a fundamental
  class relative to the boundary (`TauCeti.existsUnique_isFundamentalClassRel_euclideanQuadrant`):
  its image in the local homology generates it at every interior point. The interior is a manifold
  without boundary and the boundary is collared in `X`, which is the setting of
  `TauCeti.existsUnique_isFundamentalClassRel`.
* Its boundary `∂[X, ∂X] ∈ Hₙ(∂X; k)` generates the local homology of `∂X` at every point
  (`TauCeti.span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant`), corners included. The
  boundary is itself a compact topological `n`-manifold without boundary
  (`TauCeti.euclideanQuadrantBoundaryChartedSpace`), and this local generation is the defining
  property of its fundamental class.
* **Fundamental chains from faces**
  (`TauCeti.exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant`). Let the
  boundary be covered by closed pieces `Fᵢ`, the faces, and let `Uᵢ` be sets, such as their
  interiors, whose union is dense in `∂X` and such that `Uᵢ` meets no other face. Let `cᵢ` be
  `n`-chains of `∂X` supported in `Fᵢ` whose sum is a cycle, and suppose that each `cᵢ` is a
  fundamental chain of its face near every point `a` of `Uᵢ`: a relative cycle of
  `(∂X, ∂X ∖ {a})` whose class generates that local homology group. Then some `(n + 1)`-chain of
  `X` represents `[X, ∂X]` and has boundary `∑ᵢ cᵢ`.

The last statement is the inductive step of Barraud–Cornea's construction of fundamental chains
(Lemma 2.2 of *Lagrangian intersections and the Serre spectral sequence*). In their setting each
face is the image of a product `Yᵢ × Zᵢ` of lower-dimensional manifolds with corners, and `cᵢ` is
the push-forward of the cross product of fundamental chains of `Yᵢ` and `Zᵢ`, already constructed
by induction on the dimension; the local hypothesis on `cᵢ` is then a local Künneth statement
(`TauCeti.span_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair_eq_top`). Nothing is
checked at the corners, where several faces meet: the class of a cycle of the closed manifold
`∂X` is determined by its local images on a dense set (`TauCeti.isRepresentingCycle_of_eq_sum`),
and with coefficients whose only unit is `1` the local homology `Hₙ(∂X, ∂X ∖ {a}; k) ≅ k` has a
single generator (`TauCeti.eq_of_span_cubicalHomology_eq_top`). So the glued cycle `∑ᵢ cᵢ`
represents `∂[X, ∂X]`, and it bounds a representative of `[X, ∂X]`
(`TauCeti.IsRepresentingCycle.exists_isRepresentingChain`).

The spaces lie in the lowest universe, the universe of the model `ℝⁿ` of the boundary.

## Main results

* `TauCeti.existsUnique_isFundamentalClassRel_euclideanQuadrant`: a compact topological manifold
  with corners has a unique fundamental class relative to its boundary when `1` is the only unit of
  the coefficients.
* `TauCeti.span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant`: the boundary of that class
  generates the local homology of the boundary at every point.
* `TauCeti.exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant`: a cycle of
  the boundary glued from fundamental chains of the faces bounds a fundamental chain of `X`
  relative to its boundary.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), 657–722, Lemma 2.2 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6.
-/

public section

noncomputable section

open Set Module CategoryTheory Limits
open scoped Manifold

namespace TauCeti

variable (k : Type) [CommRing k] [Subsingleton kˣ] {n : ℕ} {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanQuadrant (n + 1)) X]

omit [T2Space X] [CompactSpace X] in
/-- The boundary of a manifold with corners is the complement of the range of the inclusion of its
interior. -/
private theorem compl_range_subtypeVal_interior_euclideanQuadrant :
    (range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ = (𝓡c (n + 1)).boundary X := by
  rw [Subtype.range_coe, ModelWithCorners.compl_interior]

/-- **The fundamental class of a compact manifold with corners relative to its boundary.** Let `X`
be a compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, and `k` a
commutative ring whose only unit is `1`, such as `ZMod 2`. Then exactly one class of the relative
cubical homology `Hₙ₊₁(X, ∂X; k)` is a fundamental class relative to the boundary `∂X`: its image in
the local homology `Hₙ₊₁(X, X ∖ {r}; k)` generates it at every interior point `r`. -/
theorem existsUnique_isFundamentalClassRel_euclideanQuadrant :
    ∃! ν : ((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalChainComplex
      k).homology (n + 1), IsFundamentalClassRel ν :=
  existsUnique_isFundamentalClassRel k (E := EuclideanSpace ℝ (Fin (n + 1)))
    finrank_euclideanSpace_fin
    (ModelWithCorners.isOpen_interior_of_finiteDimensional (𝓡c (n + 1))
      X).isOpenEmbedding_subtypeVal
    (by rw [← compl_range_subtypeVal_interior_euclideanQuadrant, compl_compl])
    isCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant_of_compactSpace

/-- The boundary of a manifold with corners is collared, written as the complement of the range of
the inclusion of the interior. -/
private theorem isCollared_compl_range_subtypeVal_interior_euclideanQuadrant :
    IsCollared (Subtype.val :
      ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ → X) := by
  rw [compl_range_subtypeVal_interior_euclideanQuadrant]
  exact isCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant_of_compactSpace

/-- `TauCeti.span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant` for any set `B` equal to
the boundary written as the complement of the range of the inclusion of the interior. -/
private theorem span_homologyMap_cubicalHomologyδ_eq_top_of_compl_range_eq {k : Type} [Ring k]
    {B : Set (TopCat.of X)}
    (hB : (range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ = B)
    {ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology (n + 1)}
    (hν : IsFundamentalClassRel ν) (a : B) :
    (k ∙ (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
      (TopPair.ofSubset ({a}ᶜ : Set B)).map)) n).hom
        (((TopPair.ofSubset B).cubicalHomologyδ k (n + 1) n rfl).hom ν)) = ⊤ := by
  subst hB
  exact span_homologyMap_cubicalHomologyδ_eq_top
    isCollared_compl_range_subtypeVal_interior_euclideanQuadrant rfl ν
    ((isFundamentalClassRel_compl_range_iff ν).1 hν) a

/-- **The boundary of the fundamental class is a fundamental class of the boundary.** Let `X` be a
compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, and `ν` a class of
`Hₙ₊₁(X, ∂X; k)` which is a fundamental class relative to the boundary. Then the image of its
boundary `∂ν ∈ Hₙ(∂X; k)` in the local cubical homology `Hₙ(∂X, ∂X ∖ {a}; k)` generates it at every
point `a` of the boundary, corners included. Any ring of coefficients will do. -/
theorem span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant {k : Type} [Ring k]
    {ν : ((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalChainComplex
      k).homology (n + 1)} (hν : IsFundamentalClassRel ν) (a : (𝓡c (n + 1)).boundary X) :
    (k ∙ (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
      (TopPair.ofSubset ({a}ᶜ : Set ((𝓡c (n + 1)).boundary X))).map)) n).hom
        (((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalHomologyδ k
          (n + 1) n rfl).hom ν)) = ⊤ :=
  span_homologyMap_cubicalHomologyδ_eq_top_of_compl_range_eq
    compl_range_subtypeVal_interior_euclideanQuadrant hν a

variable {k} in
/-- **Fundamental chains of a compact manifold with corners, glued from its faces** (Barraud and
Cornea, Lemma 2.2). Let `X` be a compact Hausdorff charted space modelled on the quadrant
`[0, ∞)^(n + 1)`, and `k` a commutative ring whose only unit is `1`, such as `ZMod 2`. Let `cᵢ`,
for `i` in a finite type, be `n`-chains of the boundary `∂X` whose sum is a cycle, each supported
in a set `Fᵢ` (a face of `X`), and let `Uᵢ` be sets (the interiors of the faces) with dense union
in `∂X`, `Uᵢ` meeting no other face `Fⱼ`. Suppose that at every point `a` of `Uᵢ` the chain `cᵢ`
is a relative cycle of `(∂X, ∂X ∖ {a})` whose class generates the local homology
`Hₙ(∂X, ∂X ∖ {a}; k)`. Then some `(n + 1)`-chain `s` of `X` represents a fundamental class of `X`
relative to its boundary and has differential `∑ᵢ cᵢ`. -/
theorem exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant
    {ι : Type*} [Fintype ι]
    (c : ι → NormalizedCubicalChain
      (TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).snd k n)
    (hcyc : cubicalChainDifferential (TopCat.of X) k (cubicalChainLof _ k n
      (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal ((𝓡c (n + 1)).boundary X)) n
        (∑ i, c i))) = 0)
    {F U : ι → Set (TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).snd}
    (hcF : ∀ i, c i ∈ NormalizedCubicalChain.supportedIn k (F i) n)
    (hFU : ∀ i j, j ≠ i → Disjoint (F j) (U i)) (hU : Dense (⋃ i, U i))
    (hc : ∀ i, ∀ a ∈ U i, ∃ ξ, (TopPair.ofSubset ({a}ᶜ : Set (TopPair.ofSubset (X := TopCat.of X)
      ((𝓡c (n + 1)).boundary X)).snd)).IsCubicalRepresentative k (c i) ξ ∧ k ∙ ξ = ⊤) :
    ∃ (ν : ((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalChainComplex
        k).homology (n + 1)) (s : normalizedCubicalChainAlgebra (TopCat.of X) k),
      IsFundamentalClassRel ν ∧ IsRepresentingChain s ν ∧
        cubicalChainDifferential (TopCat.of X) k s = cubicalChainLof _ k n
          (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal ((𝓡c (n + 1)).boundary X)) n
            (∑ i, c i)) := by
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClassRel_euclideanQuadrant k (n := n) (X := X)
  -- The boundary is a compact manifold of dimension `n`.
  have : CompactSpace ((𝓡c (n + 1)).boundary X) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary_of_finiteDimensional (𝓡c (n + 1)) X).isCompact
  -- The ambient space of the boundary pair is the boundary, with the same charts.
  have : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).snd :=
    inferInstanceAs (ChartedSpace _ ((𝓡c (n + 1)).boundary X))
  -- On the interior of each face, the face chain represents the image of `∂ν`: both generate the
  -- local homology of the boundary, which has a single generator.
  have hc' : ∀ i, ∀ a ∈ U i, (TopPair.ofSubset ({a}ᶜ : Set (TopPair.ofSubset (X := TopCat.of X)
      ((𝓡c (n + 1)).boundary X)).snd)).IsCubicalRepresentative k (c i)
        ((HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
          (TopPair.ofSubset ({a}ᶜ : Set (TopPair.ofSubset (X := TopCat.of X)
            ((𝓡c (n + 1)).boundary X)).snd)).map)) n).hom
          (((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalHomologyδ k
            (n + 1) n rfl).hom ν)) := by
    intro i a ha
    obtain ⟨ξ, hξ, hξtop⟩ := hc i a ha
    have h := span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant hν a
    rwa [← eq_of_span_cubicalHomology_eq_top (E := EuclideanSpace ℝ (Fin n))
      finrank_euclideanSpace_fin a hξtop h]
  obtain ⟨s, hs, hds⟩ := (isRepresentingCycle_map_sum (E := EuclideanSpace ℝ (Fin n))
    finrank_euclideanSpace_fin c hcyc hcF hFU hU hc').exists_isRepresentingChain rfl
  exact ⟨ν, s, hν, hs, hds⟩

end TauCeti
