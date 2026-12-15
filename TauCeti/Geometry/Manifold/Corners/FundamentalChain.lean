/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.OrientedChainSystem
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Corners.Boundary
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Corners.Collar

/-!
# Fundamental chains of compact manifolds with corners

Let `X` be a compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, a compact
topological manifold with corners of dimension `n + 1`, with boundary `∂X`, the points read with a
vanishing coordinate in a chart. No smoothness of the transition maps is assumed. This file proves
the inductive step of the lemma of Barraud and Cornea on fundamental chains of manifolds with
corners in this setting, with coefficients in a commutative ring `k` whose only unit is `1`, such
as `ZMod 2`, and with integral coefficients and orientations.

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

**With integral coefficients** the class `[X, ∂X]` is that of an orientation `o` of the interior
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`), and the local generators are no
longer unique: the face chains must carry the right orientations. Let each face be the image of a
map `gᵢ : X₁ᵢ × X₂ᵢ → ∂X` from a product of two compact spaces with oriented manifold interiors and
collared boundaries, and `cᵢ = (-1) ^ eᵢ gᵢ*(s₁ᵢ × s₂ᵢ)` the signed push-forward of the cross
product of chains representing their relative fundamental classes. If along the interior of each
face the product orientation is `(-1) ^ eᵢ` times the boundary orientation of `∂X`
(`TauCeti.HomologicalOrientation.boundary`), then `cᵢ` represents the image of `∂[X, ∂X]` at
every interior point of its face (`TauCeti.HomologicalOrientation.face_eq_negOnePow_smul_boundary`;
the face map carries the boundary of its product off that interior,
`TauCeti.mapsTo_prodSubspace_compl_range`), and a cycle `∑ᵢ cᵢ` bounds a representative of
`[X, ∂X]`
(`TauCeti.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces_euclideanQuadrant`). This
is the inductive step of the construction of integral fundamental chains of Barraud, Damian,
Humilière and Oancea.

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
* `TauCeti.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces_euclideanQuadrant`: with
  integral coefficients, a cycle glued from the signed cross products of fundamental chains of
  product faces, whose product orientations are the boundary orientation up to the same signs,
  bounds a chain representing the relative fundamental class of an orientation of `X`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), 657–722, Lemma 2.2 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and its proof,
  with orientations.
-/

public section

noncomputable section

open Set Module CategoryTheory Limits Topology
open scoped Manifold TensorProduct
open MonoidalCategory

namespace TauCeti

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanQuadrant (n + 1)) X]

/-- **The fundamental class of a compact manifold with corners relative to its boundary.** Let `X`
be a compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, and `k` a ring
whose only unit is `1` and in which one-sided inverses are inverses, such as `ZMod 2`. Then exactly
one class of the relative cubical homology `Hₙ₊₁(X, ∂X; k)` is a fundamental class relative to the
boundary `∂X`: its image in the local homology `Hₙ₊₁(X, X ∖ {r}; k)` generates it at every interior
point `r`. -/
theorem existsUnique_isFundamentalClassRel_euclideanQuadrant (k : Type) [Ring k]
    [IsDedekindFiniteMonoid k] [Subsingleton kˣ] :
    ∃! ν : ((TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).cubicalChainComplex
      k).homology (n + 1), IsFundamentalClassRel ν :=
  existsUnique_isFundamentalClassRel k (E := EuclideanSpace ℝ (Fin (n + 1)))
    finrank_euclideanSpace_fin
    (ModelWithCorners.isOpen_interior_of_finiteDimensional (𝓡c (n + 1))
      X).isOpenEmbedding_subtypeVal
    (by rw [← ModelWithCorners.compl_range_subtypeVal_interior, compl_compl])
    isCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant_of_compactSpace

/-- The boundary of a compact manifold with corners is collared, written as the complement of the
range of the inclusion of the interior, the form taken by the relative fundamental class of an
orientation of the interior (`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`). -/
theorem isCollared_compl_range_subtypeVal_interior_euclideanQuadrant :
    IsCollared (Subtype.val :
      ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ → X) := by
  rw [ModelWithCorners.compl_range_subtypeVal_interior]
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
    (𝓡c (n + 1)).compl_range_subtypeVal_interior hν a

/-- **Chains of a compact manifold with corners glued from faces.** The common step of
`TauCeti.exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant` and
`TauCeti.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces_euclideanQuadrant`, for
any class `ν` of `Hₙ₊₁(X, ∂X; k)` and any set `B` equal to the boundary: if the `n`-chains `cᵢ` of
`∂X`, supported in faces `Fᵢ`, sum to a cycle and represent the image of `∂ν` in the local homology
at every point of `Uᵢ`, then some `(n + 1)`-chain representing `ν` has differential `∑ᵢ cᵢ`. -/
private theorem exists_isRepresentingChain_of_faces_of_eq {k : Type} [CommRing k]
    {B : Set (TopCat.of X)} (hB : (𝓡c (n + 1)).boundary X = B)
    (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology (n + 1)) {ι : Type*} [Fintype ι]
    (c : ι → NormalizedCubicalChain (TopPair.ofSubset B).snd k n)
    (hcyc : cubicalChainDifferential (TopCat.of X) k (cubicalChainLof _ k n
      (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal B) n (∑ i, c i))) = 0)
    {F U : ι → Set (TopPair.ofSubset B).snd}
    (hcF : ∀ i, c i ∈ NormalizedCubicalChain.supportedIn k (F i) n)
    (hFU : ∀ i j, j ≠ i → Disjoint (F j) (U i)) (hU : Dense (⋃ i, U i))
    (hc : ∀ i, ∀ a ∈ U i,
      (TopPair.ofSubset ({a}ᶜ : Set (TopPair.ofSubset B).snd)).IsCubicalRepresentative k (c i)
        ((HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map
          (TopPair.ofSubset ({a}ᶜ : Set (TopPair.ofSubset B).snd)).map)) n).hom
            (((TopPair.ofSubset B).cubicalHomologyδ k (n + 1) n rfl).hom ν))) :
    ∃ s : normalizedCubicalChainAlgebra (TopCat.of X) k, IsRepresentingChain s ν ∧
      cubicalChainDifferential (TopCat.of X) k s = cubicalChainLof _ k n
        (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal B) n (∑ i, c i)) := by
  subst hB
  -- The boundary is a compact manifold of dimension `n`.
  have : CompactSpace ((𝓡c (n + 1)).boundary X) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary_of_finiteDimensional (𝓡c (n + 1)) X).isCompact
  -- The ambient space of the boundary pair is the boundary, with the same charts.
  have : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).snd :=
    inferInstanceAs (ChartedSpace _ ((𝓡c (n + 1)).boundary X))
  exact (isRepresentingCycle_map_sum (E := EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin c
    hcyc hcF hFU hU hc).exists_isRepresentingChain rfl

/-- **Fundamental chains of a compact manifold with corners, glued from its faces** (the inductive
step of Barraud and Cornea, Lemma 2.2). Let `X` be a compact Hausdorff charted space modelled on
the quadrant `[0, ∞)^(n + 1)`, and `k` a commutative ring whose only unit is `1`, such as
`ZMod 2`. Let `cᵢ`, for `i` in a finite type, be `n`-chains of the boundary `∂X` whose sum is a
cycle, each supported in a set `Fᵢ` (a face of `X`), and let `Uᵢ` be sets (the interiors of the
faces) with dense union in `∂X`, `Uᵢ` meeting no other face `Fⱼ`. Suppose that at every point `a`
of `Uᵢ` the chain `cᵢ` is a relative cycle of `(∂X, ∂X ∖ {a})` whose class generates the local
homology `Hₙ(∂X, ∂X ∖ {a}; k)`. Then some `(n + 1)`-chain `s` of `X` represents a fundamental class
of `X` relative to its boundary and has differential `∑ᵢ cᵢ`. -/
theorem exists_isFundamentalClassRel_isRepresentingChain_of_faces_euclideanQuadrant
    {k : Type} [CommRing k] [Subsingleton kˣ] {ι : Type*} [Fintype ι]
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
  -- The ambient space of the boundary pair is the boundary, with the same charts.
  have : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (TopPair.ofSubset (X := TopCat.of X) ((𝓡c (n + 1)).boundary X)).snd :=
    inferInstanceAs (ChartedSpace _ ((𝓡c (n + 1)).boundary X))
  -- On the interior of each face, the face chain represents the image of `∂ν`: both generate the
  -- local homology of the boundary, which has a single generator.
  obtain ⟨s, hs, hds⟩ := exists_isRepresentingChain_of_faces_of_eq rfl ν c hcyc hcF hFU hU
    fun i a ha ↦ by
      obtain ⟨ξ, hξ, hξtop⟩ := hc i a ha
      have h := span_homologyMap_cubicalHomologyδ_eq_top_euclideanQuadrant hν a
      rwa [← eq_of_span_cubicalHomology_eq_top (E := EuclideanSpace ℝ (Fin n))
        finrank_euclideanSpace_fin a hξtop h]
  exact ⟨ν, s, hν, hs, hds⟩

omit [T2Space X] [CompactSpace X] in
/-- A face map `g : X₁ × X₂ → ∂X` which is an open embedding on the product of the interiors
carries the boundary of the product off the interior of its face: the interiors of `X₁` and `X₂`
are dense, since their complements are collared, and locally compact, since they are manifolds
(`TauCeti.mapsTo_prodSubspace_compl_range`). -/
private theorem mapsTo_prodSubspace_compl_preimage_range {X₁ X₂ N₁ N₂ F₁ F₂ : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T2Space X₁] [T2Space X₂] [TopologicalSpace N₁]
    [TopologicalSpace N₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] [ChartedSpace F₁ N₁]
    [ChartedSpace F₂ N₂] {j₁ : N₁ → X₁} {j₂ : N₂ → X₂} (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) (hcol₁ : IsCollared (Subtype.val : ↥(range j₁)ᶜ → X₁))
    (hcol₂ : IsCollared (Subtype.val : ↥(range j₂)ᶜ → X₂)) {B : Set X} (g : C(X₁ × X₂, X))
    (hg : ∀ r, g r ∈ B)
    (hgj : IsOpenEmbedding fun r : N₁ × N₂ ↦ g.codRestrict B hg (j₁ r.1, j₂ r.2)) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range j₁)ᶜ : Set (TopCat.of X₁))).fst ⊗
        (TopPair.ofSubset ((range j₂)ᶜ : Set (TopCat.of X₂))).fst)) (g.codRestrict B hg))
      ((TopPair.ofSubset ((range j₁)ᶜ : Set (TopCat.of X₁))).prodSubspace
        (TopPair.ofSubset ((range j₂)ᶜ : Set (TopCat.of X₂))))
      (Subtype.val ⁻¹' range fun r : N₁ × N₂ ↦ g (j₁ r.1, j₂ r.2))ᶜ := by
  have := ChartedSpace.locallyCompactSpace F₁ N₁
  have := ChartedSpace.locallyCompactSpace F₂ N₂
  have hd₁ := hcol₁.dense_compl_range
  have hd₂ := hcol₂.dense_compl_range
  rw [Subtype.range_coe, compl_compl] at hd₁ hd₂
  refine (mapsTo_prodSubspace_compl_range (X₁ := TopCat.of X₁) (X₂ := TopCat.of X₂)
    hj₁.continuous hj₂.continuous hd₁ hd₂ _ hgj).mono_right (compl_subset_compl.2 ?_)
  rintro z ⟨r, hr⟩
  exact ⟨r, Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ _).trans hr)⟩

/-- **Oriented fundamental chains of a compact manifold with corners, glued from product faces**
(the inductive step of Barraud and Cornea, Lemma 2.2, with the orientations of Barraud, Damian,
Humilière and Oancea, Proposition 5.2.6). Let `X` be a compact Hausdorff charted space modelled on
the quadrant `[0, ∞)^(n + 1)` whose interior carries an orientation `o`, and let `[X, ∂X]` be its
integral relative fundamental class in normalized cubical homology
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`). The boundary
`∂X = X ∖ interior X` is a closed `n`-manifold; it is charted here on any finite-dimensional `F`,
and oriented by the boundary orientation of `o` (`TauCeti.HomologicalOrientation.boundary`).

Let the faces of `X`, indexed by a finite type, be the images of maps `gᵢ : X₁ᵢ × X₂ᵢ → ∂X`, where
each `Xⱼᵢ` is a compact Hausdorff space containing an open copy `jⱼᵢ(Nⱼᵢ)` of an oriented manifold,
of dimensions `pᵢ` and `qᵢ` with `pᵢ + qᵢ = n`, whose complement `∂Xⱼᵢ` is collared, such as a
compact manifold with corners of lower dimension. Suppose that:

* `gᵢ` is an open embedding into `∂X` on `N₁ᵢ × N₂ᵢ`, the interior of the face, along which the
  product orientation is `(-1) ^ eᵢ` times the boundary orientation;
* the interiors of the faces are together dense in `∂X`, and every other face misses the interior
  of the face `i`;
* `s₁ᵢ` and `s₂ᵢ` are chains representing the relative fundamental classes of `X₁ᵢ` and `X₂ᵢ`, and
  the signed sum `∑ᵢ (-1) ^ eᵢ gᵢ*(s₁ᵢ × s₂ᵢ)` of their cross products, pushed forward to `X`, is a
  cycle.

Then some chain of `X` represents `[X, ∂X]` and has differential that signed sum. With
coefficients `ℤ` this is the step of the induction on dimension which constructs integral
fundamental chains of manifolds with corners from those of their faces; nothing is checked at the
corners, where several faces meet. -/
theorem exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces_euclideanQuadrant
    (o : HomologicalOrientation ((𝓡c (n + 1)).interior X) (EuclideanSpace ℝ (Fin (n + 1))) (n + 1))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ]
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} (hpq : ∀ i, p i + q i = n)
    {X₁ X₂ N₁ N₂ : ι → Type} [∀ i, TopologicalSpace (X₁ i)] [∀ i, TopologicalSpace (X₂ i)]
    [∀ i, T2Space (X₁ i)] [∀ i, T2Space (X₂ i)] [∀ i, CompactSpace (X₁ i)]
    [∀ i, CompactSpace (X₂ i)] [∀ i, TopologicalSpace (N₁ i)] [∀ i, TopologicalSpace (N₂ i)]
    [∀ i, T2Space (N₁ i)] [∀ i, T2Space (N₂ i)] {F₁ F₂ : ι → Type}
    [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)] [∀ i, FiniteDimensional ℝ (F₁ i)]
    [∀ i, NormedAddCommGroup (F₂ i)] [∀ i, NormedSpace ℝ (F₂ i)] [∀ i, FiniteDimensional ℝ (F₂ i)]
    [∀ i, ChartedSpace (F₁ i) (N₁ i)] [∀ i, ChartedSpace (F₂ i) (N₂ i)]
    (o₁ : ∀ i, HomologicalOrientation (N₁ i) (F₁ i) (p i))
    (o₂ : ∀ i, HomologicalOrientation (N₂ i) (F₂ i) (q i))
    (hp : ∀ i, finrank ℝ (F₁ i) = p i) (hq : ∀ i, finrank ℝ (F₂ i) = q i)
    {j₁ : ∀ i, N₁ i → X₁ i} {j₂ : ∀ i, N₂ i → X₂ i} (hj₁ : ∀ i, IsOpenEmbedding (j₁ i))
    (hj₂ : ∀ i, IsOpenEmbedding (j₂ i))
    (hcol₁ : ∀ i, IsCollared (Subtype.val : ↥(range (j₁ i))ᶜ → X₁ i))
    (hcol₂ : ∀ i, IsCollared (Subtype.val : ↥(range (j₂ i))ᶜ → X₂ i))
    (g : ∀ i, C(X₁ i × X₂ i, X))
    (hg : ∀ i r, g i r ∈ (range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ)
    (hgj : ∀ i, IsOpenEmbedding fun r : N₁ i × N₂ i ↦
      (g i).codRestrict _ (hg i) (j₁ i r.1, j₂ i r.2))
    (e : ι → ℤ)
    (hor : ∀ i (r : N₁ i × N₂ i),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hgj i) r
          (p i + q i)).hom (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
            singleton_prod_singleton.ge (p i + q i)
            (localHomologyCross {r.1} {r.2} (p i) (q i) ((o₁ i r.1).val ⊗ₜ (o₂ i r.2).val))) =
        (e i).negOnePow • (o.boundary finrank_euclideanSpace_fin
          (ModelWithCorners.isOpen_interior_of_finiteDimensional (𝓡c (n + 1))
            X).isOpenEmbedding_subtypeVal
          ((compl_compl _).symm.trans (congrArg compl Subtype.range_coe.symm))
          isCollared_compl_range_subtypeVal_interior_euclideanQuadrant (m := p i + q i)
          (by rw [hpq i]) (F := F) ((g i).codRestrict _ (hg i) (j₁ i r.1, j₂ i r.2))).val)
    (hU : Dense {a : ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ |
      ∃ i, (a : X) ∈ range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2)})
    (hUg : ∀ i i', i' ≠ i →
      Disjoint (range (g i')) (range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2)))
    {s₁ : ∀ i, normalizedCubicalChainAlgebra (X₁ i) ℤ}
    {s₂ : ∀ i, normalizedCubicalChainAlgebra (X₂ i) ℤ}
    (hs₁ : ∀ i, IsRepresentingChain (X := TopCat.of (X₁ i)) (s₁ i)
      ((o₁ i).cubicalFundamentalClassRel (hp i) (hj₁ i) (by rw [Subtype.range_coe, compl_compl])
        (hcol₁ i)))
    (hs₂ : ∀ i, IsRepresentingChain (X := TopCat.of (X₂ i)) (s₂ i)
      ((o₂ i).cubicalFundamentalClassRel (hq i) (hj₂ i) (by rw [Subtype.range_coe, compl_compl])
        (hcol₂ i)))
    (hcyc : cubicalChainDifferential (TopCat.of X) ℤ
      (∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i)) = 0) :
    ∃ s : normalizedCubicalChainAlgebra (TopCat.of X) ℤ,
      IsRepresentingChain s (o.cubicalFundamentalClassRel finrank_euclideanSpace_fin
        (ModelWithCorners.isOpen_interior_of_finiteDimensional (𝓡c (n + 1))
          X).isOpenEmbedding_subtypeVal
        ((compl_compl _).symm.trans (congrArg compl Subtype.range_coe.symm))
        isCollared_compl_range_subtypeVal_interior_euclideanQuadrant) ∧
      cubicalChainDifferential (TopCat.of X) ℤ s =
        ∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i) := by
  -- Relative cycles representing the classes of the two factors of each face.
  choose a ha ha' using fun i ↦ (isRepresentingChain_iff _ _).1 (hs₁ i)
  choose b hb hb' using fun i ↦ (isRepresentingChain_iff _ _).1 (hs₂ i)
  -- The face chains: the signed cross products of the representatives, carried to `∂X`.
  let c (i : ι) : NormalizedCubicalChain
      ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ ℤ n :=
    (e i).negOnePow • NormalizedCubicalChain.map ℤ ((g i).codRestrict _ (hg i)) n
      (NormalizedCubicalChain.cast ℤ (hpq i)
        (NormalizedCubicalChain.crossProduct _ _ ℤ _ _ (a i) (b i)))
  -- The signed sum of the pairings is the sum of the face chains, pushed forward from `∂X`.
  have hsum : ∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i) =
      cubicalChainLof _ ℤ n (NormalizedCubicalChain.map ℤ (ContinuousMap.subtypeVal _) n
        (∑ i, c i)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ha i, ← hb i, cubicalChainSumPairing_lof_lof_eq_subtypeVal _ _ (hg i) (hpq i),
      map_zsmul_unit, map_zsmul_unit]
  rw [hsum] at hcyc ⊢
  refine exists_isRepresentingChain_of_faces_of_eq
    (ModelWithCorners.compl_range_subtypeVal_interior (𝓡c (n + 1))).symm _ c hcyc
    (F := fun i ↦ range ((g i).codRestrict _ (hg i)))
    (U := fun i ↦ Subtype.val ⁻¹' range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2))
    (fun i ↦ ?_) (fun i i' hi ↦ Set.disjoint_left.2 ?_) (Dense.mono ?_ hU) (fun i z hz ↦ ?_)
  · simp only [c, Units.smul_def]
    exact zsmul_mem (NormalizedCubicalChain.map_mem_supportedIn_range ℤ _ _) _
  · rintro _ ⟨r, rfl⟩ hr
    exact Set.disjoint_left.1 (hUg i i' hi) ⟨r, rfl⟩ (by simpa using hr)
  · rintro z ⟨i, hz⟩
    exact Set.mem_iUnion.2 ⟨i, hz⟩
  · -- On the interior of the face, the cross product of the fundamental classes of the factors is
    -- `(-1) ^ eᵢ` times the image of `∂[X, ∂X]`, since the product orientation is `(-1) ^ eᵢ` times
    -- the boundary orientation; the sign of the face chain cancels that sign.
    have hm := (mapsTo_prodSubspace_compl_preimage_range (F₁ := F₁ i) (F₂ := F₂ i) (hj₁ i)
      (hj₂ i) (hcol₁ i) (hcol₂ i) (g i) (hg i) (hgj i)).mono_right
        (compl_subset_compl.2 (singleton_subset_iff.2 hz))
    exact isCubicalRepresentative_zsmul_map_crossProduct (hpq i) (ha' i) (hb' i) _ hm _
      (HomologicalOrientation.face_eq_negOnePow_smul_boundary (o₁ i) (o₂ i) (hp i) (hq i)
        (hj₁ i) (hj₂ i) (hcol₁ i) (hcol₂ i) X o finrank_euclideanSpace_fin _
        isCollared_compl_range_subtypeVal_interior_euclideanQuadrant rfl (hpq i)
        (g i) (hg i) (hgj i) (e i) (hor i) hz hm)

end TauCeti
