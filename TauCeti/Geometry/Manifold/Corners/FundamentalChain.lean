/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.OrientedChainSystem
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Corners.Boundary
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Corners.Collar
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless

/-!
# Fundamental chains of compact manifolds with corners

Let `X` be a compact Hausdorff charted space modelled on the quadrant `[0, ∞)^(n + 1)`, a compact
topological manifold with corners of dimension `n + 1`, with boundary `∂X`, the points read with a
vanishing coordinate in a chart. No smoothness of the transition maps is assumed. This file proves
the lemma of Barraud and Cornea on fundamental chains of manifolds with corners in this setting,
its inductive step and the induction on the dimension, with coefficients in a commutative ring `k`
whose only unit is `1`, such as `ZMod 2`, and with integral coefficients and orientations.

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
`TauCeti.mapsTo_prodSubspace_compl_preimage_range`), and a cycle `∑ᵢ cᵢ` bounds a representative
of `[X, ∂X]`. This holds for any compact space with an oriented open manifold and a collared
complement
(`TauCeti.HomologicalOrientation.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces`),
and is specialized here to manifolds with corners
(`TauCeti.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces_euclideanQuadrant`). This
is the inductive step of the construction of integral fundamental chains of Barraud, Damian,
Humilière and Oancea.

**Representing chain systems.** The induction on the dimension runs over a whole family: compact
manifolds with corners `M x y`, for `x` and `y` in a finite set graded by `ind`, charted on the
quadrants `[0, ∞)^(ind x - ind y - 1)`, with associative composition maps
`ι x z y : M x z × M z y → ∂M x y` that are open embeddings on the products of the interiors,
whose faces cover a dense part of each boundary and miss each other's interiors, as for the
compactified spaces of Morse or Floer trajectories. Their fundamental classes relative to the
boundary are then represented by a twisting chain system, whose chains have as boundaries the
signed sums of the cross products of the chains of their faces: over a ring whose only unit is `1`
with no orientation hypothesis (in the namespace `TauCeti.TwistingChainSystem`,
`exists_isRepresenting_of_subsingleton_units_euclideanQuadrant`), and with integral coefficients
when the product orientation of each face is `(-1) ^ (ind x - ind z)` times the boundary
orientation
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation_euclideanQuadrant`).
These are the theorems for collared spaces,
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units` and
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`, with their collar,
chart and face-map hypotheses discharged by the quadrant charts: the boundaries are collared, they
are manifolds of one dimension less, charted on `ℝ^(ind x - ind y - 2)` (and empty in dimension
`0`), and each face map carries the boundary of its source off the interior of its face. The
associativity of the composition maps, their landing in the boundaries, their open embedding on
the products of the interiors, the density of the faces, their disjointness and, over `ℤ`, the
orientations of the faces remain hypotheses.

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
* `TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units_euclideanQuadrant`:
  the fundamental classes of a family of compact manifolds with corners with product faces are
  represented by a twisting chain system, when `1` is the only unit of the coefficients.
* `TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation_euclideanQuadrant`:
  the same with integral coefficients, for orientations whose face orientations are the boundary
  orientations up to the signs `(-1) ^ (ind x - ind z)`.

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

namespace TauCeti

/-- The boundary of a compact manifold with corners, of any dimension `d`, is collared, written as
the complement of the range of the inclusion of the interior, the form taken by the relative
fundamental class of an orientation of the interior
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`). -/
theorem isCollared_compl_range_subtypeVal_interior_euclideanQuadrant {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanQuadrant d) Y] :
    IsCollared (Subtype.val : ↥(range (Subtype.val : (𝓡c d).interior Y → Y))ᶜ → Y) := by
  rw [ModelWithCorners.compl_range_subtypeVal_interior]
  exact isCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant_of_compactSpace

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
corners, where several faces meet. This is the case of the interior of `X`, whose complement is
collared, of
`TauCeti.HomologicalOrientation.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces`. -/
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
  -- The boundary is charted on `ℝⁿ`, the model used to glue the face chains.
  have : ChartedSpace (EuclideanSpace ℝ (Fin n))
      ↥(range (Subtype.val : (𝓡c (n + 1)).interior X → X))ᶜ := by
    rw [ModelWithCorners.compl_range_subtypeVal_interior]
    infer_instance
  -- The boundary orientation does not depend on the model of the boundary charts.
  exact o.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces finrank_euclideanSpace_fin
    (ModelWithCorners.isOpen_interior_of_finiteDimensional (𝓡c (n + 1))
      X).isOpenEmbedding_subtypeVal
    isCollared_compl_range_subtypeVal_interior_euclideanQuadrant finrank_euclideanSpace_fin hpq o₁
    o₂ hp hq hj₁ hj₂ hcol₁ hcol₂ g hg hgj e
    (fun i r ↦ (hor i r).trans (by simp only [HomologicalOrientation.coe_boundary_apply])) hU hUg
    hs₁ hs₂ hcyc

/-! ### Representing chain systems of manifolds with corners -/

/-- Charts on the boundary of a manifold with corners of any dimension `d`, modelled on
`ℝ^(d - 1)`, with the boundary written as the complement of the range of the inclusion of the
interior: the charts of `TauCeti.euclideanQuadrantBoundaryChartedSpace` when `d = m + 1`, and the
empty atlas when `d = 0`, where the boundary is empty. They serve only to meet the hypothesis of
the theorems for collared spaces that each boundary is a manifold of one dimension less; the
statements below do not involve them. -/
@[instance_reducible]
private noncomputable def complRangeInteriorChartedSpace :
    (d : ℕ) → (Y : Type) → [TopologicalSpace Y] → [ChartedSpace (EuclideanQuadrant d) Y] →
      ChartedSpace (EuclideanSpace ℝ (Fin (d - 1)))
        ↥(range (Subtype.val : (𝓡c d).interior Y → Y))ᶜ
  | 0, Y, _, _ =>
    have : IsEmpty ↥(range (Subtype.val : (𝓡c 0).interior Y → Y))ᶜ := by
      rw [ModelWithCorners.compl_range_subtypeVal_interior,
        ModelWithCorners.Boundaryless.boundary_eq_empty]
      infer_instance
    ChartedSpace.empty _ _
  | m + 1, Y, _, _ => by
    rw [ModelWithCorners.compl_range_subtypeVal_interior]
    exact euclideanQuadrantBoundaryChartedSpace m Y

section System

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type}
  [∀ x y, TopologicalSpace (M x y)] [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)]
  [∀ x y, ChartedSpace (EuclideanQuadrant (ind x - ind y - 1).toNat) (M x y)]
  {ι : ∀ x y z, C(M x y × M y z, M x z)}

/-- **Representing chain systems of compact manifolds with corners, when `1` is the only unit**
(Barraud–Cornea, Lemma 2.2, by induction on the dimension). Let `k` be a commutative ring whose
only unit is `1`, such as `ZMod 2`, and let each `M x y`, for `x` and `y` in a finite set graded
by `ind`, be a compact Hausdorff charted space modelled on the quadrant
`[0, ∞)^(ind x - ind y - 1)`, a compact topological manifold with corners. Suppose that:

* when `ind y < ind x`, `μ x y ∈ H(M x y, ∂M x y; k)` is a fundamental class relative to the
  boundary, such as the unique one given in every dimension by
  `TauCeti.existsUnique_isFundamentalClassRel` with the collar
  `TauCeti.isCollared_compl_range_subtypeVal_interior_euclideanQuadrant`;
* the composition maps `ι x z y : M x z × M z y → M x y` are associative, land in the boundary
  `∂M x y`, and are open embeddings into `∂M x y` on the products of the interiors;
* the interiors of these faces are together dense in `∂M x y`, and the face of every other `z'`
  misses the interior of the face of `z`.

Then some twisting chain system represents the classes `μ`: the fundamental chains relative to the
boundary can be chosen so that the boundary of each is the sum of the cross products of the
fundamental chains of its faces. No collar or chart of the boundaries is assumed, and nothing is
checked at the corners, where several faces meet. -/
theorem TwistingChainSystem.exists_isRepresenting_of_subsingleton_units_euclideanQuadrant
    {k : Type} [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y, ((TopPair.ofSubset ((range (Subtype.val :
      (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ :
        Set (TopCat.of (M x y)))).cubicalChainComplex k).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y, ind y < ind x → IsFundamentalClassRel (μ x y))
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))
    (hιA : ∀ x z y, ind y < ind z → ind z < ind x → ∀ p, ι x z y p ∈
      (range (Subtype.val : (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ)
    (hιj : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x),
      IsOpenEmbedding fun r : (𝓡c (ind x - ind z - 1).toNat).interior (M x z) ×
          (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
        (ι x z y).codRestrict _ (hιA x z y hyz hzx) ((r.1 : M x z), (r.2 : M z y)))
    (hU : ∀ x y, ind y + 1 < ind x → Dense {a : ↥(range (Subtype.val :
      (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ | ∃ z, ind y < ind z ∧
        ind z < ind x ∧ (a : M x y) ∈ range fun r : (𝓡c (ind x - ind z - 1).toNat).interior
          (M x z) × (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
            ι x z y ((r.1 : M x z), (r.2 : M z y))})
    (hUι : ∀ x z z' y, ind y < ind z' → ind z' < ind x → z' ≠ z →
      Disjoint (range (ι x z' y)) (range fun r : (𝓡c (ind x - ind z - 1).toNat).interior
        (M x z) × (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
          ι x z y ((r.1 : M x z), (r.2 : M z y)))) :
    ∃ S : TwistingChainSystem ind ι k,
      S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (Subtype.val :
        (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ) μ := by
  have hj (x y : P) := (ModelWithCorners.isOpen_interior_of_finiteDimensional
    (𝓡c (ind x - ind y - 1).toNat) (M x y)).isOpenEmbedding_subtypeVal
  have hcol (x y : P) := isCollared_compl_range_subtypeVal_interior_euclideanQuadrant
    (d := (ind x - ind y - 1).toNat) (Y := M x y)
  let _ := fun x y ↦ complRangeInteriorChartedSpace (ind x - ind y - 1).toNat (M x y)
  exact TwistingChainSystem.exists_isRepresenting_of_subsingleton_units
    (M := fun x y ↦ TopCat.of (M x y)) hj
    (F := fun x y ↦ EuclideanSpace ℝ (Fin (ind x - ind y - 1).toNat))
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (E := fun x y ↦ EuclideanSpace ℝ (Fin ((ind x - ind y - 1).toNat - 1)))
    (fun _ _ _ ↦ by rw [finrank_euclideanSpace_fin]; omega) (fun x y _ ↦ hcol x y)
    (fun x y h ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y h)) hι hιA hιj hU hUι
    fun x z y hyz hzx ↦ mapsTo_prodSubspace_compl_preimage_range
      (F₁ := EuclideanSpace ℝ (Fin (ind x - ind z - 1).toNat))
      (F₂ := EuclideanSpace ℝ (Fin (ind z - ind y - 1).toNat)) (hj x z) (hj z y) (hcol x z)
      (hcol z y) _ _ (hιj x z y hyz hzx)

/-- **Representing chain systems of oriented compact manifolds with corners** (Barraud, Damian,
Humilière and Oancea, Proposition 5.2.6, by induction on the dimension). Let each `M x y`, for `x`
and `y` in a finite set graded by `ind`, be a compact Hausdorff charted space modelled on the
quadrant `[0, ∞)^(ind x - ind y - 1)`, whose interior carries an orientation `o x y` when
`ind y < ind x`, and let `μ x y = [M x y, ∂M x y]` be its integral relative fundamental class in
normalized cubical homology (`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`).
Suppose that:

* the composition maps `ι x z y : M x z × M z y → M x y` are associative, land in the boundary
  `∂M x y`, and are open embeddings `φ` into `∂M x y` on the products of the interiors;
* the interiors of these faces are together dense in `∂M x y`, and the face of every other `z'`
  misses the interior of the face of `z`;
* at each point `r` of the product of the interiors of `M x z` and `M z y`, the local orientation
  of the product of `o x z` and `o z y`, carried along `φ`, is `(-1) ^ (ind x - ind z)` times the
  image in the local homology of `∂M x y` at `φ r` of the boundary `∂[M x y, ∂M x y]`, which is
  the local orientation of the boundary orientation
  (`TauCeti.HomologicalOrientation.coe_boundary_apply`).

Then some twisting chain system with integral coefficients represents the classes `μ`: the
fundamental chains relative to the boundary can be chosen so that the boundary of each is the
signed sum of the cross products of the fundamental chains of its faces, the relation
`∂s_{x,y} = Σ_z (-1) ^ (ind x - ind z) s_{x,z} × s_{z,y}` of BDHO (5.12). No collar or chart of
the boundaries is assumed. -/
theorem TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation_euclideanQuadrant
    (o : ∀ x y, ind y < ind x → HomologicalOrientation
      ((𝓡c (ind x - ind y - 1).toNat).interior (M x y))
        (EuclideanSpace ℝ (Fin (ind x - ind y - 1).toNat)) (ind x - ind y - 1).toNat)
    {μ : ∀ x y, ((TopPair.ofSubset ((range (Subtype.val :
      (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ :
        Set (TopCat.of (M x y)))).cubicalChainComplex ℤ).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y (h : ind y < ind x), μ x y = (o x y h).cubicalFundamentalClassRel
      finrank_euclideanSpace_fin (ModelWithCorners.isOpen_interior_of_finiteDimensional
        (𝓡c (ind x - ind y - 1).toNat) (M x y)).isOpenEmbedding_subtypeVal
      ((compl_compl _).symm.trans (congrArg compl Subtype.range_coe.symm))
      (isCollared_compl_range_subtypeVal_interior_euclideanQuadrant
        (d := (ind x - ind y - 1).toNat) (Y := M x y)))
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))
    (hιA : ∀ x z y, ind y < ind z → ind z < ind x → ∀ p, ι x z y p ∈
      (range (Subtype.val : (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ)
    (hιj : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x),
      IsOpenEmbedding fun r : (𝓡c (ind x - ind z - 1).toNat).interior (M x z) ×
          (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
        (ι x z y).codRestrict _ (hιA x z y hyz hzx) ((r.1 : M x z), (r.2 : M z y)))
    (hU : ∀ x y, ind y + 1 < ind x → Dense {a : ↥(range (Subtype.val :
      (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ | ∃ z, ind y < ind z ∧
        ind z < ind x ∧ (a : M x y) ∈ range fun r : (𝓡c (ind x - ind z - 1).toNat).interior
          (M x z) × (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
            ι x z y ((r.1 : M x z), (r.2 : M z y))})
    (hUι : ∀ x z z' y, ind y < ind z' → ind z' < ind x → z' ≠ z →
      Disjoint (range (ι x z' y)) (range fun r : (𝓡c (ind x - ind z - 1).toNat).interior
        (M x z) × (𝓡c (ind z - ind y - 1).toNat).interior (M z y) ↦
          ι x z y ((r.1 : M x z), (r.2 : M z y))))
    (hor : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x)
      (r : (𝓡c (ind x - ind z - 1).toNat).interior (M x z) ×
        (𝓡c (ind z - ind y - 1).toNat).interior (M z y)),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hιj x z y hyz hzx) r
          ((ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
      (ind x - ind z).negOnePow • singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ι x z y).codRestrict _ (hιA x z y hyz hzx) ((r.1 : M x z), (r.2 : M z y)))
        ((ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat)
        ((TopPair.ofSubset (X := TopCat.of (M x y)) (range (Subtype.val :
          (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (ind x - ind y - 1).toNat
            ((ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat) (by omega)
            ((o x y (by omega)).fundamentalClassRel finrank_euclideanSpace_fin
              (ModelWithCorners.isOpen_interior_of_finiteDimensional
                (𝓡c (ind x - ind y - 1).toNat) (M x y)).isOpenEmbedding_subtypeVal
              ((compl_compl _).symm.trans (congrArg compl Subtype.range_coe.symm))
              (isCollared_compl_range_subtypeVal_interior_euclideanQuadrant
                (d := (ind x - ind y - 1).toNat) (Y := M x y))))) :
    ∃ S : TwistingChainSystem ind ι ℤ,
      S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (Subtype.val :
        (𝓡c (ind x - ind y - 1).toNat).interior (M x y) → M x y))ᶜ) μ := by
  have hj (x y : P) := (ModelWithCorners.isOpen_interior_of_finiteDimensional
    (𝓡c (ind x - ind y - 1).toNat) (M x y)).isOpenEmbedding_subtypeVal
  have hcol (x y : P) := isCollared_compl_range_subtypeVal_interior_euclideanQuadrant
    (d := (ind x - ind y - 1).toNat) (Y := M x y)
  let _ := fun x y ↦ complRangeInteriorChartedSpace (ind x - ind y - 1).toNat (M x y)
  refine TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation hj
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (E := fun x y ↦ EuclideanSpace ℝ (Fin ((ind x - ind y - 1).toNat - 1)))
    (fun _ _ _ ↦ by rw [finrank_euclideanSpace_fin]; omega) (fun x y _ ↦ hcol x y) o hμ hι hιA
    hιj hU hUι
    (fun x z y hyz hzx ↦ mapsTo_prodSubspace_compl_preimage_range
      (F₁ := EuclideanSpace ℝ (Fin (ind x - ind z - 1).toNat))
      (F₂ := EuclideanSpace ℝ (Fin (ind z - ind y - 1).toNat)) (hj x z) (hj z y) (hcol x z)
      (hcol z y) _ _ (hιj x z y hyz hzx))
    fun x z y hyz hzx r ↦ ?_
  rw [hor x z y hyz hzx r, HomologicalOrientation.coe_boundary_apply]

end System

end TauCeti
