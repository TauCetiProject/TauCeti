/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized

/-!
# The faces of the parametrized spaces

Let `f₀` and `f₁` be smooth functions on compact boundaryless manifolds `M` and `M'`, `f₁` Morse,
with adapted pseudo-gradients `X₀` and `X₁`, and let `Φ : [0, 1] × M → M'` be a homotopy. The
parametrized space `H(x, r)` along `Φ` from a critical point `x` of `f₀` to a critical point `r` of
`f₁` (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) is the space of triples of a
parameter `λ ∈ [0, 1]`, a broken half-trajectory of `X₀` leaving `x` and a broken half-trajectory of
`X₁` arriving at `r`, matched by `Φ λ`. Its boundary `∂H(x, r)`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary`) is the union of the images of
the two end inclusions and of two kinds of composition maps
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary_eq_iUnion_range`):

* *the ends*, `j₀ : N₀(x, r) → H(x, r)` and `j₁ : N₁(x, r) → H(x, r)`, placing a continuation
  configuration along `Φ 0` or `Φ 1` at that parameter
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl`);
* *at the source*, `κH : L₀(x, z) × H(z, r) → H(x, r)`, putting a broken trajectory of `X₀` in front
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceSourceComp`);
* *at the target*, `κH' : H(x, w) × L₁(w, r) → H(x, r)`, putting a broken trajectory of `X₁` behind
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp`).

This file shows that the boundary is assembled from these faces in the way that representing
parametrized chain systems require
(`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`), as
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face` does for the continuation spaces. The
*interior* of an end is the image of the unbroken configurations of the continuation space at that
end, and the interior of a face at the source or at the target is the image of the product of the
unbroken parts of its two factors. The unbroken part of `H(z, r)` has its parameter in `(0, 1)`
(`TauCeti.IsAdaptedPseudoGradient.notMem_morseParametrizedSpaceBoundary`), so the interior of a face
at the source or at the target misses both ends. Throughout, no level of `c₀` is a critical value
of `f₀`, no level of `c₁` is a critical value of `f₁`, and the levels are assumed dense between the
critical values.

Every configuration is the slice inclusion, at its own parameter `λ`, of a continuation
configuration along `Φ λ`, and the composition maps are the composition maps of these continuation
spaces placed at `λ`. So the facts about the faces of the continuation spaces carry over.

* A configuration broken at the source is the composite at the source, at its first break `z`, of
  an unbroken trajectory of `X₀` from `x` to `z` and a configuration from `z` to `r`
  (`TauCeti.IsAdaptedPseudoGradient.exists_morseParametrizedSpaceSourceComp_eq`); one broken at the
  target is the composite at the target, at its last break `w`, of a configuration from `x` to `w`
  and an unbroken trajectory of `X₁` from `w` to `r`
  (`TauCeti.IsAdaptedPseudoGradient.exists_morseParametrizedSpaceTargetComp_eq`).
* Both composition maps are embeddings
  (`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseParametrizedSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseParametrizedSpaceTargetComp`), and so are the
  end inclusions (`TauCeti.IsAdaptedPseudoGradient.isClosedEmbedding_morseParametrizedSpaceIncl`).
  Being injective, they carry the boundary of their source off the interior of their face.
* The interior of a face meets no other face
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseParametrizedSpaceSourceComp_image` and its
  companions). It is exactly the part of the boundary outside the other faces
  (`TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceIncl_compl`,
  `TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceSourceComp_compl_prod_compl`,
  `TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceTargetComp_compl_prod_compl`).

Under the Morse–Smale condition, for Morse functions and countably many levels:

* the faces are closed, as compact images of compact spaces or as images of closed embeddings, and
  so is the boundary, a finite union of faces
  (`IsMorseSmale.isClosed_morseParametrizedSpaceBoundary`), so the unbroken configurations form an
  open subset;
* the end inclusions and both kinds of composition maps are open embeddings of the unbroken parts
  into the boundary (`IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceIncl_compl`,
  `IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl`,
  `IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl`).

The interiors of the faces are dense in the boundary as soon as the parametrized spaces of the
faces at the source and at the target are the closures of their unbroken configurations
(`TauCeti.IsAdaptedPseudoGradient.dense_morseParametrizedSpaceFaceInterior`): a broken
configuration is a composite at its first or last break whose second or first factor is then a
limit of unbroken configurations, and a configuration at an end with both half-trajectories unbroken
lies in the interior of that end. That the parametrized spaces are the closures of their unbroken
configurations is proved along Morse–Smale homotopies with Morse–Smale ends in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Dense`: by gluing along a smooth
homotopy, and from the collars of the boundaries along a homotopy of class `C¹`.

With the unbroken trajectories, the unbroken continuation configurations and the unbroken
parametrized configurations as interiors, these facts supply the face hypotheses `hj₀j`, `hj₁j`,
`hκHj`, `hκH'j`, the disjointness hypotheses `hV₀κH`, `hV₀κH'`, `hV₁κH`, `hV₁κH'`, `hUj₀`, `hUj₁`,
`hUκH`, `hUκH'`, `hU'j₀`, `hU'j₁`, `hU'κH`, `hU'κH'`, and the density hypothesis `hU` up to that
density, of `TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units` for
the parametrized spaces; the disjointness hypotheses `hV₀j₁` and `hV₁j₀` are
`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseParametrizedSpaceIncl_zero_one`. The charts
and collars of the boundaries are in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Corner`, and the local generators
are not treated here.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceFaceInterior`: the union of the interiors
  of the faces.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_morseParametrizedSpaceSourceComp_eq`, `exists_morseParametrizedSpaceTargetComp_eq`: a
  broken configuration is a composite at its first break at the source or its last break at the
  target.
* `mem_range_morseParametrizedSpaceSourceComp_iff`,
  `mem_range_morseParametrizedSpaceTargetComp_iff`: a configuration breaks where one of its two
  half-trajectories does.
* `isEmbedding_morseParametrizedSpaceSourceComp`, `isEmbedding_morseParametrizedSpaceTargetComp`:
  the composition maps are embeddings.
* `image_morseParametrizedSpaceIncl_compl`,
  `image_morseParametrizedSpaceSourceComp_compl_prod_compl`,
  `image_morseParametrizedSpaceTargetComp_compl_prod_compl`: the interiors of the faces.
* `IsMorseSmale.isClosed_morseParametrizedSpaceBoundary`: the boundary is closed.
* `IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceIncl_compl`,
  `IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl`,
  `IsMorseSmale.isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl`: the interiors
  of the faces are open in the boundary.
* `IsMorseSmale.isOpen_morseParametrizedSpaceFaceInterior`,
  `IsMorseSmale.exists_homeomorph_sum_sigma_morseParametrizedSpaceFaceInterior`: together they form
  an open subset of the boundary, a disjoint union of unbroken continuation spaces and of products
  of unbroken spaces.
* `dense_morseParametrizedSpaceFaceInterior`: they are dense in it when the unbroken configurations
  are dense in the parametrized spaces of the faces.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the parametrized spaces
  of continuation trajectories and the chain homotopies between continuation maps).
-/

public section

open Function Set Topology unitInterval
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {Φ : C(I × M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-- **A configuration broken at the source is a composite at its first break.** A configuration of
`H(x, r)` whose half-trajectory of `X₀` is broken is the composite at the source, at some critical
point `z` of `f₀`, of an unbroken trajectory of `X₀` from `x` to `z` and a configuration from `z`
to `r`, with the same parameter. -/
theorem exists_morseParametrizedSpaceSourceComp_eq {x : criticalPoints 𝓘(ℝ, E) f₀} {r : M'}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r}
    (hw : w.val.2.1 ∈ hX₀.morseLatourCellBoundary c₀ x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
      (d : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r),
      a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧ d.val.1 = w.val.1 ∧
        hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (a, d) = w := by
  -- Break the slice of `w` in the continuation space along `Φ λ`, and place it back at `λ`.
  obtain ⟨uv, huv⟩ := (range_morseParametrizedSpaceIncl _ _ _).ge (rfl : w.val.1 = w.val.1)
  obtain ⟨z, a, d, ha, had⟩ :=
    exists_morseContinuationSpaceSourceComp_eq hc₀ (uv := uv)
      (by rwa [← huv, coe_morseParametrizedSpaceIncl_apply] at hw)
  refine ⟨z, a, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 z r d, ha,
    congrArg Prod.fst (coe_morseParametrizedSpaceIncl_apply _ _ _ _), ?_⟩
  rw [← morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp, had, huv]

/-- **A configuration broken at the target is a composite at its last break.** A configuration of
`H(p, r)` whose half-trajectory of `X₁` is broken is the composite at the target, at some critical
point `w` of `f₁`, of a configuration from `p` to `w` and an unbroken trajectory of `X₁` from `w` to
`r`, with the same parameter. -/
theorem exists_morseParametrizedSpaceTargetComp_eq {p : M} {r : criticalPoints 𝓘(ℝ, E') f₁}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r}
    (hw : w.val.2.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r) :
    ∃ (y : criticalPoints 𝓘(ℝ, E') f₁) (e : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y)
      (b : hX₁.morseBrokenTrajectorySpace c₁ y r),
      b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ y r ∧ e.val.1 = w.val.1 ∧
        hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y r (e, b) = w := by
  -- Break the slice of `w` in the continuation space along `Φ λ`, and place it back at `λ`.
  obtain ⟨uv, huv⟩ := (range_morseParametrizedSpaceIncl _ _ _).ge (rfl : w.val.1 = w.val.1)
  obtain ⟨y, e, b, hb, heb⟩ :=
    exists_morseContinuationSpaceTargetComp_eq hc₁ (uv := uv)
      (by rwa [← huv, coe_morseParametrizedSpaceIncl_apply] at hw)
  refine ⟨y, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 p y e, b, hb,
    congrArg Prod.fst (coe_morseParametrizedSpaceIncl_apply _ _ _ _), ?_⟩
  rw [← morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp, heb, huv]

/-- **The configurations broken at the source at `z`** are those whose half-trajectory of `X₀`
breaks at `z`. -/
theorem mem_range_morseParametrizedSpaceSourceComp_iff {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r} :
    w ∈ range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r) ↔
      w.val.2.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z) := by
  refine ⟨fun ⟨ad, had⟩ ↦ ⟨(ad.1, ad.2.val.2.1), ?_⟩, fun hw ↦ ?_⟩
  · rw [← had, coe_morseParametrizedSpaceSourceComp_apply]
  · -- Break the slice of `w` in the continuation space along `Φ λ`, and place it back at `λ`.
    obtain ⟨uv, huv⟩ := (range_morseParametrizedSpaceIncl _ _ _).ge (rfl : w.val.1 = w.val.1)
    rw [← huv, coe_morseParametrizedSpaceIncl_apply] at hw
    obtain ⟨⟨a, d⟩, had⟩ := (mem_range_morseContinuationSpaceSourceComp_iff hc₀).2 hw
    exact ⟨(a, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 z r d), by
      rw [← morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp, had, huv]⟩

/-- **The configurations broken at the target at `y`** are those whose half-trajectory of `-X₁`
breaks at `y`. -/
theorem mem_range_morseParametrizedSpaceTargetComp_iff {p : M} {y r : criticalPoints 𝓘(ℝ, E') f₁}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r} :
    w ∈ range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y r) ↔
      w.val.2.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (Set.equivOfEq criticalPoints_neg.symm r)
        (Set.equivOfEq criticalPoints_neg.symm y)) := by
  refine ⟨fun ⟨eb, heb⟩ ↦ ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y r eb.2,
    eb.1.val.2.2), ?_⟩, fun hw ↦ ?_⟩
  · rw [← heb, coe_morseParametrizedSpaceTargetComp_apply hX₀ Φ hX₁ hf₁ hc₁]
  · -- Break the slice of `w` in the continuation space along `Φ λ`, and place it back at `λ`.
    obtain ⟨uv, huv⟩ := (range_morseParametrizedSpaceIncl _ _ _).ge (rfl : w.val.1 = w.val.1)
    rw [← huv, coe_morseParametrizedSpaceIncl_apply] at hw
    obtain ⟨⟨e, b⟩, heb⟩ := (mem_range_morseContinuationSpaceTargetComp_iff hc₁).2 hw
    exact ⟨(hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 p y e, b), by
      rw [← morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp, heb, huv]⟩

/-! ### The composition maps are embeddings -/

/-- **The composition maps breaking at the source are embeddings.** A composite at the source keeps
the parameter, composes in the Latour cell of `X₀`, an embedding
(`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseLatourCellComp`), and keeps the half-trajectory
of `X₁`. -/
theorem isEmbedding_morseParametrizedSpaceSourceComp (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : M') :
    IsEmbedding (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ (c₁ := c₁) hc₀ x y r) := by
  refine .of_comp (map_continuous _) continuous_subtypeVal ?_
  -- Forget the matching condition, move the parameter to the front, reassociate, and compose in
  -- the Latour cell of `X₀`.
  have hcomp : Subtype.val ∘ hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ (c₁ := c₁) hc₀ x y r =
      Prod.map id (Prod.map (hX₀.morseLatourCellComp hc₀ x y) id ∘
          (Homeomorph.prodAssoc _ _ _).symm) ∘
        Homeomorph.prodAssoc _ _ _ ∘ Prod.map (Homeomorph.prodComm _ _) id ∘
          (Homeomorph.prodAssoc _ _ _).symm ∘ Prod.map id Subtype.val := by
    funext w
    rw [Function.comp_apply, coe_morseParametrizedSpaceSourceComp_apply]
    -- What remains unfolds `Prod.map` and the associativity and commutativity of products.
    rfl
  rw [hcomp]
  exact (IsEmbedding.id.prodMap (((hX₀.isEmbedding_morseLatourCellComp hc₀ x y).prodMap
      IsEmbedding.id).comp (Homeomorph.prodAssoc _ _ _).symm.isEmbedding)).comp
    ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp
      (((Homeomorph.prodComm _ _).isEmbedding.prodMap IsEmbedding.id).comp
        ((Homeomorph.prodAssoc _ _ _).symm.isEmbedding.comp
          (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))))

/-- **The composition maps breaking at the target are embeddings.** A composite at the target keeps
the parameter and the half-trajectory of `X₀`, and composes in the Latour cell of `-X₁` the
backward reading of the trajectory of `X₁`; both the backward reading and the composition maps of
the Latour cells are embeddings. -/
theorem isEmbedding_morseParametrizedSpaceTargetComp (p : M) (y z : criticalPoints 𝓘(ℝ, E') f₁) :
    IsEmbedding (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ (c₀ := c₀) hc₁ p y z) := by
  refine .of_comp (map_continuous _) continuous_subtypeVal ?_
  -- Forget the matching condition, reassociate, read the trajectory of `X₁` backwards, and
  -- compose in the Latour cell of `-X₁`.
  have hcomp : Subtype.val ∘ hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ (c₀ := c₀) hc₁ p y z =
      Prod.map id (Prod.map id ((hX₁.neg hf₁).morseLatourCellComp
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y) ∘
        Prod.map (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z) id ∘
          Homeomorph.prodComm _ _) ∘ Homeomorph.prodAssoc _ _ _) ∘
        Homeomorph.prodAssoc _ _ _ ∘ Prod.map Subtype.val id := by
    funext w
    rw [Function.comp_apply, coe_morseParametrizedSpaceTargetComp_apply]
    -- What remains unfolds `Prod.map` and the associativity and commutativity of products.
    rfl
  rw [hcomp]
  refine (IsEmbedding.id.prodMap ((IsEmbedding.id.prodMap ?_).comp
      (Homeomorph.prodAssoc _ _ _).isEmbedding)).comp
    ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp
      ((IsEmbedding.subtypeVal (p := (· ∈ hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y))).prodMap
        IsEmbedding.id))
  exact ((hX₁.neg hf₁).isEmbedding_morseLatourCellComp _ _ _).comp
    (((hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z).isEmbedding.prodMap
      IsEmbedding.id).comp (Homeomorph.prodComm _ _).isEmbedding)

/-! ### The faces of the boundary -/

section Faces

variable (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-- **The ends miss the interiors of the faces at the source.** A composite at the source of any
trajectory and an unbroken configuration has its parameter in `(0, 1)`, so it lies at neither end of
the homotopy. -/
theorem disjoint_range_morseParametrizedSpaceIncl_image_sourceComp {t : I} (ht : t = 0 ∨ t = 1)
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} :
    Disjoint (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r))
      (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r ''
        (univ ×ˢ (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨uv, rfl⟩ ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  have h₀ := congrArg (fun w ↦ w.val.1) h
  simp only [coe_morseParametrizedSpaceSourceComp_apply, coe_morseParametrizedSpaceIncl_apply] at h₀
  obtain ⟨⟨hpos, hlt⟩, -, -⟩ := notMem_morseParametrizedSpaceBoundary.1 hd
  rcases ht with rfl | rfl
  · exact hpos.ne' h₀
  · exact hlt.ne h₀

/-- **The ends miss the interiors of the faces at the target.** A composite at the target of an
unbroken configuration and any trajectory has its parameter in `(0, 1)`, so it lies at neither end
of the homotopy. -/
theorem disjoint_range_morseParametrizedSpaceIncl_image_targetComp {t : I} (ht : t = 0 ∨ t = 1)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁} :
    Disjoint (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r))
      (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ univ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨uv, rfl⟩ ⟨⟨e, b⟩, ⟨he, -⟩, h⟩
  have h₀ := congrArg (fun w ↦ w.val.1) h
  simp only [coe_morseParametrizedSpaceTargetComp_apply, coe_morseParametrizedSpaceIncl_apply] at h₀
  obtain ⟨⟨hpos, hlt⟩, -, -⟩ := notMem_morseParametrizedSpaceBoundary.1 he
  rcases ht with rfl | rfl
  · exact hpos.ne' h₀
  · exact hlt.ne h₀

/-- **The faces at the source miss the interiors of the ends.** For levels dense between `f₀ z` and
`f₀ x`, the half-trajectory of `X₀` of a composite at the source at `z` is broken, while that of an
unbroken continuation configuration placed at an end is not. -/
theorem disjoint_range_morseParametrizedSpaceSourceComp_image_incl (t : I)
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hdense : Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀)) :
    Disjoint (range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r))
      (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a, d⟩, rfl⟩ ⟨uv, huv, h⟩
  have h₁ := congrArg (fun w ↦ w.val.2.1) h
  simp only [coe_morseParametrizedSpaceSourceComp_apply, coe_morseParametrizedSpaceIncl_apply] at h₁
  refine huv (mem_morseContinuationSpaceBoundary.2 (Or.inl ?_))
  rw [h₁]
  exact hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _

/-- **The faces at the target miss the interiors of the ends.** For levels dense between `f₁ r` and
`f₁ w`, the half-trajectory of `X₁` of a composite at the target at `w` is broken, while that of an
unbroken continuation configuration placed at an end is not. -/
theorem disjoint_range_morseParametrizedSpaceTargetComp_image_incl (t : I)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense : Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁)) :
    Disjoint (range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r))
      (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨e, b⟩, rfl⟩ ⟨uv, huv, h⟩
  have h₂ := congrArg (fun w ↦ w.val.2.2) h
  simp only [coe_morseParametrizedSpaceIncl_apply] at h₂
  exact huv (mem_morseContinuationSpaceBoundary.2 (Or.inr (h₂ ▸
    snd_snd_morseParametrizedSpaceTargetComp_mem_morseLatourCellBoundary hc₁ hdense _)))

include hdense₀ in
/-- **A face at the source misses the interior of every other face at the source.** For critical
points `z' ≠ z` of `f₀`, and levels dense between the critical values, no composite at the source
at `z'` is a composite at the source at `z` of an unbroken trajectory and an unbroken
configuration: their half-trajectories of `X₀` would be concatenations at `z'` and at `z` in the
Latour cell of `x`, the second broken exactly once
(`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseLatourCellComp_image`). -/
theorem disjoint_range_morseParametrizedSpaceSourceComp_image
    {x z' z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hz : z' ≠ z) :
    Disjoint (range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z' r))
      (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a', d'⟩, rfl⟩ ⟨⟨a, d⟩, ⟨ha, hd⟩, h⟩
  have h₁ := congrArg (fun w ↦ w.val.2.1) h
  simp only [coe_morseParametrizedSpaceSourceComp_apply] at h₁
  exact disjoint_left.1 (hX₀.disjoint_range_morseLatourCellComp_image hc₀ hdense₀ hz)
    ⟨(a', d'.val.2.1), rfl⟩
    ⟨(a, d.val.2.1), ⟨ha, fun hu ↦ hd (mem_morseParametrizedSpaceBoundary.2
      (Or.inr (Or.inr (Or.inl hu))))⟩, h₁⟩

/-- **The faces at the target miss the interiors of the faces at the source.** For levels dense
between `f₁ r` and `f₁ w`, the half-trajectory of `X₁` of a composite at the target at `w` is
broken, while that of a composite at the source of any trajectory and an unbroken configuration is
not. -/
theorem disjoint_range_morseParametrizedSpaceTargetComp_image_sourceComp
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense : Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁)) :
    Disjoint (range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r))
      (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r ''
        (univ ×ˢ (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨e, b⟩, rfl⟩ ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  have h₂ := congrArg (fun w ↦ w.val.2.2) h
  simp only [coe_morseParametrizedSpaceSourceComp_apply] at h₂
  have hv : d.val.2.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r :=
    h₂ ▸ snd_snd_morseParametrizedSpaceTargetComp_mem_morseLatourCellBoundary hc₁ hdense _
  exact hd (mem_morseParametrizedSpaceBoundary.2 (Or.inr (Or.inr (Or.inr hv))))

/-- **The faces at the source miss the interiors of the faces at the target.** For levels dense
between `f₀ z` and `f₀ x`, the half-trajectory of `X₀` of a composite at the source at `z` is
broken, while that of a composite at the target of an unbroken configuration and any trajectory is
not. -/
theorem disjoint_range_morseParametrizedSpaceSourceComp_image_targetComp
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense : Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀)) :
    Disjoint (range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r))
      (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ univ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a, d⟩, rfl⟩ ⟨⟨e, b⟩, ⟨he, -⟩, h⟩
  have hu : e.val.2.1 ∈ hX₀.morseLatourCellBoundary c₀ x := by
    have h₁ := congrArg (fun w ↦ w.val.2.1) h
    simp only [coe_morseParametrizedSpaceSourceComp_apply,
      coe_morseParametrizedSpaceTargetComp_apply] at h₁
    rw [h₁]
    exact hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _
  exact he (mem_morseParametrizedSpaceBoundary.2 (Or.inr (Or.inr (Or.inl hu))))

include hdense₁ in
/-- **A face at the target misses the interior of every other face at the target.** For critical
points `w' ≠ w` of `f₁`, and levels dense between the critical values, no composite at the target
at `w'` is a composite at the target at `w` of an unbroken configuration and an unbroken
trajectory: their half-trajectories of `-X₁` would be concatenations at `w'` and at `w` in the
Latour cell of `r` for `-X₁`, the second broken exactly once. -/
theorem disjoint_range_morseParametrizedSpaceTargetComp_image {p : M}
    {w' w r : criticalPoints 𝓘(ℝ, E') f₁} (hw : w' ≠ w) :
    Disjoint (range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w' r))
      (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w r ''
        ((hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨e', b'⟩, rfl⟩ ⟨⟨e, b⟩, ⟨he, hb⟩, h⟩
  have h₂ := congrArg (fun w ↦ w.val.2.2) h
  simp only [coe_morseParametrizedSpaceTargetComp_apply] at h₂
  -- The levels `-c₁` are dense between the critical values of `-f₁`, and the backward reading of
  -- an unbroken trajectory is unbroken.
  exact disjoint_left.1 ((hX₁.neg hf₁).disjoint_range_morseLatourCellComp_image
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun x y ↦
        Ioo_neg_apply_subset_closure_range_neg hdense₁ (Set.equivOfEq criticalPoints_neg x) y)
      (x := Set.equivOfEq criticalPoints_neg.symm r)
      ((Set.equivOfEq criticalPoints_neg.symm).injective.ne hw))
    ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w' r b', e'.val.2.2), rfl⟩
    ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w r b, e.val.2.2),
      ⟨fun hb' ↦ hb
        ((morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
          hX₁ hf₁ c₁).1 hb'),
        fun hv ↦ he (mem_morseParametrizedSpaceBoundary.2 (Or.inr (Or.inr (Or.inr hv))))⟩, h₂⟩

include hdense₀ hdense₁ in
/-- **The interior of an end.** For `{t, s} = {0, 1}`, the unbroken continuation configurations
along `Φ t` placed at `t` are the points of the boundary that lie on no other face: not at the other
end `s`, and on no face at the source or at the target. -/
theorem image_morseParametrizedSpaceIncl_compl {t s : I} (ht : t = 0 ∨ t = 1)
    (hs : s = 0 ∨ s = 1) (hts : t ≠ s) (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ =
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r \
        (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ s x r) ∪
          (⋃ z, range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r)) ∪
          ⋃ w, range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r)) := by
  ext q
  simp only [mem_sdiff, mem_union, mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨uv, huv, rfl⟩
    refine ⟨morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary ht uv, ⟨⟨fun hq ↦ ?_,
      fun z hz ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceSourceComp_image_incl hc₀ t (hdense₀ x z)) hz
        ⟨uv, huv, rfl⟩⟩,
      fun w hw ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceTargetComp_image_incl hc₁ t (hdense₁ w r)) hw
        ⟨uv, huv, rfl⟩⟩⟩
    -- The configuration has parameter `t`, not `s`.
    rw [range_morseParametrizedSpaceIncl] at hq
    exact hts ((congrArg Prod.fst (coe_morseParametrizedSpaceIncl_apply _ _ _ uv)).symm.trans hq)
  rintro ⟨hq, ⟨hqs, hsrc⟩, htgt⟩
  rw [morseParametrizedSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x)
    fun y ↦ hdense₁ y r] at hq
  -- The configuration lies at an end, and that end is not `s`, so it is `t`.
  have hqt : q ∈ range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r) := by
    rcases hq with ((h0 | h1) | hq) | hq
    · rcases ht with rfl | rfl
      · exact h0
      · rcases hs with rfl | rfl
        · exact (hqs h0).elim
        · exact (hts rfl).elim
    · rcases ht with rfl | rfl
      · rcases hs with rfl | rfl
        · exact (hts rfl).elim
        · exact (hqs h1).elim
      · exact h1
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hq
      exact (hsrc z hz).elim
    · obtain ⟨w, hw⟩ := mem_iUnion.1 hq
      exact (htgt w hw).elim
  obtain ⟨uv, rfl⟩ := hqt
  refine ⟨uv, fun huv ↦ ?_, rfl⟩
  rcases mem_morseContinuationSpaceBoundary.1 huv with hu | hv
  · -- A break at the source of the configuration is a break at the source.
    obtain ⟨z, a, d, -, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hu
    exact hsrc z ⟨(a, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t z r d),
      (morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp hX₀ Φ hX₁ hf₁ hc₀ t x z r a
        d).symm⟩
  · -- A break at the target of the configuration is a break at the target.
    obtain ⟨w, e, b, -, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ hv
    exact htgt w ⟨(hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x w e, b),
      (morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp hX₀ Φ hX₁ hf₁ hc₁ t x w r e
        b).symm⟩

include hdense₀ hdense₁ in
/-- **The interior of a face at the source.** The composites at the source at `z` of an unbroken
trajectory and an unbroken configuration, the configurations broken exactly once, at the source at
`z`, with parameter in `(0, 1)`, are the points of the boundary that lie on no other face: at
neither end, on no face at the source at another critical point of `f₀`, and on no face at the
target. -/
theorem image_morseParametrizedSpaceSourceComp_compl_prod_compl (x z : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) =
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r \
        (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r) ∪
          range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) ∪
          (⋃ (z' : criticalPoints 𝓘(ℝ, E) f₀) (_ : z' ≠ z),
            range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z' r)) ∪
          ⋃ w, range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r)) := by
  ext q
  simp only [mem_sdiff, mem_union, mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary hc₀ (hdense₀ x z) q',
      ⟨⟨fun h0 ↦ disjoint_left.1
          (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀ (Or.inl rfl)) h0
          ⟨q', ⟨mem_univ _, hq'.2⟩, rfl⟩,
        fun h1 ↦ disjoint_left.1
          (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀ (Or.inr rfl)) h1
          ⟨q', ⟨mem_univ _, hq'.2⟩, rfl⟩⟩,
      fun z' hz' hw ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceSourceComp_image hc₀ hdense₀ hz') hw ⟨q', hq', rfl⟩⟩,
      fun w hw ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceTargetComp_image_sourceComp hc₀ hc₁ (hdense₁ w r)) hw
        ⟨q', ⟨mem_univ _, hq'.2⟩, rfl⟩⟩
  rintro ⟨hq, ⟨⟨h0, h1⟩, hsrc⟩, htgt⟩
  rw [morseParametrizedSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x)
    fun y ↦ hdense₁ y r] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact (h0 hq).elim
  · exact (h1 hq).elim
  swap
  · obtain ⟨w, hw⟩ := mem_iUnion.1 hq
    exact (htgt w hw).elim
  obtain ⟨z₀, ⟨a, d⟩, rfl⟩ := mem_iUnion.1 hq
  obtain rfl : z₀ = z := by_contra fun h ↦ hsrc z₀ h ⟨_, rfl⟩
  refine ⟨(a, d), ⟨fun ha ↦ ?_, fun hd ↦ ?_⟩, rfl⟩
  · -- A break of the trajectory at `z''` is a break of the configuration at the source at `z''`.
    obtain ⟨z'', a₁, a₂, -, rfl⟩ :=
      hX₀.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₀ ha
    exact hsrc z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 a₂.property).1 (congrArg Subtype.val h))
      ⟨(a₁, hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ z'' z₀ r (a₂, d)),
        (hX₀.morseParametrizedSpaceSourceComp_assoc Φ hX₁ hf₁ hc₀ x z'' z₀ r a₁ a₂ d).symm⟩
  -- The composite has the parameter of `d`.
  have hpar := congrArg Prod.fst
    (coe_morseParametrizedSpaceSourceComp_apply hX₀ Φ hX₁ hf₁ hc₀ x z₀ r (a, d))
  rcases mem_morseParametrizedSpaceBoundary.1 hd with hd | hd | hd | hd
  · exact h0 ((range_morseParametrizedSpaceIncl _ _ _).ge (hpar.trans hd))
  · exact h1 ((range_morseParametrizedSpaceIncl _ _ _).ge (hpar.trans hd))
  · -- A break at the source of the configuration at `z''` is a break at the source at `z''`.
    obtain ⟨z'', b, e, -, -, rfl⟩ := exists_morseParametrizedSpaceSourceComp_eq hc₀ hd
    exact hsrc z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b.property).1 (congrArg Subtype.val h.symm))
      ⟨(hX₀.morseBrokenTrajectorySpaceComp hc₀ x z₀ z'' (a, b), e),
        hX₀.morseParametrizedSpaceSourceComp_assoc Φ hX₁ hf₁ hc₀ x z₀ z'' r a b e⟩
  · -- A break at the target of the configuration is a break at the target.
    obtain ⟨w, e, b, -, -, rfl⟩ := exists_morseParametrizedSpaceTargetComp_eq hc₁ hd
    exact htgt w ⟨(hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z₀ w (a, e), b),
      hX₀.morseParametrizedSpaceTargetComp_sourceComp Φ hX₁ hf₁ hc₀ hc₁ x z₀ w r a e b⟩

include hdense₀ hdense₁ in
/-- **The interior of a face at the target.** The composites at the target at `w` of an unbroken
configuration and an unbroken trajectory, the configurations broken exactly once, at the target at
`w`, with parameter in `(0, 1)`, are the points of the boundary that lie on no other face: at
neither end, on no face at the source, and on no face at the target at another critical point of
`f₁`. -/
theorem image_morseParametrizedSpaceTargetComp_compl_prod_compl (x : criticalPoints 𝓘(ℝ, E) f₀)
    (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) =
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r \
        (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r) ∪
          range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) ∪
          (⋃ z, range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r)) ∪
          ⋃ (w' : criticalPoints 𝓘(ℝ, E') f₁) (_ : w' ≠ w),
            range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w' r)) := by
  ext q
  simp only [mem_sdiff, mem_union, mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁ (hdense₁ w r) q',
      ⟨⟨fun h0 ↦ disjoint_left.1
          (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁ (Or.inl rfl)) h0
          ⟨q', ⟨hq'.1, mem_univ _⟩, rfl⟩,
        fun h1 ↦ disjoint_left.1
          (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁ (Or.inr rfl)) h1
          ⟨q', ⟨hq'.1, mem_univ _⟩, rfl⟩⟩,
      fun z hz ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceSourceComp_image_targetComp hc₀ hc₁ (hdense₀ x z)) hz
        ⟨q', ⟨hq'.1, mem_univ _⟩, rfl⟩⟩,
      fun w' hw' hw ↦ disjoint_left.1
        (disjoint_range_morseParametrizedSpaceTargetComp_image hc₁ hdense₁ hw') hw ⟨q', hq', rfl⟩⟩
  rintro ⟨hq, ⟨⟨h0, h1⟩, hsrc⟩, htgt⟩
  rw [morseParametrizedSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x)
    fun y ↦ hdense₁ y r] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact (h0 hq).elim
  · exact (h1 hq).elim
  · obtain ⟨z, hz⟩ := mem_iUnion.1 hq
    exact (hsrc z hz).elim
  obtain ⟨w₀, ⟨e, b⟩, rfl⟩ := mem_iUnion.1 hq
  obtain rfl : w₀ = w := by_contra fun h ↦ htgt w₀ h ⟨_, rfl⟩
  refine ⟨(e, b), ⟨fun he ↦ ?_, fun hb ↦ ?_⟩, rfl⟩
  · -- The composite has the parameter of `e`.
    have hpar := congrArg Prod.fst
      (coe_morseParametrizedSpaceTargetComp_apply hX₀ Φ hX₁ hf₁ hc₁ x w₀ r (e, b))
    rcases mem_morseParametrizedSpaceBoundary.1 he with he | he | he | he
    · exact h0 ((range_morseParametrizedSpaceIncl _ _ _).ge (hpar.trans he))
    · exact h1 ((range_morseParametrizedSpaceIncl _ _ _).ge (hpar.trans he))
    · -- A break at the source of the configuration is a break at the source.
      obtain ⟨z, a, e', -, -, rfl⟩ := exists_morseParametrizedSpaceSourceComp_eq hc₀ he
      exact hsrc z ⟨(a, hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ z w₀ r (e', b)),
        (hX₀.morseParametrizedSpaceTargetComp_sourceComp Φ hX₁ hf₁ hc₀ hc₁ x z w₀ r a e' b).symm⟩
    · -- A break at the target of the configuration at `w''` is a break at the target at `w''`.
      obtain ⟨w'', e', b', -, -, rfl⟩ := exists_morseParametrizedSpaceTargetComp_eq hc₁ he
      exact htgt w''
        (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b'.property).1 (congrArg Subtype.val h))
        ⟨(e', hX₁.morseBrokenTrajectorySpaceComp hc₁ w'' w₀ r (b', b)),
          (hX₀.morseParametrizedSpaceTargetComp_assoc Φ hX₁ hf₁ hc₁ x w'' w₀ r e' b' b).symm⟩
  · -- A break of the trajectory at `w''` is a break of the configuration at the target at `w''`.
    obtain ⟨w'', b₁, b₂, -, rfl⟩ :=
      hX₁.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₁ hb
    exact htgt w''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b₁.property).1 (congrArg Subtype.val h.symm))
      ⟨(hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w₀ w'' (e, b₁), b₂),
        hX₀.morseParametrizedSpaceTargetComp_assoc Φ hX₁ hf₁ hc₁ x w₀ w'' r e b₁ b₂⟩

end Faces

/-! ### The interiors of the faces -/

section FaceInterior

variable (hX₀ Φ hX₁ hf₁ c₀ c₁) in
/-- **The interiors of the faces** of the boundary of `H(x, r)`: the unbroken continuation
configurations along `Φ 0` and along `Φ 1` placed at the ends, the composites at the source at some
critical point of `f₀` of an unbroken trajectory and an unbroken configuration, and the composites
at the target at some critical point of `f₁` of an unbroken configuration and an unbroken
trajectory. -/
def morseParametrizedSpaceFaceInterior (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Set (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :=
  {q | (q : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ ∨
    (q : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ ∨
    (∃ z, (q : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) ∨
    ∃ w, (q : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)}

/-- A point of `∂H(x, r)` lies in the interior of a face when it is an unbroken continuation
configuration along `Φ 0` or along `Φ 1` placed at that end, a composite at the source of an
unbroken trajectory and an unbroken configuration, or a composite at the target of an unbroken
configuration and an unbroken trajectory. -/
theorem mem_morseParametrizedSpaceFaceInterior {x : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E') f₁} {q : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r} :
    q ∈ hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r ↔
      (∃ uv : hX₀.morseContinuationSpace (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r,
        uv ∉ hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r ∧
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r uv = q) ∨
      (∃ uv : hX₀.morseContinuationSpace (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r,
        uv ∉ hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r ∧
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r uv = q) ∨
      (∃ (z : criticalPoints 𝓘(ℝ, E) f₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
        (d : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r),
        a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧
          d ∉ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r ∧
            hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (a, d) = q) ∨
      ∃ (w : criticalPoints 𝓘(ℝ, E') f₁) (e : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x w)
        (b : hX₁.morseBrokenTrajectorySpace c₁ w r),
        e ∉ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w ∧
          b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r ∧
            hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r (e, b) = q := by
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr
    ⟨fun ⟨z, q', ⟨ha, hd⟩, hq⟩ ↦ ⟨z, q'.1, q'.2, ha, hd, hq⟩, ?_⟩
    ⟨fun ⟨w, q', ⟨he, hb⟩, hq⟩ ↦ ⟨w, q'.1, q'.2, he, hb, hq⟩, ?_⟩))
  · rintro ⟨z, a, d, ha, hd, hq⟩
    exact ⟨z, (a, d), ⟨ha, hd⟩, hq⟩
  · rintro ⟨w, e, b, he, hb, hq⟩
    exact ⟨w, (e, b), ⟨he, hb⟩, hq⟩

/-- **The interiors of the faces are dense in the boundary when the unbroken configurations are
dense in the parametrized spaces of the faces.** For levels dense between the critical values,
suppose that the parametrized spaces `H(z, r)` and `H(x, w)` are the closures of their unbroken
configurations, for all critical points `z` of `f₀` below `x` and `w` of `f₁` above `r`. A
configuration broken at the source is the composite at its first break `z` of an unbroken
trajectory and a configuration from `z` to `r`, a limit of unbroken configurations; one broken at
the target is the composite at its last break `w` of a configuration from `x` to `w`, a limit of
unbroken configurations, and an unbroken trajectory; and a configuration of the boundary with both
half-trajectories unbroken lies at an end, in the interior of that end. -/
theorem dense_morseParametrizedSpaceFaceInterior
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁))
    (hsrc : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, f₀ z < f₀ x →
      Dense (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)
    (htgt : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ w →
      Dense (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ) :
    Dense (hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) := by
  refine Subtype.dense_iff.2 fun q hq ↦ ?_
  by_cases hu : q.val.2.1 ∈ hX₀.morseLatourCellBoundary c₀ x
  · -- Broken at the source: the configuration after the first break is a limit of unbroken ones.
    obtain ⟨z, a, d, ha, -, rfl⟩ := exists_morseParametrizedSpaceSourceComp_eq hc₀ hu
    refine map_mem_closure
      (f := fun d' ↦ hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (a, d'))
      ((map_continuous _).comp (Continuous.prodMk_right a))
      (hsrc z (hX₀.value_lt_of_mem_morseBrokenTrajectorySpace a.property) d) fun d' hd' ↦ ?_
    exact ⟨⟨_, morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary hc₀
      (hdense₀ z) _⟩, Or.inr (Or.inr (Or.inl ⟨z, (a, d'), ⟨ha, hd'⟩, rfl⟩)), rfl⟩
  by_cases hv : q.val.2.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r
  · -- Broken at the target: the configuration before the last break is a limit of unbroken ones.
    obtain ⟨w, e, b, hb, -, rfl⟩ := exists_morseParametrizedSpaceTargetComp_eq hc₁ hv
    refine map_mem_closure
      (f := fun e' ↦ hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r (e', b))
      ((map_continuous _).comp (Continuous.prodMk_left b))
      (htgt w (hX₁.value_lt_of_mem_morseBrokenTrajectorySpace b.property) e) fun e' he' ↦ ?_
    exact ⟨⟨_, morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁
      (hdense₁ w) _⟩, Or.inr (Or.inr (Or.inr ⟨w, (e', b), ⟨he', hb⟩, rfl⟩)), rfl⟩
  -- Unbroken halves: the configuration lies at an end, as an unbroken continuation configuration.
  refine subset_closure ⟨⟨q, hq⟩, ?_, rfl⟩
  have hend : ∀ t : I, q.val.1 = t →
      q ∈ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r ''
        (hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ := by
    intro t ht
    obtain ⟨uv, rfl⟩ := (range_morseParametrizedSpaceIncl t _ _).ge ht
    refine ⟨uv, fun huv ↦ ?_, rfl⟩
    have hval := congrArg Prod.snd (coe_morseParametrizedSpaceIncl_apply _ _ _ uv)
    rcases mem_morseContinuationSpaceBoundary.1 huv with h | h
    · exact hu (hval ▸ h)
    · exact hv (hval ▸ h)
  rcases mem_morseParametrizedSpaceBoundary.1 hq with h | h | h | h
  · exact Or.inl (hend 0 h)
  · exact Or.inr (Or.inl (hend 1 h))
  · exact (hu h).elim
  · exact (hv h).elim

end FaceInterior

/-! ### Topology of the faces under the Morse–Smale condition -/

namespace IsMorseSmale

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include hc₁ h₀ h₁ hf₀ in
/-- **The faces at the source are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseParametrizedSpaceSourceComp [Countable ι]
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : M') :
    IsClosed (range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ (c₁ := c₁) hc₀ x z r)) := by
  have := h₀.compactSpace_morseBrokenTrajectorySpace hf₀ hc₀ x z
  have := compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) z r
  exact (isCompact_range (map_continuous _)).isClosed

include hc₀ h₀ h₁ hf₀ in
/-- **The faces at the target are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseParametrizedSpaceTargetComp [Countable ι] (p : M)
    (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsClosed (range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ (c₀ := c₀) hc₁ p w r)) := by
  have := h₁.compactSpace_morseBrokenTrajectorySpace hf₁ hc₁ w r
  have := compactSpace_morseParametrizedSpace Φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) p w
  exact (isCompact_range (map_continuous _)).isClosed

include h₀ h₁ hf₀ hc₀ hc₁ in
/-- **The boundary of a parametrized space is closed**, for Morse functions with Morse–Smale
pseudo-gradients and countably many levels, dense between the critical values, none of which is a
critical value. It is the union of the two ends, closed as images of closed embeddings, and of the
faces at the source and at the target, finitely many since a Morse function on a compact manifold
has finitely many critical points. So the unbroken configurations form an open subset. -/
theorem isClosed_morseParametrizedSpaceBoundary [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁)) :
    IsClosed (hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  rw [morseParametrizedSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r hdense₀ hdense₁]
  exact (((isClosedEmbedding_morseParametrizedSpaceIncl 0 _ _).isClosed_range.union
      (isClosedEmbedding_morseParametrizedSpaceIncl 1 _ _).isClosed_range).union
    (isClosed_iUnion_of_finite fun z ↦ isClosed_range_morseParametrizedSpaceSourceComp
      (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z r)).union
    (isClosed_iUnion_of_finite fun w ↦ isClosed_range_morseParametrizedSpaceTargetComp
      (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w r)

variable (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The end inclusions are open embeddings of the unbroken continuation configurations into the
boundary.** For `{t, s} = {0, 1}`, the image of the unbroken configurations along `Φ t`, the
interior of the end `t`, is the part of the boundary outside the closed end `s` and the finitely
many closed faces at the source and at the target
(`TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceIncl_compl`). -/
theorem isOpenEmbedding_morseParametrizedSpaceIncl_compl [Countable ι] {t s : I}
    (ht : t = 0 ∨ t = 1) (hs : s = 0 ∨ s = 1) (hts : t ≠ s) (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpenEmbedding fun uv : ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ ↦
      (⟨hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r uv,
        morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary ht _⟩ :
          hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces other than the end `t`.
  have hclosed := ((isClosedEmbedding_morseParametrizedSpaceIncl s _ _).isClosed_range.union
    (isClosed_iUnion_of_finite fun z ↦ isClosed_range_morseParametrizedSpaceSourceComp
      (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z r)).union
    (isClosed_iUnion_of_finite fun w ↦ isClosed_range_morseParametrizedSpaceTargetComp
      (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w r)
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((isClosedEmbedding_morseParametrizedSpaceIncl (hX₀ := hX₀) (Φ := Φ) (hX₁ := hX₁)
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) t x r).isEmbedding.comp
      IsEmbedding.subtypeVal) _ hclosed
    ((range_comp _ _).trans (by
      rw [Subtype.range_coe]
      exact image_morseParametrizedSpaceIncl_compl (hX₀ := hX₀) (Φ := Φ) (hX₁ := hX₁)
        (hf₁ := hf₁) hc₀ hc₁ hdense₀ hdense₁ ht hs hts x r))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Composition at the source is an open embedding of the product of the unbroken trajectories
and the unbroken configurations into the boundary.** Its image, the interior of the face at `z`, is
the part of the boundary outside the two closed ends, the finitely many closed faces of the other
critical points of `f₀` and the faces at the target
(`TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceSourceComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl [Countable ι]
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpenEmbedding fun q : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
      (⟨hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r (q.1, q.2),
        morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary hc₀ (hdense₀ x z) _⟩ :
          hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces other than the face at `z`.
  have hclosed := ((((isClosedEmbedding_morseParametrizedSpaceIncl 0 _ _).isClosed_range.union
      (isClosedEmbedding_morseParametrizedSpaceIncl 1 _ _).isClosed_range).union
    (isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun (_ : z' ≠ z) ↦
      isClosed_range_morseParametrizedSpaceSourceComp
        (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z' r)).union
    (isClosed_iUnion_of_finite fun w ↦
      isClosed_range_morseParametrizedSpaceTargetComp (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w
        r))
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((isEmbedding_morseParametrizedSpaceSourceComp (hX₀ := hX₀) (Φ := Φ) (hX₁ := hX₁)
      (hf₁ := hf₁) (c₁ := c₁) hc₀ x z r).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _ hclosed
    ((range_restrict_prod _ _ _).trans
      (image_morseParametrizedSpaceSourceComp_compl_prod_compl hc₀ hc₁ hdense₀ hdense₁ x z r))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Composition at the target is an open embedding of the product of the unbroken configurations
and the unbroken trajectories into the boundary.** Its image, the interior of the face at `w`, is
the part of the boundary outside the two closed ends, the faces at the source and the finitely many
closed faces of the other critical points of `f₁`
(`TauCeti.IsAdaptedPseudoGradient.image_morseParametrizedSpaceTargetComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f₀) (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpenEmbedding fun q : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
      (⟨hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x w r (q.1, q.2),
        morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁ (hdense₁ w r) _⟩ :
          hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces other than the face at `w`.
  have hclosed := ((((isClosedEmbedding_morseParametrizedSpaceIncl 0 _ _).isClosed_range.union
      (isClosedEmbedding_morseParametrizedSpaceIncl 1 _ _).isClosed_range).union
    (isClosed_iUnion_of_finite fun z ↦ isClosed_range_morseParametrizedSpaceSourceComp
      (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z r)).union
    (isClosed_iUnion_of_finite fun w' ↦ isClosed_iUnion_of_finite fun (_ : w' ≠ w) ↦
      isClosed_range_morseParametrizedSpaceTargetComp
        (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w' r))
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((isEmbedding_morseParametrizedSpaceTargetComp (hX₀ := hX₀) (Φ := Φ) (hX₁ := hX₁)
      (hf₁ := hf₁) (c₀ := c₀) hc₁ x w r).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _ hclosed
    ((range_restrict_prod _ _ _).trans
      (image_morseParametrizedSpaceTargetComp_compl_prod_compl hc₀ hc₁ hdense₀ hdense₁ x w r))

end IsMorseSmale

/-! ### The interiors of the faces as a disjoint union -/

namespace IsMorseSmale

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The composition maps at the source, all together, are injective on the products of unbroken
trajectories and unbroken configurations: the interior of the face at `z` misses the face at any
other critical point. -/
private theorem injective_sigma_sourceComp [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Injective fun q : Σ z : criticalPoints 𝓘(ℝ, E) f₀,
        ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x q.1 r (q.2.1.val, q.2.2.val) := by
  rintro ⟨z, q⟩ ⟨z', q'⟩ hval
  obtain rfl : z = z' := by
    by_contra hzz'
    exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceSourceComp_image hc₀ hdense₀
      (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(q.1, q.2), ⟨q.1.property, q.2.property⟩, rfl⟩
  obtain rfl : q = q' :=
    (isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl hc₀ hc₁ h₀ h₁ hf₀ hdense₀
      hdense₁ x z r).injective (Subtype.ext hval)
  rfl

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The composition maps at the target, all together, are injective on the products of unbroken
configurations and unbroken trajectories: the interior of the face at `w` misses the face at any
other critical point. -/
private theorem injective_sigma_targetComp [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Injective fun q : Σ w : criticalPoints 𝓘(ℝ, E') f₁,
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
          ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x q.1 r (q.2.1.val, q.2.2.val) := by
  rintro ⟨w, q⟩ ⟨w', q'⟩ hval
  obtain rfl : w = w' := by
    by_contra hww'
    exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceTargetComp_image hc₁ hdense₁
      (Ne.symm hww')) ⟨_, hval.symm⟩ ⟨(q.1, q.2), ⟨q.1.property, q.2.property⟩, rfl⟩
  obtain rfl : q = q' :=
    (isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl hc₀ hc₁ h₀ h₁ hf₀ hdense₀
      hdense₁ x w r).injective (Subtype.ext hval)
  rfl

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The two kinds of composition maps together are an open embedding, into the boundary of
`H(x, r)`, of the disjoint union of the products of unbroken trajectories and unbroken
configurations. -/
private theorem exists_isOpenEmbedding_sum_sigma_comp [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    ∃ F : (Σ z : criticalPoints 𝓘(ℝ, E) f₀, ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) ⊕
        (Σ w : criticalPoints 𝓘(ℝ, E') f₁,
          ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) →
        hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r,
      IsOpenEmbedding F ∧
        (∀ q, (F (.inl q) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x q.1 r (q.2.1.val, q.2.2.val)) ∧
        ∀ q, (F (.inr q) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x q.1 r (q.2.1.val, q.2.2.val) := by
  have hsrc (z : criticalPoints 𝓘(ℝ, E) f₀) :=
    isOpenEmbedding_morseParametrizedSpaceSourceComp_compl_prod_compl (Φ := Φ) (hf₁ := hf₁)
      hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x z r
  have htgt (w : criticalPoints 𝓘(ℝ, E') f₁) :=
    isOpenEmbedding_morseParametrizedSpaceTargetComp_compl_prod_compl (Φ := Φ) (hf₁ := hf₁)
      hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x w r
  refine ⟨Sum.elim (fun q ↦ ⟨hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x q.1 r
      (q.2.1.val, q.2.2.val), morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary
        hc₀ (hdense₀ x q.1) _⟩)
    (fun q ↦ ⟨hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x q.1 r (q.2.1.val, q.2.2.val),
      morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁ (hdense₁ q.1 r) _⟩),
    .of_continuous_injective_isOpenMap ?_ ?_ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact (continuous_sigma fun z ↦ (hsrc z).continuous).sumElim
      (continuous_sigma fun w ↦ (htgt w).continuous)
  · -- A face at the target misses the interiors of the faces at the source.
    refine Injective.sumElim (fun q q' h ↦ injective_sigma_sourceComp hc₀ hc₁ h₀ h₁ hf₀ hdense₀
        hdense₁ x r (congrArg Subtype.val h))
      (fun q q' h ↦ injective_sigma_targetComp hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
        (congrArg Subtype.val h)) fun q q' h ↦ ?_
    exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceTargetComp_image_sourceComp
      hc₀ hc₁ (hdense₁ q'.1 r)) ⟨_, (congrArg Subtype.val h).symm⟩
      ⟨(q.2.1.val, q.2.2.val), ⟨mem_univ _, q.2.2.property⟩, rfl⟩
  · exact (isOpenMap_sigma.2 fun z ↦ (hsrc z).isOpenMap).sumElim
      (isOpenMap_sigma.2 fun w ↦ (htgt w).isOpenMap)

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The end inclusions and the two kinds of composition maps together are an open embedding, into
the boundary of `H(x, r)`, of the disjoint union of the unbroken continuation configurations along
the two ends and of the products of unbroken trajectories and unbroken configurations, with range
the interiors of the faces. -/
private theorem exists_isOpenEmbedding_sum_sigma [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    ∃ F : (↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ ⊕
          ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ) ⊕
        ((Σ z : criticalPoints 𝓘(ℝ, E) f₀, ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
            ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) ⊕
          (Σ w : criticalPoints 𝓘(ℝ, E') f₁,
            ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
              ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) →
        hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r,
      IsOpenEmbedding F ∧
        range F = hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r ∧
        (∀ uv, (F (.inl (.inl uv)) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r uv) ∧
        (∀ uv, (F (.inl (.inr uv)) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r uv) ∧
        (∀ q, (F (.inr (.inl q)) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x q.1 r (q.2.1.val, q.2.2.val)) ∧
        ∀ q, (F (.inr (.inr q)) : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x q.1 r (q.2.1.val, q.2.2.val) := by
  have h0 := isOpenEmbedding_morseParametrizedSpaceIncl_compl (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁
    hf₀ hdense₀ hdense₁ (Or.inl rfl) (Or.inr rfl) zero_ne_one x r
  have h1 := isOpenEmbedding_morseParametrizedSpaceIncl_compl (Φ := Φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁
    hf₀ hdense₀ hdense₁ (Or.inr rfl) (Or.inl rfl) one_ne_zero x r
  obtain ⟨F, hF, hFs, hFt⟩ :=
    exists_isOpenEmbedding_sum_sigma_comp hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
  refine ⟨Sum.elim (Sum.elim
      (fun uv ↦ ⟨hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r uv,
        morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary (Or.inl rfl) _⟩)
      (fun uv ↦ ⟨hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r uv,
        morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary (Or.inr rfl) _⟩)) F,
    .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, hFs, hFt⟩
  · exact (h0.continuous.sumElim h1.continuous).sumElim hF.continuous
  · -- The two ends are disjoint, and neither meets the interior of a face at the source or at
    -- the target.
    refine (h0.injective.sumElim h1.injective fun a b hab ↦ ?_).sumElim hF.injective ?_
    · exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceIncl_zero_one (hX₀ := hX₀)
        (Φ := Φ) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (x : M) (r : M')) ⟨a.val, rfl⟩
        ⟨b.val, (congrArg Subtype.val hab).symm⟩
    rintro (a | a) (q | q) h <;> have hval := congrArg Subtype.val h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hFs, hFt] at hval
    · exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀
        (Or.inl rfl)) ⟨a.val, hval⟩ ⟨(q.2.1.val, q.2.2.val), ⟨mem_univ _, q.2.2.property⟩, rfl⟩
    · exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁
        (Or.inl rfl)) ⟨a.val, hval⟩ ⟨(q.2.1.val, q.2.2.val), ⟨q.2.1.property, mem_univ _⟩, rfl⟩
    · exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceIncl_image_sourceComp hc₀
        (Or.inr rfl)) ⟨a.val, hval⟩ ⟨(q.2.1.val, q.2.2.val), ⟨mem_univ _, q.2.2.property⟩, rfl⟩
    · exact disjoint_left.1 (disjoint_range_morseParametrizedSpaceIncl_image_targetComp hc₁
        (Or.inr rfl)) ⟨a.val, hval⟩ ⟨(q.2.1.val, q.2.2.val), ⟨q.2.1.property, mem_univ _⟩, rfl⟩
  · exact (h0.isOpenMap.sumElim h1.isOpenMap).sumElim hF.isOpenMap
  · ext q
    rw [mem_morseParametrizedSpaceFaceInterior]
    refine ⟨?_, ?_⟩
    · rintro ⟨(uv | uv) | q | q, rfl⟩
      · exact Or.inl ⟨uv, uv.property, rfl⟩
      · exact Or.inr (Or.inl ⟨uv, uv.property, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q.1, q.2.1, q.2.2, q.2.1.property, q.2.2.property,
          (hFs q).symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨q.1, q.2.1, q.2.2, q.2.1.property, q.2.2.property,
          (hFt q).symm⟩))
    · rintro (⟨uv, huv, hq⟩ | ⟨uv, huv, hq⟩ | ⟨z, a, d, ha, hd, hq⟩ | ⟨w, e, b, he, hb, hq⟩)
      · exact ⟨.inl (.inl ⟨uv, huv⟩), Subtype.ext hq⟩
      · exact ⟨.inl (.inr ⟨uv, huv⟩), Subtype.ext hq⟩
      · exact ⟨.inr (.inl ⟨z, ⟨a, ha⟩, ⟨d, hd⟩⟩), Subtype.ext ((hFs _).trans hq)⟩
      · exact ⟨.inr (.inr ⟨w, ⟨e, he⟩, ⟨b, hb⟩⟩), Subtype.ext ((hFt _).trans hq)⟩

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The interiors of the faces are open in the boundary.** In the boundary of the parametrized
space `H(x, r)`, the unbroken continuation configurations placed at the two ends, the composites at
the source of an unbroken trajectory and an unbroken configuration, and the composites at the
target of an unbroken configuration and an unbroken trajectory, form an open subset: the union of
the open interiors of the faces. -/
theorem isOpen_morseParametrizedSpaceFaceInterior [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpen (hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) := by
  obtain ⟨F, hF, hrange, -⟩ :=
    exists_isOpenEmbedding_sum_sigma hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
  exact hrange ▸ hF.isOpen_range

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The interiors of the faces form a disjoint union.** The interiors of the faces of `∂H(x, r)`
are homeomorphic, through the end inclusions and the composition maps, to the disjoint union of
the unbroken continuation configurations `N₀(x, r)°` along `Φ 0` and `N₁(x, r)°` along `Φ 1`, of
the products `L₀(x, z)° × H(z, r)°` over the critical points `z` of `f₀`, and of the products
`H(x, w)° × L₁(w, r)°` over the critical points `w` of `f₁`, where `°` marks the unbroken part. -/
theorem exists_homeomorph_sum_sigma_morseParametrizedSpaceFaceInterior [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    ∃ Θ : (↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ ⊕
          ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ) ⊕
        ((Σ z : criticalPoints 𝓘(ℝ, E) f₀, ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
            ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) ⊕
          (Σ w : criticalPoints 𝓘(ℝ, E') f₁,
            ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
              ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) ≃ₜ
        hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r,
      (∀ uv, ((Θ (.inl (.inl uv)) : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r uv) ∧
      (∀ uv, ((Θ (.inl (.inr uv)) : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r uv) ∧
      (∀ q, ((Θ (.inr (.inl q)) : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x q.1 r (q.2.1.val, q.2.2.val)) ∧
      ∀ q, ((Θ (.inr (.inr q)) : hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x q.1 r (q.2.1.val, q.2.2.val) := by
  obtain ⟨F, hF, hrange, hF₀, hF₁, hFs, hFt⟩ :=
    exists_isOpenEmbedding_sum_sigma hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), hF₀, hF₁, hFs, hFt⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
