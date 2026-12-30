/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face

/-!
# The faces of the continuation spaces

Let `f₀` and `f₁` be smooth functions on compact boundaryless manifolds `M` and `M'`, `f₁` Morse,
with adapted pseudo-gradients `X₀` and `X₁`, and let `φ : M → M'` be continuous. The continuation
space `N(x, r)` along `φ` from a critical point `x` of `f₀` to a critical point `r` of `f₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is the space of pairs of a broken
half-trajectory of `X₀` leaving `x` and a broken half-trajectory of `X₁` arriving at `r`, matched by
`φ`. Its boundary `∂N(x, r)` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary`),
the configurations with a broken half-trajectory, is the union of the images of two kinds of
composition maps (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary_eq_iUnion_range`):

* *at the source*, `κ : L₀(x, z) × N(z, r) → N(x, r)`, putting a broken trajectory of `X₀` in front
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp`);
* *at the target*, `κ' : N(x, w) × L₁(w, r) → N(x, r)`, putting a broken trajectory of `X₁` behind
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`).

This file shows that the boundary is assembled from these faces in the way that representing
continuation chain systems require
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`), as
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face` does for the Latour cells. The *interior*
of a face is the image of the product of the unbroken parts of its two factors. Throughout, no level
of `c₀` is a critical value of `f₀`, no level of `c₁` is a critical value of `f₁`, and the levels
are assumed dense between the critical values.

* A configuration broken at the source is the composite at the source, at its first break `z`, of
  an unbroken trajectory of `X₀` from `x` to `z` and a configuration from `z` to `r`
  (`TauCeti.IsAdaptedPseudoGradient.exists_morseContinuationSpaceSourceComp_eq`); one broken at the
  target is the composite at the target, at its last break `w`, of a configuration from `x` to `w`
  and an unbroken trajectory of `X₁` from `w` to `r`
  (`TauCeti.IsAdaptedPseudoGradient.exists_morseContinuationSpaceTargetComp_eq`), as shown in
  `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space`. For levels dense between the
  critical values these breaks are unique
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_morseContinuationSpaceSourceComp_eq`,
  `TauCeti.IsAdaptedPseudoGradient.eq_of_morseContinuationSpaceTargetComp_eq`).
* Both composition maps are embeddings
  (`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseContinuationSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseContinuationSpaceTargetComp`). Being injective,
  they carry the boundary of the product off the interior of their face.
* The interior of a face meets no other face: neither the faces at the source of the other
  critical points of `f₀` nor any face at the target, and symmetrically
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseContinuationSpaceSourceComp_image` and its
  three companions). It is exactly the part of the boundary outside the other faces
  (`TauCeti.IsAdaptedPseudoGradient.image_morseContinuationSpaceSourceComp_compl_prod_compl`,
  `TauCeti.IsAdaptedPseudoGradient.image_morseContinuationSpaceTargetComp_compl_prod_compl`).

Under the Morse–Smale condition, for Morse functions and countably many levels:

* the faces are closed, as compact images of compact spaces, and so is the boundary, a finite union
  of faces (`IsMorseSmale.isClosed_morseContinuationSpaceBoundary`), so the unbroken
  configurations form an open subset;
* both kinds of composition maps are open embeddings of the products of the unbroken parts into
  the boundary (`IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl`,
  `IsMorseSmale.isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl`), so the
  configurations broken exactly once, the union of their ranges, form an open subset of the
  boundary (`IsMorseSmale.isOpen_morseContinuationSpaceFaceInterior`);
* since the interior of each face misses every other face, the configurations broken exactly once
  form the disjoint union of the products `L₀(x, z)° × N(z, r)°` over the critical points `z` of
  `f₀` and `N(x, w)° × L₁(w, r)°` over the critical points `w` of `f₁`, where `°` marks the
  unbroken part (`IsMorseSmale.exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`).

The interiors of the faces are dense in the boundary as soon as every continuation space is the
closure of its unbroken configurations
(`TauCeti.IsAdaptedPseudoGradient.dense_morseContinuationSpaceFaceInterior`): a broken
configuration is a composite at its first or last break whose second or first factor is then a
limit of unbroken configurations. That every continuation space is the closure of its unbroken
configurations is a gluing theorem for the continuation trajectories, which is not proved here.

With the unbroken trajectories and the unbroken configurations as interiors, these facts supply
the hypotheses `hj`, `hκj`, `hκ'j`, `hUκ`, `hUκ'`, `hU'κ`, `hU'κ'`, `hUB` and `hU'B` of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` for the continuation
spaces, once the complement of the range of the inclusion of the unbroken configurations is read as
the boundary. The density statement reduces its hypothesis `hU` to that gluing theorem together
with the emptiness of the faces at the break points outside its index bounds: `hU` counts only
those faces, while `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceFaceInterior` counts the
faces at every critical point. Its associativity hypotheses and `hκB`, `hκ'B` already hold for the
composition maps. The remaining hypotheses, that emptiness, the charts and collars of the
boundaries and the local generators, need `φ` to be a Morse–Smale map, of class `C¹` for the
charts, the collars and the local generators, and are not proved here. The whole boundaries,
including the configurations broken more than once, are charted, with their collars, in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceFaceInterior`: the configurations broken
  exactly once, the union of the interiors of the faces.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eq_of_morseContinuationSpaceSourceComp_eq`, `eq_of_morseContinuationSpaceTargetComp_eq`: the
  first and the last break are unique.
* `isEmbedding_morseContinuationSpaceSourceComp`, `isEmbedding_morseContinuationSpaceTargetComp`:
  the composition maps are embeddings.
* `image_morseContinuationSpaceSourceComp_compl_prod_compl`,
  `image_morseContinuationSpaceTargetComp_compl_prod_compl`: the interiors of the faces.
* `IsMorseSmale.isClosed_morseContinuationSpaceBoundary`: the boundary is closed.
* `IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl`,
  `IsMorseSmale.isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl`: the interiors
  of the faces are open in the boundary.
* `IsMorseSmale.isOpen_morseContinuationSpaceFaceInterior`: the configurations broken exactly once
  are open in the boundary.
* `IsMorseSmale.exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`: they form a
  disjoint union of products of unbroken spaces.
* `dense_morseContinuationSpaceFaceInterior`: they are dense in it when the unbroken configurations
  are dense in the continuation spaces.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories, their boundaries and their fundamental chains).
-/

public section

open Set Topology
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

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-! ### The composition maps are embeddings -/

/-- **The composition maps breaking at the source are embeddings.** A composite at the source is
the composite in the Latour cell of `X₀`, an embedding
(`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseLatourCellComp`), next to the unchanged
half-trajectory of `X₁`. -/
theorem isEmbedding_morseContinuationSpaceSourceComp (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : M') :
    IsEmbedding (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ (c₁ := c₁) hc₀ x y r) := by
  refine .of_comp (map_continuous _) continuous_subtypeVal ?_
  -- Forget the matching condition, reassociate, and compose in the Latour cell of `X₀`.
  have hcomp : Subtype.val ∘ hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ (c₁ := c₁) hc₀ x y r =
      Prod.map (hX₀.morseLatourCellComp hc₀ x y) id ∘ (Homeomorph.prodAssoc _ _ _).symm ∘
        Prod.map id Subtype.val := by
    funext w
    rw [Function.comp_apply, coe_morseContinuationSpaceSourceComp_apply]
    -- What remains unfolds `Prod.map` and the associativity of products.
    rfl
  rw [hcomp]
  exact ((hX₀.isEmbedding_morseLatourCellComp hc₀ x y).prodMap IsEmbedding.id).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))

/-- **The composition maps breaking at the target are embeddings.** A composite at the target is
the unchanged half-trajectory of `X₀` next to the composite in the Latour cell of `-X₁` of the
backward reading of the trajectory of `X₁`, and both the backward reading and the composition maps
of the Latour cells are embeddings. -/
theorem isEmbedding_morseContinuationSpaceTargetComp (p : M) (y z : criticalPoints 𝓘(ℝ, E') f₁) :
    IsEmbedding (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ (c₀ := c₀) hc₁ p y z) := by
  refine .of_comp (map_continuous _) continuous_subtypeVal ?_
  -- Forget the matching condition, reassociate, read the trajectory of `X₁` backwards, and
  -- compose in the Latour cell of `-X₁`.
  have hcomp : Subtype.val ∘ hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ (c₀ := c₀) hc₁ p y z =
      Prod.map id ((hX₁.neg hf₁).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y) ∘
        Prod.map (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z) id ∘
          Homeomorph.prodComm _ _) ∘
        Homeomorph.prodAssoc (hX₀.morseLatourCell c₀ p) ((hX₁.neg hf₁).morseLatourCell (-c₁) y)
          (hX₁.morseBrokenTrajectorySpace c₁ y z) ∘ Prod.map Subtype.val id := by
    funext w
    rw [Function.comp_apply, coe_morseContinuationSpaceTargetComp_apply]
    -- What remains unfolds `Prod.map` and the associativity and commutativity of products.
    rfl
  rw [hcomp]
  refine (IsEmbedding.id.prodMap ?_).comp
    ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
  exact ((hX₁.neg hf₁).isEmbedding_morseLatourCellComp _ _ _).comp
    (((hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z).isEmbedding.prodMap
      IsEmbedding.id).comp (Homeomorph.prodComm _ _).isEmbedding)

/-! ### The faces of the boundary -/

section Faces

variable (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include hdense₀ in
/-- **A face at the source misses the interior of every other face at the source.** For critical
points `z' ≠ z` of `f₀`, and levels
dense between the critical values, no composite at the source at `z'` is a composite at the source
at `z` of an unbroken trajectory and an unbroken configuration: their half-trajectories of `X₀`
would be concatenations at `z'` and at `z` in the Latour cell of `x`, the second broken exactly
once (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseLatourCellComp_image`). -/
theorem disjoint_range_morseContinuationSpaceSourceComp_image
    {x z' z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hz : z' ≠ z) :
    Disjoint (range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z' r))
      (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a', d'⟩, rfl⟩ ⟨⟨a, d⟩, ⟨ha, hd⟩, h⟩
  have h₁ := congrArg (fun uv ↦ uv.val.1) h
  simp only [coe_morseContinuationSpaceSourceComp_apply] at h₁
  exact disjoint_left.1 (hX₀.disjoint_range_morseLatourCellComp_image hc₀ hdense₀ hz)
    ⟨(a', d'.val.1), rfl⟩
    ⟨(a, d.val.1), ⟨ha, fun hu ↦ hd (mem_morseContinuationSpaceBoundary.2 (Or.inl hu))⟩, h₁⟩

/-- **The faces at the target miss the interiors of the faces at the source.** For levels dense
between `f₁ r` and `f₁ w`, the half-trajectory of `X₁` of a composite at the target at `w` is
broken, while that of a composite at the source of any trajectory and an unbroken configuration is
not. -/
theorem disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense : Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁)) :
    Disjoint (range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r))
      (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r ''
        (univ ×ˢ (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨e, b⟩, rfl⟩ ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  have hv : d.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r := by
    have h₂ := congrArg (fun uv ↦ uv.val.2) h
    simp only [coe_morseContinuationSpaceSourceComp_apply,
      coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁] at h₂
    rw [h₂]
    -- The levels `-c₁` are dense between `-f₁ r` and `-f₁ w`.
    exact (hX₁.neg hf₁).morseLatourCellComp_mem_morseLatourCellBoundary
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (x := Set.equivOfEq criticalPoints_neg.symm r)
      (y := Set.equivOfEq criticalPoints_neg.symm w)
      (Ioo_neg_neg_subset_closure_range_neg hdense) _
  exact hd (mem_morseContinuationSpaceBoundary.2 (Or.inr hv))

/-- **The faces at the source miss the interiors of the faces at the target.** For levels dense
between `f₀ z` and `f₀ x`, the half-trajectory of `X₀` of a composite at the source at `z` is
broken, while that of a composite at the target of an unbroken configuration and any trajectory is
not. -/
theorem disjoint_range_morseContinuationSpaceSourceComp_image_targetComp
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense : Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀)) :
    Disjoint (range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r))
      (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ univ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a, d⟩, rfl⟩ ⟨⟨e, b⟩, ⟨he, -⟩, h⟩
  have hu : e.val.1 ∈ hX₀.morseLatourCellBoundary c₀ x := by
    have h₁ := congrArg (fun uv ↦ uv.val.1) h
    simp only [coe_morseContinuationSpaceSourceComp_apply,
      coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁] at h₁
    rw [h₁]
    exact hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _
  exact he (mem_morseContinuationSpaceBoundary.2 (Or.inl hu))

include hdense₁ in
/-- **A face at the target misses the interior of every other face at the target.** For critical
points `w' ≠ w` of `f₁`, and levels
dense between the critical values, no composite at the target at `w'` is a composite at the target
at `w` of an unbroken configuration and an unbroken trajectory: their half-trajectories of `-X₁`
would be concatenations at `w'` and at `w` in the Latour cell of `r` for `-X₁`, the second broken
exactly once. -/
theorem disjoint_range_morseContinuationSpaceTargetComp_image {p : M}
    {w' w r : criticalPoints 𝓘(ℝ, E') f₁} (hw : w' ≠ w) :
    Disjoint (range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w' r))
      (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w r ''
        ((hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨e', b'⟩, rfl⟩ ⟨⟨e, b⟩, ⟨he, hb⟩, h⟩
  have h₂ := congrArg (fun uv ↦ uv.val.2) h
  simp only [coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁] at h₂
  -- The levels `-c₁` are dense between the critical values of `-f₁`, and the backward reading of
  -- an unbroken trajectory is unbroken.
  exact disjoint_left.1 ((hX₁.neg hf₁).disjoint_range_morseLatourCellComp_image
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun x y ↦
        Ioo_neg_apply_subset_closure_range_neg hdense₁ (Set.equivOfEq criticalPoints_neg x) y)
      (x := Set.equivOfEq criticalPoints_neg.symm r)
      ((Set.equivOfEq criticalPoints_neg.symm).injective.ne hw))
    ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w' r b', e'.val.2), rfl⟩
    ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w r b, e.val.2),
      ⟨fun hb' ↦ hb
        ((morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
          hX₁ hf₁ c₁).1 hb'), fun hv ↦ he (mem_morseContinuationSpaceBoundary.2 (Or.inr hv))⟩, h₂⟩

include hdense₀ in
/-- **The first break at the source is unique.** For levels dense between the critical values, if
the composite at the source at `z` of an unbroken trajectory `a` and a configuration `d` is the
composite at the source at `z'` of an unbroken trajectory `a'` and a configuration `d'`, then
`z = z'`: the half-trajectories of `X₀` of the two composites are concatenations in the Latour cell
of `x` whose first factors are unbroken
(`TauCeti.IsAdaptedPseudoGradient.eq_of_morseLatourCellComp_eq`). -/
theorem eq_of_morseContinuationSpaceSourceComp_eq {x z z' : criticalPoints 𝓘(ℝ, E) f₀} {r : M'}
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z} {d : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r}
    {a' : hX₀.morseBrokenTrajectorySpace c₀ x z'}
    {d' : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z' r}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (ha' : a' ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z')
    (h : hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (a, d) =
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z' r (a', d')) :
    z = z' := by
  have h₁ := congrArg (fun uv ↦ uv.val.1) h
  simp only [coe_morseContinuationSpaceSourceComp_apply] at h₁
  exact hX₀.eq_of_morseLatourCellComp_eq hc₀ hdense₀ ha ha' h₁

include hdense₁ in
/-- **The last break at the target is unique.** For levels dense between the critical values, if
the composite at the target at `w` of a configuration `e` and an unbroken trajectory `b` is the
composite at the target at `w'` of a configuration `e'` and an unbroken trajectory `b'`, then
`w = w'`: read backwards, the half-trajectories of `X₁` of the two composites are concatenations in
the Latour cell of `r` for `-X₁` whose first factors are unbroken. -/
theorem eq_of_morseContinuationSpaceTargetComp_eq {p : M} {w w' r : criticalPoints 𝓘(ℝ, E') f₁}
    {e : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w} {b : hX₁.morseBrokenTrajectorySpace c₁ w r}
    {e' : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w'}
    {b' : hX₁.morseBrokenTrajectorySpace c₁ w' r}
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)
    (hb' : b' ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w' r)
    (h : hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w r (e, b) =
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w' r (e', b')) :
    w = w' := by
  have h₂ := congrArg (fun uv ↦ uv.val.2) h
  simp only [coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁] at h₂
  -- The levels `-c₁` are dense between the critical values of `-f₁`, and the backward reading of
  -- an unbroken trajectory is unbroken.
  refine (Set.equivOfEq criticalPoints_neg.symm).injective
    ((hX₁.neg hf₁).eq_of_morseLatourCellComp_eq (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (fun x y ↦
      Ioo_neg_apply_subset_closure_range_neg hdense₁ (Set.equivOfEq criticalPoints_neg x) y)
    (x := Set.equivOfEq criticalPoints_neg.symm r) ?_ ?_ h₂)
  · exact fun hb₀ ↦ hb
      ((morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
        hX₁ hf₁ c₁).1 hb₀)
  · exact fun hb₀ ↦ hb'
      ((morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
        hX₁ hf₁ c₁).1 hb₀)

include hdense₀ hdense₁ in
/-- **The interior of a face at the source.** The composites at the source at `z` of an unbroken
trajectory and an unbroken configuration, the configurations broken exactly once, at the source at
`z`, are the points of the boundary that lie on no other face: on no face at the source at another
critical point of `f₀`, and on no face at the target. -/
theorem image_morseContinuationSpaceSourceComp_compl_prod_compl (x z : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ) =
      hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r \
        ((⋃ (z' : criticalPoints 𝓘(ℝ, E) f₀) (_ : z' ≠ z),
          range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z' r)) ∪
          ⋃ w, range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r)) := by
  ext uv
  simp only [mem_sdiff, mem_union, mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ x z) q,
      fun z' hz' hw ↦ disjoint_left.1
        (disjoint_range_morseContinuationSpaceSourceComp_image hc₀ hdense₀ hz') hw ⟨q, hq, rfl⟩,
      fun w hw ↦ disjoint_left.1
        (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp hc₀ hc₁ (hdense₁ w r)) hw
        ⟨q, ⟨mem_univ _, hq.2⟩, rfl⟩⟩
  rintro ⟨huv, hsrc, htgt⟩
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x) fun y ↦ hdense₁ y r]
    at huv
  rcases huv with huv | huv
  swap
  · obtain ⟨w, q, rfl⟩ := mem_iUnion.1 huv
    exact (htgt w ⟨q, rfl⟩).elim
  obtain ⟨z₀, ⟨a, d⟩, rfl⟩ := mem_iUnion.1 huv
  obtain rfl : z₀ = z := by_contra fun h ↦ hsrc z₀ h ⟨_, rfl⟩
  refine ⟨(a, d), ⟨fun ha ↦ ?_, fun hd ↦ ?_⟩, rfl⟩
  · -- A break of the trajectory at `z''` is a break of the configuration at the source at `z''`.
    obtain ⟨z'', a₁, a₂, -, rfl⟩ :=
      hX₀.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₀ ha
    exact hsrc z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 a₂.property).1 (congrArg Subtype.val h))
      ⟨(a₁, hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ z'' z₀ r (a₂, d)),
        (hX₀.morseContinuationSpaceSourceComp_assoc φ hX₁ hf₁ hc₀ x z'' z₀ r a₁ a₂ d).symm⟩
  rcases mem_morseContinuationSpaceBoundary.1 hd with hd | hd
  · -- A break at the source of the configuration at `z''` is a break at the source at `z''`.
    obtain ⟨z'', b, e, -, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hd
    exact hsrc z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b.property).1 (congrArg Subtype.val h.symm))
      ⟨(hX₀.morseBrokenTrajectorySpaceComp hc₀ x z₀ z'' (a, b), e),
        hX₀.morseContinuationSpaceSourceComp_assoc φ hX₁ hf₁ hc₀ x z₀ z'' r a b e⟩
  · -- A break at the target of the configuration is a break at the target.
    obtain ⟨w, e, b, -, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ hd
    exact htgt w ⟨(hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z₀ w (a, e), b),
      hX₀.morseContinuationSpaceTargetComp_sourceComp φ hX₁ hf₁ hc₀ hc₁ x z₀ w r a e b⟩

include hdense₀ hdense₁ in
/-- **The interior of a face at the target.** The composites at the target at `w` of an unbroken
configuration and an unbroken trajectory, the configurations broken exactly once, at the target at
`w`, are the points of the boundary that lie on no other face: on no face at the source, and on no
face at the target at another critical point of `f₁`. -/
theorem image_morseContinuationSpaceTargetComp_compl_prod_compl (x : criticalPoints 𝓘(ℝ, E) f₀)
    (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) =
      hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r \
        ((⋃ z, range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)) ∪
          ⋃ (w' : criticalPoints 𝓘(ℝ, E') f₁) (_ : w' ≠ w),
            range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w' r)) := by
  ext uv
  simp only [mem_sdiff, mem_union, mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w r) q,
      fun z hz ↦ disjoint_left.1
        (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp hc₀ hc₁ (hdense₀ x z)) hz
        ⟨q, ⟨hq.1, mem_univ _⟩, rfl⟩,
      fun w' hw' hw ↦ disjoint_left.1
        (disjoint_range_morseContinuationSpaceTargetComp_image hc₁ hdense₁ hw') hw ⟨q, hq, rfl⟩⟩
  rintro ⟨huv, hsrc, htgt⟩
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x) fun y ↦ hdense₁ y r]
    at huv
  rcases huv with huv | huv
  · obtain ⟨z, q, rfl⟩ := mem_iUnion.1 huv
    exact (hsrc z ⟨q, rfl⟩).elim
  obtain ⟨w₀, ⟨e, b⟩, rfl⟩ := mem_iUnion.1 huv
  obtain rfl : w₀ = w := by_contra fun h ↦ htgt w₀ h ⟨_, rfl⟩
  refine ⟨(e, b), ⟨fun he ↦ ?_, fun hb ↦ ?_⟩, rfl⟩
  · rcases mem_morseContinuationSpaceBoundary.1 he with he | he
    · -- A break at the source of the configuration is a break at the source.
      obtain ⟨z, a, e', -, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ he
      exact hsrc z ⟨(a, hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ z w₀ r (e', b)),
        (hX₀.morseContinuationSpaceTargetComp_sourceComp φ hX₁ hf₁ hc₀ hc₁ x z w₀ r a e' b).symm⟩
    · -- A break at the target of the configuration at `w''` is a break at the target at `w''`.
      obtain ⟨w'', e', b', -, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ he
      exact htgt w''
        (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b'.property).1 (congrArg Subtype.val h))
        ⟨(e', hX₁.morseBrokenTrajectorySpaceComp hc₁ w'' w₀ r (b', b)),
          (hX₀.morseContinuationSpaceTargetComp_assoc φ hX₁ hf₁ hc₁ x w'' w₀ r e' b' b).symm⟩
  · -- A break of the trajectory at `w''` is a break of the configuration at the target at `w''`.
    obtain ⟨w'', b₁, b₂, -, rfl⟩ :=
      hX₁.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₁ hb
    exact htgt w''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b₁.property).1 (congrArg Subtype.val h.symm))
      ⟨(hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w₀ w'' (e, b₁), b₂),
        hX₀.morseContinuationSpaceTargetComp_assoc φ hX₁ hf₁ hc₁ x w₀ w'' r e b₁ b₂⟩

end Faces

/-! ### The interiors of the faces -/

section FaceInterior

variable (hX₀ φ hX₁ hf₁ c₀ c₁) in
/-- **The configurations broken exactly once** in the boundary of `N(x, r)`, the union of the
interiors of the faces: the composites at the source at some critical point of `f₀` of an unbroken
trajectory and an unbroken configuration, and the composites at the target at some critical point
of `f₁` of an unbroken configuration and an unbroken trajectory. -/
def morseContinuationSpaceFaceInterior (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    Set (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) :=
  {uv | (∃ z, (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r ''
        ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) ∨
    ∃ w, (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) ∈
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r ''
        ((hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
          (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)}

/-- A point of `∂N(x, r)` is broken exactly once when it is a composite at the source of an
unbroken trajectory and an unbroken configuration, or a composite at the target of an unbroken
configuration and an unbroken trajectory. -/
theorem mem_morseContinuationSpaceFaceInterior {x : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E') f₁} {uv : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r} :
    uv ∈ hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r ↔
      (∃ (z : criticalPoints 𝓘(ℝ, E) f₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
        (d : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r),
        a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧
          d ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r ∧
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (a, d) = uv) ∨
      ∃ (w : criticalPoints 𝓘(ℝ, E') f₁) (e : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x w)
        (b : hX₁.morseBrokenTrajectorySpace c₁ w r),
        e ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w ∧
          b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r ∧
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r (e, b) = uv := by
  refine or_congr ⟨fun ⟨z, q, ⟨ha, hd⟩, hq⟩ ↦ ⟨z, q.1, q.2, ha, hd, hq⟩, ?_⟩
    ⟨fun ⟨w, q, ⟨he, hb⟩, hq⟩ ↦ ⟨w, q.1, q.2, he, hb, hq⟩, ?_⟩
  · rintro ⟨z, a, d, ha, hd, hq⟩
    exact ⟨z, (a, d), ⟨ha, hd⟩, hq⟩
  · rintro ⟨w, e, b, he, hb, hq⟩
    exact ⟨w, (e, b), ⟨he, hb⟩, hq⟩

/-- **The interiors of the faces are dense in the boundary when the unbroken configurations are
dense in the continuation spaces.** For levels dense between the critical values, suppose that
the continuation spaces `N(z, r)` and `N(x, w)` are the closures of their unbroken configurations,
for all critical points `z` of `f₀` below `x` and `w` of `f₁` above `r`. A configuration
broken at the source is the composite at its first break `z` of an unbroken trajectory and a
configuration from `z` to `r`, a limit of unbroken configurations; one broken at the target is
the composite at its last break `w` of a configuration from `x` to `w`, a limit of unbroken
configurations, and an unbroken trajectory. So both are limits of configurations broken exactly
once. -/
theorem dense_morseContinuationSpaceFaceInterior
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁))
    (hsrc : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, f₀ z < f₀ x →
      Dense (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)
    (htgt : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ w →
      Dense (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ) :
    Dense (hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) := by
  refine Subtype.dense_iff.2 fun uv huv ↦ ?_
  rcases mem_morseContinuationSpaceBoundary.1 huv with hu | hv
  · -- Broken at the source: the configuration after the first break is a limit of unbroken ones.
    obtain ⟨z, a, d, ha, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hu
    refine map_mem_closure
      (f := fun d' ↦ hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (a, d'))
      ((map_continuous _).comp (Continuous.prodMk_right a))
      (hsrc z (hX₀.value_lt_of_mem_morseBrokenTrajectorySpace a.property) d) fun d' hd' ↦ ?_
    exact ⟨⟨_, morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀
      (hdense₀ z) _⟩, Or.inl ⟨z, (a, d'), ⟨ha, hd'⟩, rfl⟩, rfl⟩
  · -- Broken at the target: the configuration before the last break is a limit of unbroken ones.
    obtain ⟨w, e, b, hb, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ hv
    refine map_mem_closure
      (f := fun e' ↦ hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r (e', b))
      ((map_continuous _).comp (Continuous.prodMk_left b))
      (htgt w (hX₁.value_lt_of_mem_morseBrokenTrajectorySpace b.property) e) fun e' he' ↦ ?_
    exact ⟨⟨_, morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁
      (hdense₁ w) _⟩, Or.inr ⟨w, (e', b), ⟨he', hb⟩, rfl⟩, rfl⟩

end FaceInterior

/-! ### Topology of the faces under the Morse–Smale condition -/

namespace IsMorseSmale

variable (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include hc₁ h₀ h₁ hf₀ in
/-- **The faces at the source are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseContinuationSpaceSourceComp [Countable ι]
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : M') :
    IsClosed (range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ (c₁ := c₁) hc₀ x z r)) := by
  have := h₀.compactSpace_morseBrokenTrajectorySpace hf₀ hc₀ x z
  have := compactSpace_morseContinuationSpace φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) z r
  exact (isCompact_range (map_continuous _)).isClosed

include hc₀ h₀ h₁ hf₀ in
/-- **The faces at the target are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseContinuationSpaceTargetComp [Countable ι] (p : M)
    (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsClosed (range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ (c₀ := c₀) hc₁ p w r)) := by
  have := h₁.compactSpace_morseBrokenTrajectorySpace hf₁ hc₁ w r
  have := compactSpace_morseContinuationSpace φ h₀ h₁ hf₀ hf₁
    (mfderiv_ne_zero_of_apply_eq hc₀) (mfderiv_ne_zero_of_apply_eq hc₁) p w
  exact (isCompact_range (map_continuous _)).isClosed

include h₀ h₁ hf₀ hc₀ hc₁ in
/-- **The boundary of a continuation space is closed**, for Morse functions with Morse–Smale
pseudo-gradients and countably many levels, dense between the critical values, none of which is a
critical value. It is the union of the faces, finitely many since a Morse function on a compact
manifold has finitely many critical points. So the unbroken configurations form an open subset. -/
theorem isClosed_morseContinuationSpaceBoundary [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁)) :
    IsClosed (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r hdense₀ hdense₁]
  exact (isClosed_iUnion_of_finite fun z ↦
      isClosed_range_morseContinuationSpaceSourceComp hc₀ hc₁ h₀ h₁ hf₀ x z r).union
    (isClosed_iUnion_of_finite fun w ↦
      isClosed_range_morseContinuationSpaceTargetComp hc₀ hc₁ h₀ h₁ hf₀ x w r)

variable (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Composition at the source is an open embedding of the product of the unbroken trajectories
and the unbroken configurations into the boundary.** Its image, the interior of the face at `z`, is
the part of the boundary outside the finitely many closed faces of the other critical points of
`f₀` and the faces at the target
(`TauCeti.IsAdaptedPseudoGradient.image_morseContinuationSpaceSourceComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl [Countable ι]
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpenEmbedding fun q : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ ↦
      (⟨hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (q.1, q.2),
        morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ x z) _⟩ :
          hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces other than the face at `z`.
  have hclosed := (isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun (_ : z' ≠ z) ↦
      isClosed_range_morseContinuationSpaceSourceComp
        (φ := φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z' r).union
    (isClosed_iUnion_of_finite fun w ↦
      isClosed_range_morseContinuationSpaceTargetComp (φ := φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w r)
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((isEmbedding_morseContinuationSpaceSourceComp (hX₀ := hX₀) (φ := φ) (hX₁ := hX₁)
      (hf₁ := hf₁) (c₁ := c₁) hc₀ x z r).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _ hclosed
    ((range_restrict_prod _ _ _).trans
      (image_morseContinuationSpaceSourceComp_compl_prod_compl hc₀ hc₁ hdense₀ hdense₁ x z r))

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **Composition at the target is an open embedding of the product of the unbroken configurations
and the unbroken trajectories into the boundary.** Its image, the interior of the face at `w`, is
the part of the boundary outside the faces at the source and the finitely many closed faces of the
other critical points of `f₁`
(`TauCeti.IsAdaptedPseudoGradient.image_morseContinuationSpaceTargetComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f₀) (w r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpenEmbedding fun q : ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ ↦
      (⟨hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x w r (q.1, q.2),
        morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w r) _⟩ :
          hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces other than the face at `w`.
  have hclosed := (isClosed_iUnion_of_finite fun z ↦
      isClosed_range_morseContinuationSpaceSourceComp
        (φ := φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x z r).union
    (isClosed_iUnion_of_finite fun w' ↦ isClosed_iUnion_of_finite fun (_ : w' ≠ w) ↦
      isClosed_range_morseContinuationSpaceTargetComp
        (φ := φ) (hf₁ := hf₁) hc₀ hc₁ h₀ h₁ hf₀ x w' r)
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((isEmbedding_morseContinuationSpaceTargetComp (hX₀ := hX₀) (φ := φ) (hX₁ := hX₁)
      (hf₁ := hf₁) (c₀ := c₀) hc₁ x w r).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _ hclosed
    ((range_restrict_prod _ _ _).trans
      (image_morseContinuationSpaceTargetComp_compl_prod_compl hc₀ hc₁ hdense₀ hdense₁ x w r))

/-! ### The configurations broken exactly once as a disjoint union -/

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- The two kinds of composition maps together are an open embedding, into the boundary of
`N(x, r)`, of the disjoint union of the products of unbroken trajectories and unbroken
configurations, with range the configurations broken exactly once. -/
private theorem exists_isOpenEmbedding_sum_sigma [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    ∃ F : (Σ z : criticalPoints 𝓘(ℝ, E) f₀, ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ) ⊕
        (Σ w : criticalPoints 𝓘(ℝ, E') f₁,
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) →
        hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r,
      IsOpenEmbedding F ∧
        range F = hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r ∧
        (∀ q, (F (.inl q) : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x q.1 r (q.2.1, q.2.2)) ∧
        ∀ q, (F (.inr q) : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) =
          hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x q.1 r (q.2.1, q.2.2) := by
  have hsrc (z : criticalPoints 𝓘(ℝ, E) f₀) :=
    isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl (φ := φ) (hf₁ := hf₁)
      hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x z r
  have htgt (w : criticalPoints 𝓘(ℝ, E') f₁) :=
    isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl (φ := φ) (hf₁ := hf₁)
      hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x w r
  refine ⟨Sum.elim (fun q ↦ ⟨hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x q.1 r
      (q.2.1, q.2.2), morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀
        (hdense₀ x q.1) _⟩)
    (fun q ↦ ⟨hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x q.1 r (q.2.1, q.2.2),
      morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ q.1 r) _⟩),
    .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact (continuous_sigma fun z ↦ (hsrc z).continuous).sumElim
      (continuous_sigma fun w ↦ (htgt w).continuous)
  · -- Configurations broken exactly once determine their break and, there, their two factors.
    rintro (⟨z, q⟩ | ⟨w, q⟩) (⟨z', q'⟩ | ⟨w', q'⟩) hqq' <;>
      have hval := congrArg Subtype.val hqq' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hval
    · obtain rfl : z = z' := by
        by_contra hzz'
        exact disjoint_left.1 (disjoint_range_morseContinuationSpaceSourceComp_image hc₀ hdense₀
          (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(q.1, q.2), ⟨q.1.property, q.2.property⟩, rfl⟩
      obtain rfl : q = q' := (hsrc z).injective (Subtype.ext hval)
      rfl
    · exact (disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp
        hc₀ hc₁ (hdense₁ w' r)) ⟨_, hval.symm⟩
        ⟨(q.1.val, q.2.val), ⟨mem_univ _, q.2.property⟩, rfl⟩).elim
    · exact (disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp
        hc₀ hc₁ (hdense₁ w r)) ⟨_, hval⟩
        ⟨(q'.1.val, q'.2.val), ⟨mem_univ _, q'.2.property⟩, rfl⟩).elim
    · obtain rfl : w = w' := by
        by_contra hww'
        exact disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image hc₁ hdense₁
          (Ne.symm hww')) ⟨_, hval.symm⟩ ⟨(q.1, q.2), ⟨q.1.property, q.2.property⟩, rfl⟩
      obtain rfl : q = q' := (htgt w).injective (Subtype.ext hval)
      rfl
  · exact (isOpenMap_sigma.2 fun z ↦ (hsrc z).isOpenMap).sumElim
      (isOpenMap_sigma.2 fun w ↦ (htgt w).isOpenMap)
  · ext uv
    rw [mem_morseContinuationSpaceFaceInterior]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, q⟩ | ⟨w, q⟩, rfl⟩
      · exact Or.inl ⟨z, q.1, q.2, q.1.property, q.2.property, rfl⟩
      · exact Or.inr ⟨w, q.1, q.2, q.1.property, q.2.property, rfl⟩
    · rintro (⟨z, a, d, ha, hd, had⟩ | ⟨w, e, b, he, hb, heb⟩)
      · exact ⟨.inl ⟨z, ⟨a, ha⟩, ⟨d, hd⟩⟩, Subtype.ext had⟩
      · exact ⟨.inr ⟨w, ⟨e, he⟩, ⟨b, hb⟩⟩, Subtype.ext heb⟩

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The configurations broken exactly once are open in the boundary.** In the boundary of the
continuation space `N(x, r)`, the composites at the source of an unbroken trajectory and an
unbroken configuration, and the composites at the target of an unbroken configuration and an
unbroken trajectory, form an open subset: the union of the open interiors of the faces. -/
theorem isOpen_morseContinuationSpaceFaceInterior [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    IsOpen (hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) := by
  obtain ⟨F, hF, hrange, -⟩ :=
    exists_isOpenEmbedding_sum_sigma hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
  exact hrange ▸ hF.isOpen_range

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The configurations broken exactly once form a disjoint union of products.** The interiors
of the faces of `∂N(x, r)` are homeomorphic, through the composition maps, to the disjoint union
of the products `L₀(x, z)° × N(z, r)°` over the critical points `z` of `f₀` and the products
`N(x, w)° × L₁(w, r)°` over the critical points `w` of `f₁`, where `°` marks the unbroken part. -/
theorem exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f₀, ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ) ⊕
        (Σ w : criticalPoints 𝓘(ℝ, E') f₁,
          ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
            ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) ≃ₜ
        hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r,
      (∀ q, ((Φ (.inl q) : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x q.1 r (q.2.1, q.2.2)) ∧
      ∀ q, ((Φ (.inr q) : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) :
          hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x q.1 r (q.2.1, q.2.2) := by
  obtain ⟨F, hF, hrange, hl, hr⟩ :=
    exists_isOpenEmbedding_sum_sigma hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), hl, hr⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
