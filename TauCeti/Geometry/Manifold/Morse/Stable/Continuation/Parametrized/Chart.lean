/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Face
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic

/-!
# Charts on the interiors of the faces of the parametrized spaces

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁`, and let `Φ : [0, 1] × M → M'` be a homotopy. The
parametrized space `H(x, r)` along `Φ` from a critical point `x` of `f₀` to a critical point `r` of
`f₁` (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) carries the chain homotopies between
the continuation maps along `Φ 0` and along `Φ 1`. It is compact, and when `Φ` agrees on
`[0, 1] × M` with a Morse–Smale homotopy `Ψ : ℝ → M → M'` of class `C¹`, its unbroken
configurations form a manifold of dimension `ind x - ind r + 1`
(`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`).
The existence theorem for representing parametrized chain systems of fundamental classes
(`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_subsingleton_units`), whose
push-forwards are these chain homotopies, asks for the whole boundary `∂H(x, r)` to be a manifold
of dimension `ind x - ind r`. This file supplies the charts away from the corners; for the
continuation spaces the whole boundary is charted in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner`.

The boundary is the union of four kinds of faces: the continuation spaces `N₀(x, r)` and `N₁(x, r)`
along `Φ 0` and `Φ 1` placed at the two ends of the homotopy, the faces `L₀(x, z) × H(z, r)` at the
source and the faces `H(x, w) × L₁(w, r)` at the target. In every dimension, under the Morse–Smale
condition, the interiors of these faces
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceFaceInterior`):

* are open in the boundary (`IsMorseSmale.isOpen_morseParametrizedSpaceFaceInterior`);
* form the disjoint union of `N₀(x, r)°`, `N₁(x, r)°`, the products `L₀(x, z)° × H(z, r)°` over
  the critical points `z` of `f₀` and the products `H(x, w)° × L₁(w, r)°` over the critical points
  `w` of `f₁`, where `°` marks the unbroken part
  (`IsMorseSmale.exists_homeomorph_sum_sigma_morseParametrizedSpaceFaceInterior`), since the
  interior of each face misses every other face.

When `Φ` agrees on `[0, 1] × M` with a Morse–Smale homotopy `Ψ` of class `C¹` whose ends `Ψ 0` and
`Ψ 1` are Morse–Smale maps, each of these pieces is a manifold of dimension `ind x - ind r`: the
unbroken continuation configurations along the ends have dimension `ind x - ind r`, and the
products have dimensions `(ind x - ind z - 1) + (ind z - ind r + 1)` at the source and
`(ind x - ind w + 1) + (ind w - ind r - 1)` at the target. Hence the interiors of the faces form a
topological manifold of dimension `ind x - ind r`
(`IsParametrizedMorseSmaleMap.nonempty_chartedSpace_morseParametrizedSpaceFaceInterior`).

The corners of the boundary, the configurations at an end that are also broken and the
configurations broken more than once, are not charted here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.isOpen_morseParametrizedSpaceFaceInterior`: the interiors of the faces are open in
  the boundary.
* `IsMorseSmale.exists_homeomorph_sum_sigma_morseParametrizedSpaceFaceInterior`: they form a
  disjoint union of unbroken continuation spaces and of products of unbroken spaces.
* `IsParametrizedMorseSmaleMap.nonempty_chartedSpace_morseParametrizedSpaceFaceInterior`: along a
  Morse–Smale homotopy of class `C¹` with Morse–Smale ends they form a manifold of dimension
  `ind x - ind r`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2 and Appendix A.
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

/-! ### Charts on the interiors of the faces, along a Morse–Smale homotopy -/

namespace IsParametrizedMorseSmaleMap

variable {Ψ : ℝ → M → M'} (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
  (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y))
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include hΨΦ hΨ hf₀ in
/-- The unbroken continuation configurations along an end `Φ t` of the homotopy, `t = 0` or
`t = 1`, form a manifold of dimension `ind x - ind r`, when the end `Ψ t` is a Morse–Smale map. When
they are empty every dimension serves. -/
private theorem nonempty_chartedSpace_compl_end {t : I} (ht : IsMorseSmaleMap hX₀ hX₁ (Ψ t))
    {x : M} {r : M'} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry t) hX₁ hf₁ c₀ c₁ x r)ᶜ) := by
  -- The end `Φ t` of the homotopy is the map `Ψ t`, which is of class `C¹` as a slice of `Ψ`.
  have hcurry : ⇑(Φ.curry t) = Ψ t := funext fun y ↦ (hΨΦ t y).symm
  have hΨt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ⇑(Φ.curry t) := by
    rw [hcurry]
    exact hΨ.comp (contMDiff_const.prodMk contMDiff_id)
  have ht' : IsMorseSmaleMap hX₀ hX₁ ⇑(Φ.curry t) := hcurry ▸ ht
  exact ht'.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀ hΨt hf₁ c₀ c₁ hd

include h hΨΦ hΨ h₀ hf₀ hc₀ in
/-- The product of the unbroken trajectories of `X₀` from `x` to `z` and the unbroken parametrized
configurations from `z` to `r` is a manifold of dimension `ind x - ind r`. When it is empty every
dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl_source [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
      ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) with hP | ⟨a, e⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- Both factors are nonempty, so `ind z < ind x` and `ind r ≤ ind z + 1`.
  have hxz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.val.property
  obtain ⟨Θ, -⟩ := exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry
    (hX₀ := hX₀) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hΨΦ z r
  have hzr := h.manifoldMorseIndex_le_add_one hf₀ ⟨_, (Θ e).property⟩
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E) f₀ z - 1
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 - manifoldMorseIndex 𝓘(ℝ, E') f₁ r
  obtain ⟨C₁⟩ := h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hdense₀
    (x := x) (y := z) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := h.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary hΨΦ hf₀ hΨ hf₁ c₀ c₁
    (p := z) (r := r) (d := d₂) fun _ ↦ by omega
  -- The product is charted on `ℝ^(d₁ + d₂)`, and `d₁ + d₂ = d`.
  let := C₁
  let := C₂
  exact nonempty_chartedSpace_prod (n := d₁) (m := d₂) (by omega)

include h hΨΦ hΨ h₁ hf₀ hc₁ in
/-- The product of the unbroken parametrized configurations from `x` to `w` and the unbroken
trajectories of `X₁` from `w` to `r` is a manifold of dimension `ind x - ind r`. When it is empty
every dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl_target [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) with hP | ⟨e, b⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- Both factors are nonempty, so `ind w ≤ ind x + 1` and `ind r < ind w`.
  obtain ⟨Θ, -⟩ := exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry
    (hX₀ := hX₀) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hΨΦ x w
  have hxw := h.manifoldMorseIndex_le_add_one hf₀ ⟨_, (Θ e).property⟩
  have hwr := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.val.property
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f₀ x + 1 - manifoldMorseIndex 𝓘(ℝ, E') f₁ w
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E') f₁ w - manifoldMorseIndex 𝓘(ℝ, E') f₁ r - 1
  obtain ⟨C₁⟩ := h.nonempty_chartedSpace_compl_morseParametrizedSpaceBoundary hΨΦ hf₀ hΨ hf₁ c₀ c₁
    (p := x) (r := w) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := h₁.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hdense₁
    (x := w) (y := r) (d := d₂) fun _ ↦ by omega
  -- The product is charted on `ℝ^(d₁ + d₂)`, and `d₁ + d₂ = d`.
  let := C₁
  let := C₂
  exact nonempty_chartedSpace_prod (n := d₁) (m := d₂) (by omega)

include h hΨΦ hΨ h₀ h₁ hf₀ hc₀ hc₁ in
/-- **The interiors of the faces of a parametrized space form a manifold of dimension
`ind x - ind r`.** Let `Φ : [0, 1] × M → M'` agree on `[0, 1] × M` with a Morse–Smale homotopy
`Ψ : ℝ → M → M'` of class `C¹` whose ends `Ψ 0` and `Ψ 1` are Morse–Smale maps, for Morse–Smale
pseudo-gradients `X₀` and `X₁` of Morse functions, and record configurations on countably many
levels, dense between the critical values and none of which is a critical value. Then the interiors
of the faces of the boundary of the parametrized space `H(x, r)` along `Φ` form a topological
manifold modelled on `ℝᵈ`, `d + ind r = ind x`. It is the disjoint union of the unbroken
continuation configurations along `Φ 0` and along `Φ 1`, of dimension `ind x - ind r`, and of the
products of unbroken trajectories and unbroken parametrized configurations, of dimensions
`ind x - ind z - 1` and `ind z - ind r + 1` at the source and `ind x - ind w + 1` and
`ind w - ind r - 1` at the target. When `ind x < ind r` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseParametrizedSpaceFaceInterior [Countable ι]
    (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX₀.morseParametrizedSpaceFaceInterior Φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r)) := by
  obtain ⟨Θ, -⟩ :=
    IsMorseSmale.exists_homeomorph_sum_sigma_morseParametrizedSpaceFaceInterior hc₀ hc₁ h₀ h₁ hf₀
      hdense₀ hdense₁ x r
  -- Chart each summand on `ℝ^d`; these instances give the disjoint union its charts, which `Θ`
  -- transports to the interiors of the faces.
  let : ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 0) hX₁ hf₁ c₀ c₁ x r)ᶜ :=
    (nonempty_chartedSpace_compl_end hΨΦ hΨ hf₀ (t := 0) (by rwa [Icc.coe_zero]) hd).some
  let : ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary (Φ.curry 1) hX₁ hf₁ c₀ c₁ x r)ᶜ :=
    (nonempty_chartedSpace_compl_end hΨΦ hΨ hf₀ (t := 1) (by rwa [Icc.coe_one]) hd).some
  let : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ z r)ᶜ) := fun z ↦
    (nonempty_chartedSpace_compl_prod_compl_source hc₀ h hΨΦ hΨ h₀ hf₀ hdense₀ hd).some
  let : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) := fun w ↦
    (nonempty_chartedSpace_compl_prod_compl_target hc₁ h hΨΦ hΨ h₁ hf₀ hdense₁ hd).some
  exact ⟨Θ.chartedSpace⟩

end IsParametrizedMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
