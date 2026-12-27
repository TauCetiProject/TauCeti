/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic

/-!
# The configurations broken exactly once

Let `f₀` and `f₁` be Morse functions with Morse–Smale pseudo-gradients `X₀` and `X₁`, and let
`φ : M → M'` be continuous. The continuation space `N(x, r)` along `φ` from a critical point `x` of
`f₀` to a critical point `r` of `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is
compact, its unbroken configurations form a manifold of dimension `ind x - ind r` when `φ` is a
Morse–Smale map of class `C¹`, and its boundary `∂N(x, r)`, the broken configurations, is the union
of the faces at the source and at the target. The existence theorem for representing continuation
chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`), whose
push-forwards are the continuation maps of DG Morse complexes, asks for the whole boundary to be a
manifold of dimension `ind x - ind r - 1`. This file describes the boundary away from the corners.

Along a Morse–Smale map `φ`, in every dimension, the interiors of the faces
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceFaceInterior`), the composites at the
source of an unbroken trajectory and an unbroken configuration and the composites at the target of
an unbroken configuration and an unbroken trajectory:

* are open in the boundary
  (`IsMorseSmale.isOpen_morseContinuationSpaceFaceInterior`);
* form the disjoint union of the products `L₀(x, z)° × N(z, r)°` over the critical points `z` of
  `f₀` and `N(x, w)° × L₁(w, r)°` over the critical points `w` of `f₁`, where `°` marks the
  unbroken part (`IsMorseSmale.exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`),
  since the interior of each face misses every other face.

The whole boundary, including the corners, the configurations broken more than once, is charted
as a manifold of dimension `ind x - ind r - 1` along a Morse–Smale map of class `C¹` in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseContinuationSpaceFaceInterior`: the configurations broken exactly once are open in
  the boundary.
* `exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`: they form a disjoint union of
  products of unbroken spaces.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories, their boundaries and their fundamental chains).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### The faces broken exactly once, along a Morse–Smale map -/

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsMorseSmale

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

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

end Map

end IsAdaptedPseudoGradient

end TauCeti
