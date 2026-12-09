/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Interior

/-!
# Charts on the configurations broken exactly once

Let `f₀` and `f₁` be Morse functions with Morse–Smale pseudo-gradients `X₀` and `X₁`, and let
`φ : M → M'` be continuous. The continuation space `N(x, r)` along `φ` from a critical point `x` of
`f₀` to a critical point `r` of `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is
compact, its unbroken configurations form a manifold of dimension `ind x - ind r` when `φ` is a
Morse–Smale map of class `C¹`, and its boundary `∂N(x, r)`, the broken configurations, is the union
of the faces at the source and at the target. The existence theorem for representing continuation
chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`), whose
push-forwards are the continuation maps of DG Morse complexes, asks for the whole boundary to be a
manifold of dimension `ind x - ind r - 1`. This file supplies the charts away from the corners, as
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Interior` does for the trajectory spaces.

Along a Morse–Smale map `φ`, in every dimension, the interiors of the faces
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceFaceInterior`), the composites at the
source of an unbroken trajectory and an unbroken configuration and the composites at the target of
an unbroken configuration and an unbroken trajectory:

* are open in the boundary
  (`IsMorseSmale.isOpen_morseContinuationSpaceFaceInterior`);
* form the disjoint union of the products `L₀(x, z)° × N(z, r)°` over the critical points `z` of
  `f₀` and `N(x, w)° × L₁(w, r)°` over the critical points `w` of `f₁`, where `°` marks the
  unbroken part (`IsMorseSmale.exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`),
  since the interior of each face misses every other face;
* hence form a topological manifold of dimension `ind x - ind r - 1`
  (`IsMorseSmale.nonempty_chartedSpace_morseContinuationSpaceFaceInterior`).

The corners, the configurations broken more than once, are charted in dimension two along the
identity in `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseContinuationSpaceFaceInterior`: the configurations broken exactly once are open in
  the boundary.
* `exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior`: they form a disjoint union of
  products of unbroken spaces.
* `nonempty_chartedSpace_morseContinuationSpaceFaceInterior`: along a Morse–Smale map of class `C¹`
  they form a manifold of dimension `ind x - ind r - 1`.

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

/-! ### Charts on the configurations broken exactly once -/

section Charts

variable (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)

include h₀ hf₀ hc₀ hdense₀ hφ hφ' in
/-- The product of the unbroken trajectories of `X₀` from `x` to `z` and the unbroken
configurations from `z` to `r` is a manifold of dimension `ind x - ind r - 1`. When it is empty
every dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl_source [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ) with hP | ⟨a, e⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- Both factors are nonempty, so `ind r ≤ ind z < ind x`.
  have hxz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.val.property
  have hzr := hφ.manifoldMorseIndex_le hf₀
    ⟨_, mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary
      e.property⟩
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E) f₀ z - 1
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E) f₀ z - manifoldMorseIndex 𝓘(ℝ, E') f₁ r
  obtain ⟨C₁⟩ := h₀.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ hdense₀
    (x := x) (y := z) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := hφ.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀ hφ' hf₁ c₀ c₁
    (p := z) (r := r) (d := d₂) fun _ ↦ by omega
  -- The product is charted on `ℝ^(d₁ + d₂)`, which is a copy of `ℝ^d`.
  let := C₁
  let := C₂
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂)
    (M := ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ)
    (N := ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ)
  exact ⟨ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d₁ + d₂))) _
    (by simp only [finrank_euclideanSpace_fin]; omega)⟩

include h₁ hf₀ hc₁ hdense₁ hφ hφ' in
/-- The product of the unbroken configurations from `x` to `w` and the unbroken trajectories of
`X₁` from `w` to `r` is a manifold of dimension `ind x - ind r - 1`. When it is empty every
dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl_target [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
      ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) with hP | ⟨e, b⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- Both factors are nonempty, so `ind r < ind w ≤ ind x`.
  have hxw := hφ.manifoldMorseIndex_le hf₀
    ⟨_, mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary
      e.property⟩
  have hwr := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.val.property
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E') f₁ w
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E') f₁ w - manifoldMorseIndex 𝓘(ℝ, E') f₁ r - 1
  obtain ⟨C₁⟩ := hφ.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary hf₀ hφ' hf₁ c₀ c₁
    (p := x) (r := w) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := h₁.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ hdense₁
    (x := w) (y := r) (d := d₂) fun _ ↦ by omega
  -- The product is charted on `ℝ^(d₁ + d₂)`, which is a copy of `ℝ^d`.
  let := C₁
  let := C₂
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂)
    (M := ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ)
    (N := ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)
  exact ⟨ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d₁ + d₂))) _
    (by simp only [finrank_euclideanSpace_fin]; omega)⟩

include h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hφ hφ' in
/-- **The configurations broken exactly once form a manifold of dimension `ind x - ind r - 1`.**
Let `φ` be a Morse–Smale map of class `C¹` for Morse–Smale pseudo-gradients `X₀` and `X₁` of Morse
functions, and record configurations on countably many levels, dense between the critical values
and none of which is a critical value. Then the interiors of the faces of the boundary of the
continuation space `N(x, r)` along `φ` form a topological manifold modelled on `ℝᵈ`,
`d + ind r + 1 = ind x`. It is the disjoint union of the products of the unbroken trajectories and
the unbroken configurations, of dimensions `ind x - ind z - 1` and `ind z - ind r` at the source
and `ind x - ind w` and `ind w - ind r - 1` at the target. When `ind x ≤ ind r` it is empty, and
every `d` serves. -/
theorem nonempty_chartedSpace_morseContinuationSpaceFaceInterior [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX₀.morseContinuationSpaceFaceInterior φ hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r)) := by
  obtain ⟨Φ, -⟩ :=
    exists_homeomorph_sum_sigma_morseContinuationSpaceFaceInterior hc₀ hc₁ h₀ h₁ hf₀ hdense₀
      hdense₁ x r
  -- Chart each summand on `ℝ^d`; these instances give the disjoint union its charts, which `Φ`
  -- transports to the configurations broken exactly once.
  let : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×
        ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ z r)ᶜ) := fun z ↦
    (nonempty_chartedSpace_compl_prod_compl_source hc₀ h₀ hf₀ hdense₀ hφ hφ' hd).some
  let : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x w)ᶜ ×
        ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ) := fun w ↦
    (nonempty_chartedSpace_compl_prod_compl_target hc₁ h₁ hf₀ hdense₁ hφ hφ' hd).some
  exact ⟨Φ.chartedSpace⟩

end Charts

end IsMorseSmale

end Map

end IsAdaptedPseudoGradient

end TauCeti
