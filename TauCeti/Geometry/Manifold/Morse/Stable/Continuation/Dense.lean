/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Map
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space

/-!
# The unbroken continuation trajectories are dense

Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on
compact boundaryless manifolds `M` and `M'`, and `φ : M → M'` a smooth map which is Morse–Smale
for `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). The continuation space
`N(p, r)` along `φ` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is made of the pairs
of a broken half-trajectory of `X₀` leaving `p` and a broken half-trajectory of `X₁` arriving at
`r`, the end of the second being the image under `φ` of the end of the first. Its unbroken part is
a copy of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`.

This file proves that the unbroken part is dense, in every dimension, when the configurations are
recorded on levels containing no critical point
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.dense_compl_morseContinuationSpaceBoundary`):
every broken configuration is a limit of unbroken ones. Along the identity of `M`, for a
Morse–Smale pair `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), this is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.dense_compl_morseContinuationSpaceBoundary`.
For countably many levels `N(p, r)` is also compact
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseContinuationSpace`), so it is
then a compactification of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` by the broken configurations. This
density is one ingredient of the hypothesis `hU`, that the interiors of the faces are dense in the
boundary, of the existence theorem for representing continuation chain systems
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`), through which
the continuation maps of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) are built from fundamental
chains. The description of the faces as images of products of trajectory spaces and continuation
spaces of lower dimension, and its combination with the density of the unbroken trajectories
(`IsMorseSmale.closure_morseTrajectoryRecords`) that would give `hU`, are not proved here.

A broken configuration consists of a chain `p = x 0, …, x k` of critical points of `f₀` joined by
trajectories of `X₀`, a point `y` of `W^u_{X₀}(x k) ∩ φ⁻¹ W^s_{X₁}(x' l)`, and a chain
`x' l, …, x' 0 = r` of critical points of `f₁` joined by trajectories of `X₁`. Its breaks are glued
one at a time by the gluing theorems along `φ` at the source and at the target
(`IsMorseSmaleMap.exists_seq_tendsto_broken`, in `TauCeti.Geometry.Manifold.Morse.Gluing.Map`),
which produce points `w` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` tending to `y` whose orbits under
`X₀`, and those of their images `φ w` under `X₁`, pass near the components of the chains. Along
these points the records on the levels converge
(`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_broken`, applied to `X₀` at
`w` and to `-X₁` at `φ w`), so the unbroken configurations they define converge to the broken
one.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.dense_compl_morseContinuationSpaceBoundary`:
  the unbroken configurations are dense in the continuation space along a smooth Morse–Smale map.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.dense_compl_morseContinuationSpaceBoundary`:
  the same along the identity, for a Morse–Smale pair.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6 (the spaces of
  continuation trajectories and their fundamental chains).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleMap

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {φ : C(M, M')}

/-- **The unbroken continuation trajectories along a Morse–Smale map are dense.** Let `X₀` and
`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁`, `φ` a smooth map
which is Morse–Smale for `(X₀, X₁)`, and record the configurations on levels `c₀` and `c₁`
containing no critical point of `f₀` and of `f₁` respectively. Then the unbroken configurations, a
copy of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, are dense in the continuation space `N(p, r)` along `φ`,
in every dimension: every broken configuration is a limit of unbroken ones. -/
theorem dense_compl_morseContinuationSpaceBoundary (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ y ≠ 0) (p : M) (r : M') :
    Dense (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ := by
  rintro ⟨⟨⟨⟨y, w₀⟩, hu⟩, ⟨⟨y', w₁⟩, hv⟩⟩, hyy'⟩
  obtain rfl : φ y = y' := mem_morseContinuationSpace.1 hyy'
  -- The chains of the two broken half-trajectories.
  obtain ⟨k, x, z, rfl, -, hxne, hz, hy, hw₀⟩ :=
    hX₀.mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hu)
  obtain ⟨l, x', z', rfl, -, hxne', hz', hy', hw₁⟩ :=
    (hX₁.neg hf₁).mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hv)
  -- Read forwards, the chain of `-X₁` is a chain of trajectories of `X₁` arriving at `x' 0`.
  have hz₁ (j : Fin l) :
      z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc) := by
    rw [hX₁.unstableSet_eq_stableSet_neg hf₁, hX₁.stableSet_eq_unstableSet_neg hf₁]
    exact ⟨(hz' j).2, (hz' j).1⟩
  have hy₁ : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩
      φ ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)) :=
    ⟨hy, hX₁.stableSet_eq_unstableSet_neg hf₁ _ ▸ hy'⟩
  -- Glue both chains: points `w n` of `W^u_{X₀}(x 0) ∩ φ⁻¹ W^s_{X₁}(x' 0)` tending to `y`, whose
  -- orbits, and those of their images, pass near the components.
  obtain ⟨w, s, s', hw, hwy, hs, hs'⟩ :=
    h.exists_seq_tendsto_broken h₀ h₁ hf₀ hf₁ hφ hxne hz (fun j ↦ (hxne' j).symm) hz₁ hy₁
  have hw₁' (n : ℕ) : φ (w n) ∈ (hX₁.neg hf₁).flow.unstableSet (x' 0) :=
    hX₁.stableSet_eq_unstableSet_neg hf₁ _ ▸ (hw n).2
  have hφwy : Tendsto (fun n ↦ φ (w n)) atTop (𝓝 (φ y)) := (φ.continuous.tendsto y).comp hwy
  -- Along them the records on the levels converge, for `X₀` and for `-X₁`.
  have hrec₀ := hX₀.tendsto_upperLevelPoint_of_tendsto_broken
    (c := (c₀ ⁻¹' Iio (f₀ (x 0))).domRestrict c₀) (fun i ↦ hreg₀ i) (fun i ↦ i.property) hxne hz
    hy hw₀ (fun n ↦ (hw n).1) hwy hs
  have hrec₁ := (hX₁.neg hf₁).tendsto_upperLevelPoint_of_tendsto_broken
    (c := ((-c₁) ⁻¹' Iio ((-f₁) (x' 0))).domRestrict (-c₁))
    (fun i y hy ↦ mfderiv_neg_eq_zero_iff.not.2 (hreg₁ i y (neg_injective hy)))
    (fun i ↦ i.property) hxne' hz' hy' hw₁ hw₁' hφwy (s := fun j n ↦ -s' j n) fun j ↦ by
      simpa only [hX₁.neg_flow hf₁, Flow.reverse_apply, neg_neg] using hs' j
  -- So the unbroken configurations through the `w n` converge to the broken one.
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ ↦
    ⟨⟨hX₀.morseLatourCellOfMemUnstableSet c₀ (hw n).1,
      (hX₁.neg hf₁).morseLatourCellOfMemUnstableSet (-c₁) (hw₁' n)⟩,
      mem_morseContinuationSpace.2 (by simp only [coe_morseLatourCellOfMemUnstableSet])⟩) ?_
    (Eventually.of_forall fun n ↦ mem_morseContinuationSpaceBoundary.not.2 (not_or.2
      ⟨hX₀.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c₀ (hw n).1,
        (hX₁.neg hf₁).morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary (-c₁)
          (hw₁' n)⟩))
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds ?_ ?_) <;> refine tendsto_subtype_rng.2 ?_ <;>
    simp only [coe_morseLatourCellOfMemUnstableSet]
  exacts [hwy.prodMk_nhds hrec₀, hφwy.prodMk_nhds hrec₁]

end IsMorseSmaleMap

namespace IsMorseSmalePair

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **The unbroken continuation trajectories are dense.** Let `(X₀, X₁)` be a Morse–Smale pair of
Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁`, and record the
configurations on levels `c₀` and `c₁` containing no critical point of `f₀` and of `f₁`
respectively. Then the unbroken configurations, a copy of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, are dense in
the continuation space `N(p, r)` along the identity, in every dimension: every broken configuration
is a limit of unbroken ones. This is the case of the identity of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.dense_compl_morseContinuationSpaceBoundary`. -/
theorem dense_compl_morseContinuationSpaceBoundary (h : IsMorseSmalePair hX₀ hX₁)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁ y ≠ 0) (p r : M) :
    Dense (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)ᶜ :=
  IsMorseSmaleMap.dense_compl_morseContinuationSpaceBoundary
    (by rw [ContinuousMap.coe_id]; exact isMorseSmaleMap_id_iff.2 h) h₀ h₁ hf₀ hf₁
    contMDiff_id hreg₀ hreg₁ p r

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
