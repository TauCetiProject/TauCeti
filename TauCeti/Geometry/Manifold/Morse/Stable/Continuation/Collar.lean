/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space
import TauCeti.Topology.Order.OrderClosed

/-!
# The boundary of the continuation spaces in dimension at most one

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `c₀`, `c₁` be countably many levels
of `f₀` and of `f₁` containing no critical value. For a critical point `p` of `f₀` and a critical
point `r` of `f₁`, the continuation space `N(p, r)` along the identity of `M`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is the space of pairs of a broken
half-trajectory of `X₀` leaving `p` and a broken half-trajectory of `X₁` arriving at `r` with a
common end. Its unbroken part is `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, of dimension `ind p - ind r`, and
its boundary `∂N(p, r)` is made of the broken configurations. This file describes the boundary when
that dimension is at most one; these are the inputs, in the lowest dimensions, of the existence
theorem for representing continuation chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`), whose
push-forwards are the continuation maps of DG Morse complexes comparing two choices of Morse data
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`).

The end `y` of a configuration lies in `W^u_{X₀}(a) ∩ W^s_{X₁}(b)`, where `a` is the last critical
point of its half-trajectory of `X₀` and `b` that of its half-trajectory of `X₁`. Each break lowers
the index of `a` below that of `p`, or raises the index of `b` above that of `r`
(`IsMorseSmale.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords`), and the Morse–Smale
condition for the pair gives `ind b ≤ ind a`. Hence:

* if `ind p < ind r`, the continuation space is empty
  (`IsMorseSmalePair.isEmpty_morseContinuationSpace`);
* if `ind p ≤ ind r`, its boundary is empty
  (`IsMorseSmalePair.morseContinuationSpaceBoundary_eq_empty`): the rigid continuation
  trajectories never break;
* if `ind p = ind r + 1`, a broken configuration breaks exactly once, either at the source,
  along a trajectory of `X₀` from `p` to a critical point `a` with `ind a = ind r`, or at the
  target, along a trajectory of `X₁` from a critical point `b` with `ind b = ind p` to `r`.

In the last case the boundary is collared
(`IsMorseSmalePair.isCollared_morseContinuationSpaceBoundary`): there is an open embedding
`∂N(p, r) × [0, 1) → N(p, r)` which is the inclusion at depth `0`. The proof reads a configuration
on two levels: its point on a level `c₀ j₀` just below `f₀ p`, its end, and its point on a level
`c₁ j₁` just above `f₁ r`. This is a continuous injection of the compact space `N(p, r)` onto the
closure of the records `TauCeti.IsAdaptedPseudoGradient.pairRecord` of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, hence a homeomorphism, which carries the boundary onto the records
of broken configurations
(`IsMorseSmalePair.exists_homeomorph_morseContinuationSpace_closure_pairRecords`). That closure is
a compact space modelled on the half-line whose boundary is the set of records of broken
configurations, by the gluing of broken configurations of a Morse–Smale pair
(`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ChainMap`), so this boundary is collared
(`IsMorseSmalePair.isCollared_closure_diff_pairRecords`). Injectivity rests on a fact about a
single Latour cell: two half-trajectories broken once at the same critical point, with the same
end and the same point on one level above the break, are equal
(`IsMorseSmale.eq_of_apply_eq_of_notMem_morseUnstableRecords`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.isEmpty_morseContinuationSpace`,
  `IsMorseSmalePair.morseContinuationSpaceBoundary_eq_empty`: the continuation spaces of negative
  dimension are empty, and those of dimension zero have empty boundary.
* `IsMorseSmalePair.exists_homeomorph_morseContinuationSpace_closure_pairRecords`: in dimension
  one, reading two levels identifies the continuation space with the compactified intersection.
* `IsMorseSmalePair.isCollared_morseContinuationSpaceBoundary`: in dimension one, the boundary of
  the continuation space is collared.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6 (the spaces of
  continuation trajectories, their boundaries and their representing chain systems).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the one-dimensional continuation trajectory spaces are
  compact one-manifolds whose boundary is the set of once-broken trajectories).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}

/-! ### The compactified one-dimensional intersection of a Morse–Smale pair -/

section Pair

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

namespace IsMorseSmalePair

/-- A record of a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is not the record of a broken
configuration. -/
private theorem notMem_brokenRecords_of_mem_pairRecords {p r : M} {c₀ c₁ : ℝ} {w : M × M × M}
    (hw : w ∈ hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)) :
    w ∉ hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪ hX₀.targetBrokenRecords hX₁ p r c₀ c₁ := by
  obtain ⟨y, hy, rfl⟩ := hw
  rintro (hs | ht)
  · rw [hX₀.mem_sourceBrokenRecords_iff hX₁, pairRecord_apply] at hs
    obtain ⟨a, hpa, -, -, -, hya, -⟩ := hs
    exact (Flow.disjoint_unstableSet (x := p) (y := a) (by rintro rfl; omega)).notMem_of_mem_left
      hy.1 hya.1
  · rw [hX₀.mem_targetBrokenRecords_iff hX₁, pairRecord_apply] at ht
    obtain ⟨b, -, hbr, hyb, -⟩ := ht
    exact (Flow.disjoint_stableSet (x := r) (y := b) (by rintro rfl; omega)).notMem_of_mem_left
      hy.2 hyb.2

end IsMorseSmalePair

end Pair

/-! ### The continuation spaces along the identity -/

section Continuation

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}

namespace IsMorseSmalePair

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include h h₀ h₁ hf₀

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  h h₀ h₁ hf₀ in
/-- The indices of `-f₁` reverse those of `f₁` at its critical points: at each of them the indices
of `f₁` and `-f₁` add up to the dimension of `M`. -/
private theorem manifoldMorseIndex_neg_add_manifoldMorseIndex_eq (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    {b r : M} (hb : b ∈ criticalPoints 𝓘(ℝ, E) f₁) (hr : r ∈ criticalPoints 𝓘(ℝ, E) f₁) :
    manifoldMorseIndex 𝓘(ℝ, E) (-f₁) b + manifoldMorseIndex 𝓘(ℝ, E) f₁ b =
      manifoldMorseIndex 𝓘(ℝ, E) (-f₁) r + manifoldMorseIndex 𝓘(ℝ, E) f₁ r := by
  rw [(hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hb).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank,
    (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hr).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank]

omit h h₀ h₁ hf₀ in
/-- The end of a configuration lies on the stable manifold of `b` for `X₁` exactly when the end of
its half-trajectory of `-X₁` lies on the unstable manifold of `b` for `-X₁`. -/
private theorem mem_stableSet_iff_mem_unstableSet_neg
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) {b : M} :
    (uv.val.1.val.1 : M) ∈ hX₁.flow.stableSet b ↔
      (uv.val.2.val.1 : M) ∈ (hX₁.neg hf₁).flow.unstableSet b := by
  have hyv : (uv.val.1.val.1 : M) = uv.val.2.val.1 := mem_morseContinuationSpace.1 uv.property
  rw [hX₁.stableSet_eq_unstableSet_neg hf₁, hyv]

/-- **The indices along a configuration.** The end of a configuration from `p` to `r` lies in
`W^u_{X₀}(a) ∩ W^s_{X₁}(b)` for critical points `a` of `f₀` and `b` of `f₁` with
`ind r ≤ ind b ≤ ind a ≤ ind p`, where the first inequality is strict if the half-trajectory of
`X₁` breaks, and the last one if the half-trajectory of `X₀` breaks. -/
private theorem exists_of_mem_morseContinuationSpace
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :
    ∃ a ∈ criticalPoints 𝓘(ℝ, E) f₀, ∃ b ∈ criticalPoints 𝓘(ℝ, E) f₁,
      (uv.val.1.val.1 : M) ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
      ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∉
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) →
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      ((uv.val.2.val : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∉
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) →
        manifoldMorseIndex 𝓘(ℝ, E) f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) := by
  obtain ⟨a, ha, hya, hap, hap'⟩ := h₀.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₀
    (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.1.property)
  obtain ⟨b, hb, hyb, hbr, hbr'⟩ :=
    (h₁.neg hf₁).exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords hf₁.neg
      (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.2.property)
  rw [criticalPoints_neg] at hb
  have hyb' := (mem_stableSet_iff_mem_unstableSet_neg uv).2 hyb
  have hn := manifoldMorseIndex_neg_add_manifoldMorseIndex_eq hf₁ hb r.property
  have hba := h.manifoldMorseIndex_le hf₀ ⟨_, hya, hyb'⟩
  exact ⟨a, ha, b, hb, ⟨hya, hyb'⟩, by omega, hba, hap, hap', fun hv ↦ by have := hbr' hv; omega⟩

/-- **The continuation spaces of negative dimension are empty.** For a Morse–Smale pair of
Morse–Smale pseudo-gradients adapted to Morse functions, if `ind p < ind r` there is no
configuration from `p` to `r`. -/
theorem isEmpty_morseContinuationSpace
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    IsEmpty (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) := by
  refine ⟨fun uv ↦ ?_⟩
  obtain ⟨a, -, b, -, -, hrb, hba, hap, -⟩ := exists_of_mem_morseContinuationSpace h h₀ h₁ hf₀ uv
  omega

/-- **The rigid continuation spaces have empty boundary.** For a Morse–Smale pair of Morse–Smale
pseudo-gradients adapted to Morse functions, if `ind p ≤ ind r` no configuration from `p` to `r`
is broken: a break would lower the index at the source or raise it at the target. -/
theorem morseContinuationSpaceBoundary_eq_empty
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r = ∅ := by
  refine eq_empty_of_forall_notMem fun uv huv ↦ ?_
  obtain ⟨a, -, b, -, -, hrb, hba, hap, hu, hv⟩ :=
    exists_of_mem_morseContinuationSpace h h₀ h₁ hf₀ uv
  rcases mem_morseContinuationSpaceBoundary.1 huv with hu' | hv'
  · have := hu (mem_morseLatourCellBoundary.1 hu')
    omega
  · have := hv (mem_morseLatourCellBoundary.1 hv')
    omega

variable {j₀ : c₀ ⁻¹' Iio (f₀ p)} {j₁ : (-c₁) ⁻¹' Iio ((-f₁) r)}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] h h₀ h₁ hf₀ in
/-- The level `c₁ j₁` of the reading lies above `f₁ r`. -/
private theorem lt_apply_of_mem (j₁ : (-c₁) ⁻¹' Iio ((-f₁) r)) : f₁ r < c₁ j₁ :=
  neg_lt_neg_iff.1 j₁.property

omit h h₀ h₁ hf₀ in
/-- The reading of an unbroken configuration from `p` to `r` on the levels `c₀ j₀` and `c₁ j₁` is
the record of its end, a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
private theorem reading_mem_pairRecords
    {uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
      hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) := by
  have hy := mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary huv
  obtain ⟨hu, hv⟩ := notMem_morseContinuationSpaceBoundary.1 huv
  replace hu := hX₀.mem_morseUnstableRecords.1 hu
  replace hv := (hX₁.neg hf₁).mem_morseUnstableRecords.1 hv
  have hyv : (uv.val.1.val.1 : M) = uv.val.2.val.1 := mem_morseContinuationSpace.1 uv.property
  refine ⟨_, hy, ?_⟩
  rw [pairRecord_apply, hX₁.lowerLevelPoint_eq_upperLevelPoint_neg hf₁ hy.2 (lt_apply_of_mem j₁),
    hu.2 j₀, hv.2 j₁, hyv]
  simp only [Set.domRestrict_apply, Pi.neg_apply]

/-- **Broken configurations in dimension one.** If `ind p = ind r + 1`, a broken configuration from
`p` to `r` breaks once: either its half-trajectory of `X₀` breaks and that of `X₁` does not, and its
reading on levels `c₀ j₀` just below `f₀ p` and `c₁ j₁` just above `f₁ r` is the record of a
configuration broken at the source; or the other way round, and its reading is the record of a
configuration broken at the target. -/
private theorem mem_brokenRecords_of_mem_morseContinuationSpaceBoundary
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    {uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r) :
    ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∉
        hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
      (uv.val.2.val : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∈
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) ∧
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.sourceBrokenRecords hX₁ p r (c₀ j₀) (c₁ j₁)) ∨
    ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
        hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
      (uv.val.2.val : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∉
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) ∧
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.targetBrokenRecords hX₁ p r (c₀ j₀) (c₁ j₁)) := by
  obtain ⟨a, ha, b, hb, ⟨hya, hyb⟩, hrb, hba, hap, hu, hv⟩ :=
    exists_of_mem_morseContinuationSpace h h₀ h₁ hf₀ uv
  have hyv : (uv.val.1.val.1 : M) = uv.val.2.val.1 := mem_morseContinuationSpace.1 uv.property
  by_cases hu' : (uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
      hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀)
  · -- Broken at the target, at `b`, with `ind b = ind p`.
    have hv' : (uv.val.2.val : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∉
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
      mem_morseLatourCellBoundary.1 ((mem_morseContinuationSpaceBoundary.1 huv).resolve_left
        (notMem_morseLatourCellBoundary.2 hu'))
    have hrb' := hv hv'
    have hn := manifoldMorseIndex_neg_add_manifoldMorseIndex_eq hf₁ hb r.property
    obtain ⟨hbr, z, hz, hzi⟩ :=
      (h₁.neg hf₁).exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf₁.neg
        (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.2.property) hv'
        ((mem_stableSet_iff_mem_unstableSet_neg uv).1 hyb) (by omega)
    have hcb : c₁ j₁ < f₁ b := hgap₁ b hb (neg_lt_neg_iff.1 hbr)
    obtain ⟨hzv, t, ht⟩ := (hzi j₁).1 (neg_lt_neg hcb)
    have hz' : hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r =
        (hX₁.neg hf₁).flow.unstableSet r ∩ (hX₁.neg hf₁).flow.stableSet b := by
      rw [inter_comm, hX₁.stableSet_eq_unstableSet_neg hf₁, hX₁.unstableSet_eq_stableSet_neg hf₁]
    have hu'' := hX₀.mem_morseUnstableRecords.1 hu'
    refine Or.inr ⟨hu', hv', (hX₀.mem_targetBrokenRecords_iff hX₁).2 ⟨b, by omega, by omega,
      ⟨hu''.1, hyb⟩, hu''.2 j₀, ?_, neg_injective hzv⟩⟩
    rw [hz', ← ht]
    exact (hX₁.neg hf₁).flow.isInvariant_unstableSet_inter_stableSet _ _ t hz
  · -- Broken at the source, at `a`, with `ind a = ind r`.
    have hap' := hu hu'
    have hv' : (uv.val.2.val : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∈
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
      not_not.1 fun hv' ↦ by have := hv hv'; omega
    obtain ⟨hpa, z, hz, hzi⟩ :=
      h₀.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf₀
        (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.1.property) hu' hya (by omega)
    obtain ⟨hzv, t, ht⟩ := (hzi j₀).1 (hgap₀ a ha hpa)
    have hys := (mem_stableSet_iff_mem_unstableSet_neg uv).2
      ((hX₁.neg hf₁).mem_morseUnstableRecords.1 hv').1
    refine Or.inl ⟨hu', hv', (hX₀.mem_sourceBrokenRecords_iff hX₁).2 ⟨a, by omega, by omega,
      ht ▸ hX₀.flow.isInvariant_unstableSet_inter_stableSet _ _ t hz, hzv, ⟨hya, hys⟩, ?_⟩⟩
    rw [hX₁.lowerLevelPoint_eq_upperLevelPoint_neg hf₁ hys (lt_apply_of_mem j₁),
      ((hX₁.neg hf₁).mem_morseUnstableRecords.1 hv').2 j₁, hyv]
    simp only [Set.domRestrict_apply, Pi.neg_apply]

/-- The reading of a configuration is the record of a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` exactly
when the configuration is unbroken. -/
private theorem reading_mem_pairRecords_iff
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) ↔
      uv ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r := by
  refine ⟨fun hP huv ↦ notMem_brokenRecords_of_mem_pairRecords hP ?_, reading_mem_pairRecords⟩
  rcases mem_brokenRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁ huv
    with ⟨-, -, hs⟩ | ⟨-, -, ht⟩
  · exact Or.inl hs
  · exact Or.inr ht

/-- In dimension one, two broken configurations with the same reading on the levels `c₀ j₀` and
`c₁ j₁` are equal: they break on the same side, at the same critical point, and the
half-trajectories broken there agree on one level above the break. -/
private theorem eq_of_reading_eq_of_mem_morseContinuationSpaceBoundary
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    {uv uv' : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r}
    (hB : uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)
    (hB' : uv' ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r)
    (hR : (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) =
      (uv'.val.1.val.2 j₀, uv'.val.1.val.1, uv'.val.2.val.2 j₁)) : uv = uv' := by
  obtain ⟨e₁, e₂, e₃⟩ := (by simpa only [Prod.mk.injEq] using hR :
    uv.val.1.val.2 j₀ = uv'.val.1.val.2 j₀ ∧ (uv.val.1.val.1 : M) = uv'.val.1.val.1 ∧
      uv.val.2.val.2 j₁ = uv'.val.2.val.2 j₁)
  have hyv : (uv.val.1.val.1 : M) = uv.val.2.val.1 := mem_morseContinuationSpace.1 uv.property
  have e₂' : (uv.val.2.val.1 : M) = uv'.val.2.val.1 :=
    hyv.symm.trans (e₂.trans (mem_morseContinuationSpace.1 uv'.property))
  obtain ⟨a, ha, b, hb, ⟨hya, hyb⟩, hrb, hba, hap, -⟩ :=
    exists_of_mem_morseContinuationSpace h h₀ h₁ hf₀ uv
  have hdisj := (hX₀.disjoint_sourceBrokenRecords_targetBrokenRecords hX₁ p r (c₀ j₀)
    (c₁ j₁)).notMem_of_mem_left
  rcases mem_brokenRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁ hB
    with ⟨hu, hv, hs⟩ | ⟨hu, hv, ht⟩ <;>
  rcases mem_brokenRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁ hB'
    with ⟨hu', hv', hs'⟩ | ⟨hu', hv', ht'⟩
  · -- Broken at the source, at `a`: the half-trajectories of `X₀` agree on the level `c₀ j₀`.
    have hpa := (h₀.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf₀
      (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.1.property) hu hya (by omega)).1
    refine Subtype.ext (Prod.ext (Subtype.ext ?_)
      (Subtype.ext ((hX₁.neg hf₁).injOn_fst_morseUnstableRecords _ _ hv hv' e₂')))
    exact h₀.eq_of_apply_eq_of_notMem_morseUnstableRecords hf₀ (p := p) (a := a)
      (c := (c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) (fun i ↦ i.property)
      (fun i ↦ hc₀ i ⟨a, ha⟩) (mem_morseLatourCell.1 uv.val.1.property)
      (mem_morseLatourCell.1 uv'.val.1.property) hu hu' hya (by omega) e₂
      (hgap₀ a ha hpa) e₁
  · exact (hdisj (hR ▸ hs) ht').elim
  · exact (hdisj hs' (hR ▸ ht)).elim
  · -- Broken at the target, at `b`: the half-trajectories of `X₁` agree on the level `c₁ j₁`.
    have hn := manifoldMorseIndex_neg_add_manifoldMorseIndex_eq hf₁ hb r.property
    have hyb' := (mem_stableSet_iff_mem_unstableSet_neg uv).1 hyb
    have hbr := ((h₁.neg hf₁).exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords
      hf₁.neg (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.2.property) hv hyb' (by omega)).1
    refine Subtype.ext (Prod.ext
      (Subtype.ext (hX₀.injOn_fst_morseUnstableRecords _ _ hu hu' e₂)) (Subtype.ext ?_))
    exact (h₁.neg hf₁).eq_of_apply_eq_of_notMem_morseUnstableRecords hf₁.neg (p := r) (a := b)
      (c := ((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) (fun i ↦ i.property)
      (fun i ↦ neg_injective.ne (hc₁ i ⟨b, hb⟩)) (mem_morseLatourCell.1 uv.val.2.property)
      (mem_morseLatourCell.1 uv'.val.2.property) hv hv' hyb' (by omega) e₂'
      (neg_lt_neg (hgap₁ b hb (neg_lt_neg_iff.1 hbr))) e₃

/-- In dimension one, reading the configurations on the levels `c₀ j₀` and `c₁ j₁` is injective. -/
private theorem injective_reading
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x) :
    Injective fun uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r ↦
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) := by
  intro uv uv' hR
  replace hR : (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) =
      (uv'.val.1.val.2 j₀, uv'.val.1.val.1, uv'.val.2.val.2 j₁) := hR
  have hiff := reading_mem_pairRecords_iff (hf₁ := hf₁) h h₀ h₁ hf₀ hind hgap₀ hgap₁
  by_cases hB : uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r
  · exact eq_of_reading_eq_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hc₀ hc₁ hind hgap₀
      hgap₁ hB (not_not.1 fun hB' ↦ (hiff uv).1 (hR ▸ (hiff uv').2 hB') hB) hR
  -- Two unbroken configurations with the same end.
  have hB' := (hiff uv').1 (hR ▸ (hiff uv).2 hB)
  obtain ⟨hu, hv⟩ := notMem_morseContinuationSpaceBoundary.1 hB
  obtain ⟨hu', hv'⟩ := notMem_morseContinuationSpaceBoundary.1 hB'
  have e₂ : (uv.val.1.val.1 : M) = uv'.val.1.val.1 := congrArg (fun w ↦ w.2.1) hR
  have e₂' : (uv.val.2.val.1 : M) = uv'.val.2.val.1 :=
    (mem_morseContinuationSpace.1 uv.property).symm.trans
      (e₂.trans (mem_morseContinuationSpace.1 uv'.property))
  exact Subtype.ext (Prod.ext (Subtype.ext (hX₀.injOn_fst_morseUnstableRecords _ _ hu hu' e₂))
    (Subtype.ext ((hX₁.neg hf₁).injOn_fst_morseUnstableRecords _ _ hv hv' e₂')))

omit h h₀ h₁ hf₀ in
/-- Every record of a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is the reading of a configuration: the
unbroken configuration ending at that point. -/
private theorem pairRecords_subset_range_reading :
    hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) ⊆
      range fun uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r ↦
        (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) := by
  rintro _ ⟨y, hy, rfl⟩
  have hys : y ∈ (hX₁.neg hf₁).flow.unstableSet r := hX₁.stableSet_eq_unstableSet_neg hf₁ r ▸ hy.2
  refine ⟨⟨(⟨_, mem_morseLatourCell.2 (hX₀.morseUnstableRecords_subset_morseBrokenUnstableRecords
      (fun i ↦ i.property) (hX₀.mk_mem_morseUnstableRecords hy.1 _))⟩,
    ⟨_, mem_morseLatourCell.2 ((hX₁.neg hf₁).morseUnstableRecords_subset_morseBrokenUnstableRecords
      (fun i ↦ i.property) ((hX₁.neg hf₁).mk_mem_morseUnstableRecords hys _))⟩),
    mem_morseContinuationSpace.2 rfl⟩, ?_⟩
  rw [pairRecord_apply, hX₁.lowerLevelPoint_eq_upperLevelPoint_neg hf₁ hy.2 (lt_apply_of_mem j₁)]
  simp only [Set.domRestrict_apply, Pi.neg_apply]

/-- **The one-dimensional continuation space is the compactified intersection.** Let `(X₀, X₁)` be
a Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, record the
configurations on countably many levels `c₀` and `c₁` containing no critical value of `f₀` and of
`f₁` respectively, and let `ind p = ind r + 1`. If the level `c₀ j₀` lies just below `f₀ p` and the
level `c₁ j₁` just above `f₁ r`, reading a configuration as its point on the level `c₀ j₀`, its end
and its point on the level `c₁ j₁` is a homeomorphism from the continuation space `N(p, r)` along
the identity onto the closure of the records `TauCeti.IsAdaptedPseudoGradient.pairRecord` of the
points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, which carries the boundary of `N(p, r)` onto the points of
the closure that are not such records. -/
theorem exists_homeomorph_morseContinuationSpace_closure_pairRecords [Countable ι]
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x) :
    ∃ Ψ : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r ≃ₜ
        closure (hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) ''
          (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)),
      (∀ uv, (Ψ uv : M × M × M) = (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁)) ∧
      ∀ uv, uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r ↔
        (Ψ uv : M × M × M) ∉ hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) ''
          (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) := by
  set P := hX₀.pairRecord hX₁ (c₀ j₀) (c₁ j₁) '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
  have : CompactSpace (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :=
    h₀.compactSpace_morseContinuationSpace (.id M) h₁ hf₀ hf₁ (mfderiv_ne_zero_of_apply_eq hc₀)
      (mfderiv_ne_zero_of_apply_eq hc₁) p r
  -- The reading of the levels `c₀ j₀` and `c₁ j₁`.
  set π : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r → M × M × M :=
    fun uv ↦ (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁)
  have hπc : Continuous π := by fun_prop
  have hc₀' : c₀ j₀ < f₀ p := j₀.property
  -- It carries the continuation space into the closure of the records: an unbroken configuration
  -- to a record, a broken one to the record of a broken configuration, which is a limit of records.
  have hmem (uv) : π uv ∈ closure P := by
    by_cases hB : uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r
    · rcases mem_brokenRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁
        hB with ⟨-, -, hs⟩ | ⟨-, -, ht⟩
      · exact (h.exists_homeomorph_Ico_of_mem_sourceBrokenRecords h₀ h₁ hf₀ hf₁ hind hc₀' hgap₀
          (lt_apply_of_mem j₁) hgap₁ hs).1
      · exact (h.exists_homeomorph_Ico_of_mem_targetBrokenRecords h₀ h₁ hf₀ hf₁ hind hc₀' hgap₀
          (lt_apply_of_mem j₁) hgap₁ ht).1
    · exact subset_closure (reading_mem_pairRecords hB)
  let Ψ₀ : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r → closure P :=
    fun uv ↦ ⟨π uv, hmem uv⟩
  have hΨ₀ : IsClosedEmbedding Ψ₀ :=
    (hπc.subtype_mk hmem).isClosedEmbedding fun uv uv' huv ↦
      injective_reading h h₀ h₁ hf₀ hc₀ hc₁ hind hgap₀ hgap₁ (congrArg Subtype.val huv)
  -- It is onto, since its range is closed and contains the records.
  have hsurj : Surjective Ψ₀ := by
    rintro ⟨w, hw⟩
    obtain ⟨uv, huv⟩ := closure_minimal pairRecords_subset_range_reading
      (isCompact_range hπc).isClosed hw
    exact ⟨uv, Subtype.ext huv⟩
  refine ⟨hΨ₀.isEmbedding.toHomeomorphOfSurjective hsurj,
    fun uv ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ uv),
    fun uv ↦ ?_⟩
  rw [IsEmbedding.toHomeomorphOfSurjective_apply]
  have hiff := reading_mem_pairRecords_iff h h₀ h₁ hf₀ hind hgap₀ hgap₁ uv
  exact ⟨fun hB hP ↦ hiff.1 hP hB, fun hP ↦ not_not.1 fun hB ↦ hP (hiff.2 hB)⟩

/-- **The boundary of a one-dimensional continuation space is collared.** Let `(X₀, X₁)` be a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions, and record the
configurations on countably many levels `c₀` and `c₁` containing no critical value of `f₀` and of
`f₁` respectively, dense below `f₀ p` and above `f₁ r`. If `ind p = ind r + 1`, the boundary of the
continuation space `N(p, r)` along the identity, its once-broken configurations, has a collar: an
open embedding `∂N(p, r) × [0, 1) → N(p, r)` which is the inclusion at depth `0`. This is the collar
hypothesis of `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` for the
continuation spaces of dimension one. -/
theorem isCollared_morseContinuationSpaceBoundary [Countable ι]
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hdense₀ : Iio (f₀ p) ⊆ closure (range c₀)) (hdense₁ : Ioi (f₁ r) ⊆ closure (range c₁))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) :
    IsCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r →
      hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) := by
  -- Two levels of the families, just below `f₀ p` and just above `f₁ r`.
  obtain ⟨c, hcp, hgap⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c', hcr, hgap'⟩ := hf₁.exists_gt_forall_gt (f₁ r)
  obtain ⟨i₀, hi₀⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hcp (Ioo_subset_Iio_self.trans
    hdense₀)
  obtain ⟨i₁, hi₁⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hcr (Ioo_subset_Ioi_self.trans
    hdense₁)
  set j₀ : c₀ ⁻¹' Iio (f₀ p) := ⟨i₀, hi₀.2⟩
  set j₁ : (-c₁) ⁻¹' Iio ((-f₁) r) := ⟨i₁, neg_lt_neg hi₁.1⟩
  have hgap₀ (x) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f₀) (hxp : f₀ x < f₀ p) : f₀ x < c₀ j₀ :=
    (hgap x hx hxp).trans hi₀.1
  have hgap₁ (x) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f₁) (hrx : f₁ r < f₁ x) : c₁ j₁ < f₁ x :=
    hi₁.2.trans (hgap' x hx hrx)
  -- Transport the collar of the records of broken configurations along the reading of the levels.
  obtain ⟨Ψ, -, hΨB⟩ := h.exists_homeomorph_morseContinuationSpace_closure_pairRecords h₀ h₁ hf₀
    hc₀ hc₁ hind hgap₀ hgap₁
  have hcol := h.isCollared_closure_diff_pairRecords h₀ h₁ hf₀ hf₁ hind hi₀.2 hgap₀ hi₁.1 hgap₁
  exact hcol.of_homeomorph Ψ hΨB

end IsMorseSmalePair

end Continuation

end IsAdaptedPseudoGradient

end TauCeti
