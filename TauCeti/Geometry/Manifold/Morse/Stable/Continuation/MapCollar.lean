/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Boundary.Map.Compactification
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid
import TauCeti.Topology.Homeomorph.Closure

/-!
# The boundary of the one-dimensional continuation spaces along a Morse–Smale map

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, and let `φ : M → M'` be a smooth map
which is Morse–Smale for `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). Record the
configurations on countably many levels `c₀` of `f₀` and `c₁` of `f₁` containing no critical
value. For a critical point `p` of `f₀` and a critical point `r` of `f₁`, the continuation space
`N(p, r)` along `φ` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is the space of
pairs of a broken half-trajectory of `X₀` leaving `p` and a broken half-trajectory of `X₁` arriving
at `r`, the image under `φ` of the end of the first being the start of the second. Its unbroken
part is `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, of dimension `ind p - ind r`, and its boundary `∂N(p, r)`
is made of the broken configurations. For the identity of `M`, the results of this file give those
of `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Collar`.

When `ind p ≤ ind r + 1`, a broken configuration is a composite of a rigid trajectory and a rigid
configuration, so for levels dense between the critical values the boundary is finite
(`IsMorseSmaleMap.finite_morseContinuationSpaceBoundary`). When `ind p = ind r + 1` it is also
collared (`IsMorseSmaleMap.isCollared_morseContinuationSpaceBoundary`): there is an open embedding
`∂N(p, r) × [0, 1) → N(p, r)` which is the inclusion at depth `0`. The proof reads a configuration
on two levels: its point on a level `c₀ j₀` just below `f₀ p`, its end, and its point on a level
`c₁ j₁` just above `f₁ r`. A configuration breaks at most once, at the source or at the target
(`IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet`), and its reading is the
record `TauCeti.IsAdaptedPseudoGradient.mapRecord` of its end when it is unbroken, or the record
of a broken configuration
(`TauCeti.IsAdaptedPseudoGradient.sourceBrokenMapRecords`,
`TauCeti.IsAdaptedPseudoGradient.targetBrokenMapRecords`) otherwise. Two broken configurations
with the same reading break on the same side, at the same critical point, and agree on one level
above the break (`IsMorseSmale.eq_of_apply_eq_of_notMem_morseUnstableRecords`). So the reading is
a continuous injection of the compact space `N(p, r)` onto the closure of the records of the
points of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, hence a homeomorphism, which carries the boundary onto
the records of broken configurations
(`IsMorseSmaleMap.exists_homeomorph_morseContinuationSpace_closure_mapRecords`). Those form a
collared boundary of the closure (`IsMorseSmaleMap.isCollared_closure_diff_mapRecords`, in
`TauCeti.Geometry.Manifold.Morse.Boundary.Map.Compactification`), and the collar is transported
back to `N(p, r)`. These are the collar and boundary inputs, for the continuation spaces of
dimension one along `φ`, of the existence theorem for representing continuation chain systems
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `finite_morseContinuationSpaceBoundary`: the boundaries of the continuation spaces of dimension
  at most one along `φ` are finite.
* `exists_homeomorph_morseContinuationSpace_closure_mapRecords`: in dimension one, reading two
  levels identifies the continuation space along `φ` with the compactified intersection.
* `isCollared_morseContinuationSpaceBoundary`: in dimension one, the boundary of the continuation
  space along `φ` is collared.
* `isCollared_morseContinuationSpaceBoundary_of_le_add_one`,
  `nonempty_chartedSpace_morseContinuationSpaceBoundary_of_le_add_one`: in dimension at most one,
  the boundary of the continuation space along `φ` is collared, and it is a manifold of one
  dimension less.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map, their boundaries and the direct maps).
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
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {ι : Type*}

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

include h h₀ h₁ hf₀

/-- **In dimension at most one, the boundary of a continuation space along a map is finite.** For a
Morse–Smale map `φ` of class `C¹` and Morse–Smale pseudo-gradients adapted to Morse functions, and
levels containing no critical value of `f₀` and of `f₁`, dense between `f₀ p` and the critical
values of `f₀` below it and between `f₁ r` and those of `f₁` above it, if `ind p ≤ ind r + 1`
every broken configuration from `p` to `r` along `φ` is a composite of a rigid trajectory and a
rigid configuration, of which there are finitely many. -/
theorem finite_morseContinuationSpaceBoundary (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ p) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1) :
    (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r).Finite := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ p r hdense₀ hdense₁]
  refine (finite_iUnion fun z ↦ ?_).union (finite_iUnion fun w ↦ ?_)
  · -- A face at the source is the image of a product of rigid spaces, or of an empty product.
    rcases isEmpty_or_nonempty (hX₀.morseBrokenTrajectorySpace c₀ p z ×
        hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r) with hP | ⟨a, d⟩
    · exact finite_range _
    have hpz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.property
    have hzr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ ⟨d⟩
    have := h₀.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₀ (c := c₀) (x := p) (z := z)
      (by omega)
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (p := z)
      (r := r) hφ (by omega)
    exact finite_range _
  · -- So is a face at the target.
    rcases isEmpty_or_nonempty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w ×
        hX₁.morseBrokenTrajectorySpace c₁ w r) with hP | ⟨e, b⟩
    · exact finite_range _
    have hpw := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ ⟨e⟩
    have hwr := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.property
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (p := p)
      (r := w) hφ (by omega)
    have := h₁.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₁ (c := c₁) (x := w) (z := r)
      (by omega)
    exact finite_range _

/-! ### Reading configurations on two levels -/

variable {j₀ : c₀ ⁻¹' Iio (f₀ p)} {j₁ : (-c₁) ⁻¹' Iio ((-f₁) r)}

omit h h₀ h₁ hf₀ in
/-- The image under `φ` of the end of the half-trajectory of `X₀` of a configuration is the end of
its half-trajectory of `-X₁`. -/
private theorem apply_fst_fst_eq_snd_fst
    (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    φ (uv.val.1.val.1 : M) = uv.val.2.val.1 :=
  mem_morseContinuationSpace.1 uv.property

omit h h₀ h₁ hf₀ in
/-- The image under `φ` of the end of a configuration lies on the stable manifold of `b` for `X₁`
exactly when the end of its half-trajectory of `-X₁` lies on the unstable manifold of `b` for
`-X₁`. -/
private theorem apply_mem_stableSet_iff_mem_unstableSet_neg
    (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) {b : M'} :
    φ (uv.val.1.val.1 : M) ∈ hX₁.flow.stableSet b ↔
      (uv.val.2.val.1 : M') ∈ (hX₁.neg hf₁).flow.unstableSet b := by
  rw [hX₁.stableSet_eq_unstableSet_neg hf₁, apply_fst_fst_eq_snd_fst uv]

omit h h₀ h₁ hf₀ in
/-- The reading of an unbroken configuration from `p` to `r` on the levels `c₀ j₀` and `c₁ j₁` is
the record of its end, a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. -/
private theorem reading_mem_mapRecords
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
      hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) := by
  have hy := mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary huv
  obtain ⟨hu, hv⟩ := notMem_morseContinuationSpaceBoundary.1 huv
  refine ⟨_, hy, ?_⟩
  rw [mapRecord_apply, (hX₀.mem_morseUnstableRecords.1 hu).2 j₀, apply_fst_fst_eq_snd_fst uv,
    lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg hX₁ hf₁ hv]
  simp only [Set.domRestrict_apply]

/-- **Broken configurations in dimension one.** If `ind p = ind r + 1`, a broken configuration from
`p` to `r` along `φ` breaks once: either its half-trajectory of `X₀` breaks and that of `X₁` does
not, and its reading on levels `c₀ j₀` just below `f₀ p` and `c₁ j₁` just above `f₁ r` is the record
of a configuration broken at the source; or the other way round, and its reading is the record of a
configuration broken at the target. -/
private theorem mem_brokenMapRecords_of_mem_morseContinuationSpaceBoundary
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r) :
    ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∉
        hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
      (uv.val.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∈
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) ∧
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.sourceBrokenMapRecords φ hX₁ p r (c₀ j₀) (c₁ j₁)) ∨
    ((uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
        hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
      (uv.val.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∉
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) ∧
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.targetBrokenMapRecords φ hX₁ p r (c₀ j₀) (c₁ j₁)) := by
  obtain ⟨a, ha, b, hb, ⟨hya, hyb⟩, hrb, hba, hap, hu, hv⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ uv
  by_cases hu' : (uv.val.1.val : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
      hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀)
  · -- Broken at the target, at `b`, with `ind b = ind p`.
    have hv' : (uv.val.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∉
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
      mem_morseLatourCellBoundary.1 ((mem_morseContinuationSpaceBoundary.1 huv).resolve_left
        (notMem_morseLatourCellBoundary.2 hu'))
    have hrb' := hv hv'
    have hn := (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hb).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq
      (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
    obtain ⟨hbr, z, hz, hzi⟩ :=
      (h₁.neg hf₁).exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf₁.neg
        (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.2.property) hv'
        ((apply_mem_stableSet_iff_mem_unstableSet_neg uv).1 hyb) (by omega)
    have hcb : c₁ j₁ < f₁ b := hgap₁ b hb (neg_lt_neg_iff.1 hbr)
    obtain ⟨hzv, t, ht⟩ := (hzi j₁).1 (neg_lt_neg hcb)
    have hz' : hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r =
        (hX₁.neg hf₁).flow.unstableSet r ∩ (hX₁.neg hf₁).flow.stableSet b := by
      rw [inter_comm, hX₁.stableSet_eq_unstableSet_neg hf₁, hX₁.unstableSet_eq_stableSet_neg hf₁]
    have hu'' := hX₀.mem_morseUnstableRecords.1 hu'
    refine Or.inr ⟨hu', hv', (hX₀.mem_targetBrokenMapRecords_iff φ hX₁).2 ⟨b, by omega, by omega,
      ⟨hu''.1, hyb⟩, hu''.2 j₀, ?_, neg_injective hzv⟩⟩
    rw [hz', ← ht]
    exact (hX₁.neg hf₁).flow.isInvariant_unstableSet_inter_stableSet _ _ t hz
  · -- Broken at the source, at `a`, with `ind a = ind r`.
    have hap' := hu hu'
    have hv' : (uv.val.2.val : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∈
        (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
      not_not.1 fun hv' ↦ by have := hv hv'; omega
    obtain ⟨hpa, z, hz, hzi⟩ :=
      h₀.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf₀
        (fun i ↦ i.property) (mem_morseLatourCell.1 uv.val.1.property) hu' hya (by omega)
    obtain ⟨hzv, t, ht⟩ := (hzi j₀).1 (hgap₀ a ha hpa)
    have hys := (apply_mem_stableSet_iff_mem_unstableSet_neg uv).2
      ((hX₁.neg hf₁).mem_morseUnstableRecords.1 hv').1
    refine Or.inl ⟨hu', hv', (hX₀.mem_sourceBrokenMapRecords_iff φ hX₁).2 ⟨a, by omega, by omega,
      ht ▸ hX₀.flow.isInvariant_unstableSet_inter_stableSet _ _ t hz, hzv, ⟨hya, hys⟩, ?_⟩⟩
    rw [apply_fst_fst_eq_snd_fst uv]
    exact (lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg hX₁ hf₁ hv').symm

/-- The reading of a configuration is the record of a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`
exactly when the configuration is unbroken. -/
private theorem reading_mem_mapRecords_iff
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    (uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) ∈
        hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) ↔
      uv ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r := by
  refine ⟨fun hP huv ↦ (hX₀.disjoint_mapRecords_brokenMapRecords φ hX₁).notMem_of_mem_left hP ?_,
    reading_mem_mapRecords⟩
  rcases mem_brokenMapRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁ huv
    with ⟨-, -, hs⟩ | ⟨-, -, ht⟩
  · exact Or.inl hs
  · exact Or.inr ht

/-- In dimension one, two broken configurations with the same reading on the levels `c₀ j₀` and
`c₁ j₁` are equal: they break on the same side, at the same critical point, and the
half-trajectories broken there agree on one level above the break. -/
private theorem eq_of_reading_eq_of_mem_morseContinuationSpaceBoundary
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x)
    {uv uv' : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (hB : uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)
    (hB' : uv' ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)
    (hR : (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) =
      (uv'.val.1.val.2 j₀, uv'.val.1.val.1, uv'.val.2.val.2 j₁)) : uv = uv' := by
  obtain ⟨e₁, e₂, e₃⟩ := (by simpa only [Prod.mk.injEq] using hR :
    uv.val.1.val.2 j₀ = uv'.val.1.val.2 j₀ ∧ (uv.val.1.val.1 : M) = uv'.val.1.val.1 ∧
      uv.val.2.val.2 j₁ = uv'.val.2.val.2 j₁)
  have e₂' : (uv.val.2.val.1 : M') = uv'.val.2.val.1 := by
    rw [← apply_fst_fst_eq_snd_fst uv, ← apply_fst_fst_eq_snd_fst uv', e₂]
  obtain ⟨a, ha, b, hb, ⟨hya, hyb⟩, hrb, hba, hap, -⟩ :=
    h.exists_mem_unstableSet_inter_preimage_stableSet h₀ h₁ hf₀ uv
  have hdisj := (hX₀.disjoint_sourceBrokenMapRecords_targetBrokenMapRecords φ hX₁ p r (c₀ j₀)
    (c₁ j₁)).notMem_of_mem_left
  rcases mem_brokenMapRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁ hB
    with ⟨hu, hv, hs⟩ | ⟨hu, hv, ht⟩ <;>
  rcases mem_brokenMapRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀ hgap₁
    hB' with ⟨hu', hv', hs'⟩ | ⟨hu', hv', ht'⟩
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
    have hn := (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hb).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq
      (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
    have hyb' := (apply_mem_stableSet_iff_mem_unstableSet_neg uv).1 hyb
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
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x) :
    Injective fun uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ↦
      (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) := by
  intro uv uv' hR
  beta_reduce at hR
  have hiff := reading_mem_mapRecords_iff (hf₁ := hf₁) h h₀ h₁ hf₀ hind hgap₀ hgap₁
  by_cases hB : uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r
  · exact eq_of_reading_eq_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hc₀ hc₁ hind hgap₀
      hgap₁ hB (not_not.1 fun hB' ↦ (hiff uv).1 (hR ▸ (hiff uv').2 hB') hB) hR
  -- Two unbroken configurations with the same end.
  have hB' := (hiff uv').1 (hR ▸ (hiff uv).2 hB)
  obtain ⟨hu, hv⟩ := notMem_morseContinuationSpaceBoundary.1 hB
  obtain ⟨hu', hv'⟩ := notMem_morseContinuationSpaceBoundary.1 hB'
  have e₂ : (uv.val.1.val.1 : M) = uv'.val.1.val.1 := congrArg (fun w ↦ w.2.1) hR
  have e₂' : (uv.val.2.val.1 : M') = uv'.val.2.val.1 := by
    rw [← apply_fst_fst_eq_snd_fst uv, ← apply_fst_fst_eq_snd_fst uv', e₂]
  exact Subtype.ext (Prod.ext (Subtype.ext (hX₀.injOn_fst_morseUnstableRecords _ _ hu hu' e₂))
    (Subtype.ext ((hX₁.neg hf₁).injOn_fst_morseUnstableRecords _ _ hv hv' e₂')))

omit h h₀ h₁ hf₀ in
/-- Every record of a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is the reading of a configuration:
the unbroken configuration ending at that point. -/
private theorem mapRecords_subset_range_reading :
    hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) ⊆
      range fun uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ↦
        (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁) := by
  rintro _ ⟨y, hy, rfl⟩
  have hys : φ y ∈ (hX₁.neg hf₁).flow.unstableSet r :=
    hX₁.stableSet_eq_unstableSet_neg hf₁ r ▸ hy.2
  refine ⟨⟨(hX₀.morseLatourCellOfMemUnstableSet c₀ hy.1,
    (hX₁.neg hf₁).morseLatourCellOfMemUnstableSet (-c₁) hys),
    mem_morseContinuationSpace.2 (by simp only [coe_morseLatourCellOfMemUnstableSet])⟩, ?_⟩
  rw [mapRecord_apply, lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg hX₁ hf₁
    ((hX₁.neg hf₁).mk_mem_morseUnstableRecords hys _)]
  simp only [coe_morseLatourCellOfMemUnstableSet, Set.domRestrict_apply]

/-- **The one-dimensional continuation space along a map is the compactified intersection.** Let
`φ` be a smooth Morse–Smale map for Morse–Smale pseudo-gradients adapted to Morse functions, record
the configurations on countably many levels `c₀` and `c₁` containing no critical value of `f₀` and
of `f₁` respectively, and let `ind p = ind r + 1`. If the level `c₀ j₀` lies just below `f₀ p` and
the level `c₁ j₁` just above `f₁ r`, reading a configuration as its point on the level `c₀ j₀`, its
end and its point on the level `c₁ j₁` is a homeomorphism from the continuation space `N(p, r)`
along `φ` onto the closure of the records `TauCeti.IsAdaptedPseudoGradient.mapRecord` of the points
of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, which carries the boundary of `N(p, r)` onto the points of the
closure that are not such records. -/
theorem exists_homeomorph_morseContinuationSpace_closure_mapRecords [Countable ι]
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀ j₀)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ j₁ < f₁ x) :
    ∃ Ψ : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ≃ₜ
        closure (hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)),
      (∀ uv, (Ψ uv : M × M × M') = (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁)) ∧
      ∀ uv, uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r ↔
        (Ψ uv : M × M × M') ∉ hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) := by
  have : CompactSpace (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :=
    h₀.compactSpace_morseContinuationSpace φ h₁ hf₀ hf₁ (mfderiv_ne_zero_of_apply_eq hc₀)
      (mfderiv_ne_zero_of_apply_eq hc₁) p r
  -- The reading of the levels `c₀ j₀` and `c₁ j₁`.
  set π : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r → M × M × M' :=
    fun uv ↦ (uv.val.1.val.2 j₀, uv.val.1.val.1, uv.val.2.val.2 j₁)
  have hπc : Continuous π := by fun_prop
  have hc₀' : c₀ j₀ < f₀ p := j₀.property
  have hc₁' : f₁ r < c₁ j₁ := neg_lt_neg_iff.1 j₁.property
  -- It carries the continuation space into the closure of the records: an unbroken configuration
  -- to a record, a broken one to the record of a broken configuration, which is a limit of records.
  have hmem (uv) : π uv ∈ closure (hX₀.mapRecord φ hX₁ (c₀ j₀) (c₁ j₁) ''
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) := by
    by_cases hB : uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r
    · rcases mem_brokenMapRecords_of_mem_morseContinuationSpaceBoundary h h₀ h₁ hf₀ hind hgap₀
        hgap₁ hB with ⟨-, -, hs⟩ | ⟨-, -, ht⟩
      · exact (h.exists_homeomorph_Ico_of_mem_sourceBrokenMapRecords h₀ h₁ hf₀ hf₁ hind hc₀'
          hgap₀ hc₁' hgap₁ hφ hs).1
      · exact (h.exists_homeomorph_Ico_of_mem_targetBrokenMapRecords h₀ h₁ hf₀ hf₁ hind hc₀'
          hgap₀ hc₁' hgap₁ hφ ht).1
    · exact subset_closure (reading_mem_mapRecords hB)
  -- It is a homeomorphism onto that closure, since its range is closed and contains the records.
  obtain ⟨Ψ, hΨ⟩ := hπc.exists_homeomorph_closure_of_injective
    (injective_reading h h₀ h₁ hf₀ hc₀ hc₁ hind hgap₀ hgap₁) hmem mapRecords_subset_range_reading
  refine ⟨Ψ, hΨ, fun uv ↦ ?_⟩
  rw [hΨ]
  exact (reading_mem_mapRecords_iff h h₀ h₁ hf₀ hind hgap₀ hgap₁ uv).not_left.symm

/-- **The boundary of a one-dimensional continuation space along a map is collared.** Let `φ` be a
smooth Morse–Smale map for Morse–Smale pseudo-gradients adapted to Morse functions, and record the
configurations on countably many levels `c₀` and `c₁` containing no critical value of `f₀` and of
`f₁` respectively, dense below `f₀ p` and above `f₁ r`. If `ind p = ind r + 1`, the boundary of the
continuation space `N(p, r)` along `φ`, its once-broken configurations, has a collar: an open
embedding `∂N(p, r) × [0, 1) → N(p, r)` which is the inclusion at depth `0`. This is the collar
hypothesis of `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` for the
continuation spaces of dimension one along `φ`. -/
theorem isCollared_morseContinuationSpaceBoundary [Countable ι]
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hdense₀ : Iio (f₀ p) ⊆ closure (range c₀)) (hdense₁ : Ioi (f₁ r) ⊆ closure (range c₁))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1) :
    IsCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r →
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  -- Two levels of the families, just below `f₀ p` and just above `f₁ r`.
  obtain ⟨j₀, hgap₀⟩ := hf₀.exists_mem_preimage_Iio_forall_lt_of_subset_closure_range hdense₀
  obtain ⟨j₁, hgap₁⟩ := hf₁.exists_mem_preimage_neg_Iio_forall_gt_of_subset_closure_range hdense₁
  -- Transport the collar of the records of broken configurations along the reading of the levels.
  obtain ⟨Ψ, -, hΨB⟩ := h.exists_homeomorph_morseContinuationSpace_closure_mapRecords h₀ h₁ hf₀
    hφ hc₀ hc₁ hind hgap₀ hgap₁
  have hcol := h.isCollared_closure_diff_mapRecords h₀ h₁ hf₀ hf₁ hind j₀.property hgap₀
    (neg_lt_neg_iff.1 j₁.property) hgap₁ hφ
  exact hcol.of_homeomorph Ψ hΨB

/-- **The boundary of a rigid continuation space along a map is collared**: if `ind p ≤ ind r`, the
boundary of the continuation space `N(p, r)` along `φ` is empty
(`IsMorseSmaleMap.morseContinuationSpaceBoundary_eq_empty`). -/
theorem isCollared_morseContinuationSpaceBoundary_of_le
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    IsCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r →
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  have := isEmpty_coe_sort.2 (h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ (hf₁ := hf₁)
    (c₀ := c₀) (c₁ := c₁) hind)
  exact isCollared_of_isEmpty _

/-- **The boundary of a continuation space along a smooth Morse–Smale map is collared in
dimension at most one**: it is empty in dimension at most zero
(`IsMorseSmaleMap.isCollared_morseContinuationSpaceBoundary_of_le`), and collared by
`IsMorseSmaleMap.isCollared_morseContinuationSpaceBoundary` in dimension one. -/
theorem isCollared_morseContinuationSpaceBoundary_of_le_add_one [Countable ι]
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hdense₀ : Iio (f₀ p) ⊆ closure (range c₀)) (hdense₁ : Ioi (f₁ r) ⊆ closure (range c₁))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1) :
    IsCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r →
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :=
  (lt_or_ge (manifoldMorseIndex 𝓘(ℝ, E') f₁ r) (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)).elim
    (fun _ ↦ h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁
      (by omega))
    (h.isCollared_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀)

/-- **In dimension at most one, the boundary of a continuation space along a map is a manifold.**
If `ind p ≤ ind r + 1`, the boundary `∂N(p, r)` of the continuation space along a Morse–Smale map
`φ` of class `C¹` is a topological manifold modelled on `ℝᵈ`, `d + ind r + 1 = ind p`. In
dimension one it is finite (`IsMorseSmaleMap.finite_morseContinuationSpaceBoundary`), so `d = 0`.
When `ind p ≤ ind r` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseContinuationSpaceBoundary_of_le_add_one {d : ℕ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ p) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ w) ⊆ closure (range c₁))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ p →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ p) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)) := by
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f₀ p) (manifoldMorseIndex 𝓘(ℝ, E') f₁ r)
    with hle | hlt
  · rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hle]
    exact ⟨ChartedSpace.empty _ _⟩
  obtain rfl : d = 0 := by have := hd hlt; omega
  have := (h.finite_morseContinuationSpaceBoundary h₀ h₁ hf₀ (hf₁ := hf₁) hφ hc₀ hc₁ hdense₀
    hdense₁ hind).to_subtype
  exact ⟨ChartedSpace.ofDiscreteTopology⟩

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
