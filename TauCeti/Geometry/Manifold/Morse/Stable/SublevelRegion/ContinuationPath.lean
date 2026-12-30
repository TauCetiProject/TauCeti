/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.SublevelRegion

/-!
# The two halves of a continuation configuration between saturated regions

Let `W₀` and `W₁` be saturated regions of two compact manifolds with Morse functions `f₀` and `f₁`
and adapted pseudo-gradients, and let `φ` map `W₀` into `W₁`. A continuation configuration along `φ`
from a critical point `p` in `W₀` to a critical point `r` in `W₁` is a broken half-trajectory
leaving `p` followed by a broken half-trajectory arriving at `r`, matched by `φ`. Its Moore path in
`W₁` (`TauCeti.IsAdaptedPseudoGradient.regionContinuationPath`) only sees the image under `φ` of the
first half.

This file records the two halves separately, the first one as a Moore path of `W₀`
(`TauCeti.IsAdaptedPseudoGradient.regionContinuationSourcePath`) and the second one as a Moore path
of `W₁` (`TauCeti.IsAdaptedPseudoGradient.regionContinuationTargetPath`). A time on the first path
is a place where a homotopy of maps defined on `W₀` can be inserted, before `φ` is applied. When a
configuration breaks at the source, only its first half is prolonged, and when it breaks at the
target only the second.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.regionContinuationSourcePath`,
  `TauCeti.IsAdaptedPseudoGradient.regionContinuationTargetPath`: the Moore paths in `W₀` and `W₁`
  of the two halves of a configuration.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionContinuationPath_eq_trans`: the Moore path of a configuration is the image under `φ` of its
  first half followed by its second half.
* `regionContinuationSourcePath_morseContinuationSpaceSourceComp`,
  `regionContinuationTargetPath_morseContinuationSpaceSourceComp`,
  `regionContinuationSourcePath_morseContinuationSpaceTargetComp`,
  `regionContinuationTargetPath_morseContinuationSpaceTargetComp`: the halves of a broken
  configuration.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

noncomputable section

open Set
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

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (hφ : MapsTo φ W₀ W₁) [Countable ι] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### The first half -/

/-- **The first half of a continuation configuration from a critical point in a saturated region**
`W₀`, as a Moore path of `W₀`: the broken half-trajectory of `X₀` leaving `p`, along which `f₀` does
not rise. -/
def regionContinuationSourcePath (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MoorePath W₀) :=
  MoorePath.codRestrictFamily
    ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p)).comp
      ⟨fun w ↦ w.val.1, continuous_fst.comp continuous_subtypeVal⟩) W₀ fun w ↦
    MoorePath.apply_mem_of_isSublevelSaturated hW₀
      (by rw [ContinuousMap.comp_apply, source_morseLatourPath]; exact p.property)
      fun s ↦ by
        simp only [ContinuousMap.comp_apply, source_morseLatourPath]
        exact (hX₀.apply_morseLatourPath_mem_Icc h₀ hf₀ hc₀ (hdense₀ p) _ s).2

variable (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPoints 𝓘(ℝ, E') f₁)

/-- Included in `M`, the first half of a configuration is the Moore path of its half-trajectory of
`X₀`. -/
@[simp]
theorem map_subtypeVal_regionContinuationSourcePath
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p r w).map
        (.subtypeVal W₀) = hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.1 := by
  rw [regionContinuationSourcePath, MoorePath.codRestrictFamily_apply,
    MoorePath.map_subtypeVal_codRestrict]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]

/-- The first half of a configuration from `p` starts at `p`. -/
@[simp]
theorem source_regionContinuationSourcePath (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p r w).source =
      ⟨p, p.property⟩ :=
  Subtype.ext <| by
    rw [regionContinuationSourcePath, MoorePath.codRestrictFamily_apply,
      MoorePath.coe_source_codRestrict, ContinuousMap.comp_apply, source_morseLatourPath]

/-- The first half of a configuration ends at the end of its half-trajectory of `X₀`. -/
theorem coe_target_regionContinuationSourcePath
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    ((hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p r w).target : M) =
      w.val.1.val.1 := by
  rw [regionContinuationSourcePath, MoorePath.codRestrictFamily_apply,
    MoorePath.coe_target_codRestrict, ContinuousMap.comp_apply, target_morseLatourPath]
  simp only [ContinuousMap.coe_mk]

/-- **Breaking at the source prolongs the first half** by the broken trajectory. -/
theorem regionContinuationSourcePath_morseContinuationSpaceSourceComp
    (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w)) =
      (hX₀.regionLevelPath hf₀ hdense₀ hW₀ x y a).trans
        (hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ y r w)
        (by rw [target_regionLevelPath, source_regionContinuationSourcePath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationSourcePath, map_subtypeVal_regionLevelPath,
    coe_morseContinuationSpaceSourceComp_apply]
  exact hX₀.morseLatourPath_morseLatourCellComp hf₀ hc₀ hdense₀ a w.val.1 h₀

/-- **Breaking at the target does not change the first half.** -/
@[simp]
theorem regionContinuationSourcePath_morseContinuationSpaceTargetComp
    (y z : criticalPoints 𝓘(ℝ, E') f₁) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)) =
      hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p y w := by
  refine MoorePath.map_subtypeVal_injective ?_
  simp only [map_subtypeVal_regionContinuationSourcePath,
    coe_morseContinuationSpaceTargetComp_apply]

/-! ### The second half -/

include hW₀ hφ h₀ hf₀ hc₀ hdense₀ hW₁ in
/-- **The second half of a configuration from a critical point in `W₀` stays in `W₁`**: it starts at
the image under `φ` of the end of the first half, and `f₁` does not rise along it. -/
theorem symm_morseLatourPath_snd_apply_mem (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
    (t : NNReal) :
    ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2).symm t ∈ W₁ := by
  -- It is the part of the Moore path of the configuration after the first half.
  have h := hX₀.morseContinuationPath_apply_mem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ r p.property w
    (((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.1).map φ).length + t)
  rwa [morseContinuationPath_apply, MoorePath.trans_apply_length_add] at h

/-- **The second half of a continuation configuration between saturated regions**, as a Moore path
of `W₁`: the broken half-trajectory of `-X₁` leaving `r`, read backwards. -/
def regionContinuationTargetPath :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MoorePath W₁) :=
  MoorePath.codRestrictFamily
    ⟨fun w ↦ ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2).symm,
      (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ r)).continuous.comp
          (continuous_snd.comp continuous_subtypeVal)).moorePath_symm⟩ W₁
    (hX₀.symm_morseLatourPath_snd_apply_mem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      p r)

/-- Included in `M'`, the second half of a configuration is the reversed Moore path of its
half-trajectory of `-X₁`. -/
@[simp]
theorem map_subtypeVal_regionContinuationTargetPath
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
        w).map (.subtypeVal W₁) =
      ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2).symm := by
  rw [regionContinuationTargetPath, MoorePath.codRestrictFamily_apply,
    MoorePath.map_subtypeVal_codRestrict, ContinuousMap.coe_mk]

/-- **The two halves of a configuration match**: the second one starts at the image under `φ` of the
end of the first one. -/
theorem source_regionContinuationTargetPath
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
        w).source =
      φ.mapsToRestrict hφ
        (hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p r w).target :=
  Subtype.ext <| by
    rw [regionContinuationTargetPath, MoorePath.codRestrictFamily_apply,
      MoorePath.coe_source_codRestrict, ContinuousMap.coe_mk, MoorePath.source_symm,
      target_morseLatourPath, ContinuousMap.coe_mapsToRestrict_apply,
      coe_target_regionContinuationSourcePath]
    exact (mem_morseContinuationSpace.1 w.property).symm

/-- **The Moore path of a configuration between saturated regions** is the image under `φ` of its
first half, followed by its second half. -/
theorem regionContinuationPath_eq_trans (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r w =
      ((hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ p r w).map
          (φ.mapsToRestrict hφ)).trans
        (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
          w) (by rw [MoorePath.target_map, source_regionContinuationTargetPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationPath, morseContinuationPath_apply, MoorePath.map_map,
    ContinuousMap.subtypeVal_comp_mapsToRestrict, map_subtypeVal_regionContinuationTargetPath]
  simp only [← MoorePath.map_map, map_subtypeVal_regionContinuationSourcePath]

/-- The second half of a configuration to `r` ends at `r`. -/
@[simp]
theorem target_regionContinuationTargetPath (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
      w).target = ⟨r, r.property⟩ :=
  Subtype.ext <| by
    rw [regionContinuationTargetPath, MoorePath.codRestrictFamily_apply,
      MoorePath.coe_target_codRestrict, ContinuousMap.coe_mk, MoorePath.target_symm,
      source_morseLatourPath]

/-- **Breaking at the source does not change the second half.** -/
@[simp]
theorem regionContinuationTargetPath_morseContinuationSpaceSourceComp
    (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w)) =
      hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ y r
        w := by
  refine MoorePath.map_subtypeVal_injective ?_
  simp only [map_subtypeVal_regionContinuationTargetPath,
    coe_morseContinuationSpaceSourceComp_apply]

/-- **Breaking at the target prolongs the second half** by the broken trajectory. -/
theorem regionContinuationTargetPath_morseContinuationSpaceTargetComp
    (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)) =
      (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p y
          w).trans (hX₁.regionLevelPath hf₁ hdense₁ hW₁ y z b)
        (by rw [target_regionContinuationTargetPath, source_regionLevelPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationTargetPath, map_subtypeVal_regionLevelPath]
  exact symm_morseLatourPath_snd_morseContinuationSpaceTargetComp hX₀ φ hX₁ h₁ hf₁ hc₁ hdense₁ p y z
    w b

end IsAdaptedPseudoGradient

end TauCeti
