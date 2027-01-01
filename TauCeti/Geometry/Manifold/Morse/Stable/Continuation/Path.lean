/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.CellPath
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space

/-!
# The Moore paths of continuation configurations

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients `X₀` and `X₁`, and let `φ : M → M'` be continuous. A point of
the continuation space `N(p, r)` along `φ` from a critical point `p` of `f₀` to a critical point
`r` of `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is a broken
half-trajectory of `X₀` leaving `p`, with end `e`, and a broken half-trajectory of `X₁` arriving at
`r`, starting at `φ e`. The first runs along the Moore path of its Latour cell from `p` to `e`,
parametrized by the values of `f₀` (`TauCeti.IsAdaptedPseudoGradient.morseLatourPath`), and its
image under `φ` runs from `φ p` to `φ e`; the second, read as a broken half-trajectory of `-X₁`
leaving `r`, runs along a Moore path from `r` to `φ e` parametrized by the values of `-f₁`, whose
reversal runs from `φ e` to `r`. Their concatenation is the **Moore path of a continuation
configuration** (`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath`), a Moore path in `M'`
from `φ p` to `r`.

These Moore paths concatenate along the composition maps of the continuation spaces:

* breaking at the source, the Moore path of a broken trajectory of `X₀` from `x` to `y` followed
  by a configuration from `y` to `r` is the image under `φ` of the Moore path of the trajectory,
  followed by the Moore path of the configuration
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath_morseContinuationSpaceSourceComp`),
  since the Latour paths concatenate along the composition maps of the Latour cells;
* breaking at the target, the half-trajectory of `-X₁` of a configuration from `p` to `y` followed
  by a broken trajectory of `X₁` from `y` to `z` runs, read backwards, along the Moore path of the
  half-trajectory of the configuration read backwards followed by that of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.symm_morseLatourPath_snd_morseContinuationSpaceTargetComp`),
  since a broken trajectory of `X₁` read backwards runs along the reversed Moore path
  (`TauCeti.IsAdaptedPseudoGradient.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph`).
  Hence the Moore path of the composite is the Moore path of the configuration followed by that of
  the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath_morseContinuationSpaceTargetComp`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseContinuationPath`: the evaluation of the continuation
  space along `φ` from `p` to `r` into the Moore paths of `M'`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseContinuationPath_eq_map_of_apply_eq`: when `φ` sends the end of the first half-trajectory to
  the critical point of the target, the Moore path is the image of that half-trajectory.
* `symm_morseLatourPath_neg_morseLatourCellComp`: read backwards, the Moore path of a composite
  half-trajectory of `-X₁` is that of the half-trajectory followed by that of the trajectory.
* `morseContinuationPath_morseContinuationSpaceSourceComp` and
  `morseContinuationPath_morseContinuationSpaceTargetComp`: the Moore paths concatenate along the
  composition maps.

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
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### The evaluation into Moore paths -/

/-- **The Moore path of a continuation configuration.** A point of the continuation space along `φ`
from the critical point `p` of `f₀` to the critical point `r` of `f₁` is a broken half-trajectory
of `X₀` leaving `p` and a broken half-trajectory of `-X₁` leaving `r`, such that `φ` sends the end
of the first to the end of the second. Its Moore path is the image under `φ` of the Moore path of
the first, parametrized by the values of `f₀`, followed by the reversal of the Moore path of the
second, parametrized by the values of `-f₁`: a Moore path in `M'` from `φ p` to `r`. -/
def morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MoorePath M') where
  toFun u := ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).map φ).trans
    ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) u.val.2).symm
    (by rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_symm,
          target_morseLatourPath]
        exact mem_morseContinuationSpace.1 u.property)
  continuous_toFun := by
    refine Continuous.moorePath_trans ?_ ?_ _
    · exact (MoorePath.continuous_map φ).comp
        ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p)).continuous.comp
          (continuous_fst.comp continuous_subtypeVal))
    · exact ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ r)).continuous.comp
          (continuous_snd.comp continuous_subtypeVal) |>.moorePath_symm

/-- The Moore path of a continuation configuration is the image under `φ` of the Moore path of its
half-trajectory of `X₀`, followed by the reversal of the Moore path of its half-trajectory of
`-X₁`. -/
theorem morseContinuationPath_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u =
      ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).map φ).trans
        ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) u.val.2).symm
        (by rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_symm,
              target_morseLatourPath]
            exact mem_morseContinuationSpace.1 u.property) :=
  (rfl)

/-- The Moore path of a continuation configuration from `p` to `r` starts at `φ p`. -/
@[simp]
theorem source_morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).source =
      φ p := by
  rw [morseContinuationPath_apply, MoorePath.source_trans, MoorePath.source_map,
    source_morseLatourPath]

/-- The Moore path of a continuation configuration from `p` to `r` ends at `r`. -/
@[simp]
theorem target_morseContinuationPath (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).target = r := by
  rw [morseContinuationPath_apply, MoorePath.target_trans, MoorePath.target_symm,
    source_morseLatourPath]

/-- **The Moore path of a configuration which reaches the target immediately.** If `φ` sends the end
of the half-trajectory of `X₀` of a continuation configuration to the critical point `r` itself, the
half-trajectory of `X₁` is constant, and the Moore path of the configuration is the image under `φ`
of the Moore path of the first half-trajectory. This is the case of every configuration into a
critical point `r` of top index, whose stable manifold is `{r}`. -/
theorem morseContinuationPath_eq_map_of_apply_eq (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
    (hu : φ u.val.1.val.1 = r) :
    hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u =
      (hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).map φ := by
  have hend : (u.val.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1 = r :=
    (mem_morseContinuationSpace.1 u.property).symm.trans hu
  have hlen : ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) u.val.2).symm.length = 0 := by
    rw [MoorePath.length_symm, length_morseLatourPath, hend, sub_self, Real.toNNReal_zero]
  -- A path of length zero is constant, and the constant path is a unit for concatenation.
  have htrans {γ δ : MoorePath M'} (hγδ : γ.target = δ.source) (hδ : δ.length = 0) :
      γ.trans δ hγδ = γ := by
    obtain ⟨x, rfl⟩ : ∃ x, δ = MoorePath.refl x := ⟨_, MoorePath.eq_refl_of_length_eq_zero hδ⟩
    exact MoorePath.trans_refl _ _
  exact (morseContinuationPath_apply ..).trans (htrans _ hlen)

/-- **The Moore paths of continuation configurations concatenate when breaking at the source**: the
Moore path of a broken trajectory of `X₀` from `x` to `y` followed by a configuration from `y` to
`r` is the image under `φ` of the Moore path of the trajectory, parametrized by the values of `f₀`,
followed by that of the configuration. -/
theorem morseContinuationPath_morseContinuationSpaceSourceComp (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, u)) =
      (((hX₀.morseLevelPath hf₀ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₀ x y))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          a).map φ).trans
        (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ y r u)
        (by rw [MoorePath.target_map, ContinuousMap.comp_apply, target_morseLevelPath,
          source_morseContinuationPath]) := by
  simp only [morseContinuationPath_apply, coe_morseContinuationSpaceSourceComp_apply,
    hX₀.morseLatourPath_morseLatourCellComp hf₀ hc₀ hdense₀ a u.val.1 h₀, MoorePath.map_trans]
  exact MoorePath.trans_assoc _ _ _ _ _

/-- **The Moore path of a composite half-trajectory of `-X₁`, read backwards.** For a broken
trajectory `b` of `X₁` from `y` to `z` and a half-trajectory `w` of `-X₁` leaving `y`, the reversed
Moore path of the composite of `b`, read backwards, and `w` is the reversed Moore path of `w`
followed by the Moore path of `b`, parametrized by the values of `f₁`. -/
theorem symm_morseLatourPath_neg_morseLatourCellComp (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (w : (hX₁.neg hf₁).morseLatourCell (-c₁) y) (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ z)
      ((hX₁.neg hf₁).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z b, w))).symm =
      ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ y) w).symm.trans
        ((hX₁.morseLevelPath hf₁ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₁ y z))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          b)
        (by rw [MoorePath.target_symm, source_morseLatourPath, ContinuousMap.comp_apply,
          source_morseLevelPath]) := by
  refine (congrArg MoorePath.symm ((hX₁.neg hf₁).morseLatourPath_morseLatourCellComp hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (fun x ↦ Ioo_neg_apply_subset_closure_range_neg hdense₁ (Set.equivOfEq criticalPoints_neg x))
    (x := Set.equivOfEq criticalPoints_neg.symm z) (q := Set.equivOfEq criticalPoints_neg.symm y)
    (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z b) w (h₁.neg hf₁))).trans ?_
  simp only [MoorePath.symm_trans]
  -- The backward reading of `b` runs along the reversal of the Moore path of `b`.
  congr 1
  exact symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph hX₁ hf₁ (hdense₁ y z) b

/-- **The half-trajectory of `-X₁` of a composite breaking at the target, read backwards.** For a
configuration from `p` to `y` followed by a broken trajectory of `X₁` from `y` to `z`, the reversed
Moore path of the half-trajectory of `-X₁` of the composite is the reversed Moore path of that of
the configuration, followed by the Moore path of the trajectory, parametrized by the values of
`f₁`. -/
theorem symm_morseLatourPath_snd_morseContinuationSpaceTargetComp
    (p : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (Ioo_neg_apply_subset_closure_range_neg hdense₁ z)
      (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (u, b)).val.2).symm =
      ((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ y) u.val.2).symm.trans
        ((hX₁.morseLevelPath hf₁ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₁ y z))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          b)
        (by rw [MoorePath.target_symm, source_morseLatourPath, ContinuousMap.comp_apply,
          source_morseLevelPath]) := by
  -- The half-trajectory of `-X₁` of the composite is the backward reading of `b`, followed by the
  -- half-trajectory of `u`.
  simp only [coe_morseContinuationSpaceTargetComp_apply]
  exact hX₁.symm_morseLatourPath_neg_morseLatourCellComp h₁ hf₁ hc₁ hdense₁ y z u.val.2 b

/-- **The Moore paths of continuation configurations concatenate when breaking at the target**:
the Moore path of a configuration from `p` to `y` followed by a broken trajectory of `X₁` from `y`
to `z` is the Moore path of the configuration followed by that of the trajectory, parametrized by
the values of `f₁`. -/
theorem morseContinuationPath_morseContinuationSpaceTargetComp (p : criticalPoints 𝓘(ℝ, E) f₀)
    (y z : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (u, b)) =
      (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p y u).trans
        ((hX₁.morseLevelPath hf₁ (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense₁ y z))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          b)
        (by rw [ContinuousMap.comp_apply, target_morseContinuationPath,
          source_morseLevelPath]) := by
  simp only [morseContinuationPath_apply]
  rw [MoorePath.trans_assoc _ _ _ _ (by rw [MoorePath.target_symm, source_morseLatourPath,
    ContinuousMap.comp_apply, source_morseLevelPath])]
  -- The half-trajectory of `X₀` of the composite is that of `u`, and its half-trajectory of `-X₁`,
  -- read backwards, is that of `u` read backwards followed by the trajectory.
  congr 1
  · rw [coe_morseContinuationSpaceTargetComp_apply]
  · exact symm_morseLatourPath_snd_morseContinuationSpaceTargetComp hX₀ φ hX₁ h₁ hf₁ hc₁ hdense₁ p y
      z u b

end IsAdaptedPseudoGradient

end TauCeti
