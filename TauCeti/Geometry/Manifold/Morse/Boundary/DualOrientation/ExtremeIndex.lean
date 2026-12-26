/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
import TauCeti.LinearAlgebra.Orientation.Exact.Basic

/-!
# The augmentation signs of the dual orientation data

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, oriented by
`oM`, `X` a pseudo-gradient adapted to `f`, and `𝔬` orientation data for `X`
(`TauCeti.MorseOrientation`). The critical points of index `n` of `f` are the critical points of
index `0` of `-f`. At such a point `p` two signs are defined:

* the *fundamental sign* of `p` for `𝔬` and `oM`
  (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign`), which compares the orientation of the
  unstable manifold of `p` for `X`, an open subset of `M`, with `oM`;
* the *augmentation sign* of `p` for the dual orientation data `𝔬.dual hX hf oM` of `-X`
  (`TauCeti.MorseOrientation.augmentationSign`), the sign of the orientation of the unstable
  manifold of `p` for `-X`, which is a point.

The dual orientation data are chosen so that the unstable manifold of `X` followed by that of `-X`
gives the orientation of `M`. With the second one a point, this says that the two signs agree
(`TauCeti.MorseOrientation.augmentationSign_dual`). Both are `0` at the other critical points. So
the fundamental chain of `f`, read as a cochain of `-f`, is the augmentation of `-f`.

## Main results

* `TauCeti.MorseOrientation.augmentationSign_dual`: the augmentation signs of the dual orientation
  data are the fundamental signs.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` and Poincaré
  duality).
-/

public section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace MorseOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The augmentation signs of the dual orientation data are the fundamental signs.** For the
orientation data for `-X` dual to `𝔬` with respect to the orientation `oM` of `M`, the augmentation
sign of a critical point of `-f` is its fundamental sign as a critical point of `f`, for `𝔬` and
`oM`. At a critical point of top index of `f`, the unstable manifold of `-X` is a point, whose sign
completes the orientation of the unstable manifold of `X` to `oM`; at the others both signs
vanish. -/
@[simp]
theorem augmentationSign_dual (𝔬 : MorseOrientation f X) (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    (𝔬.dual hX hf oM).augmentationSign p =
      hX.fundamentalSign 𝔬 oM (Set.equivOfEq criticalPoints_neg p) := by
  classical
  set q : criticalPoints 𝓘(ℝ, E) f := Set.equivOfEq criticalPoints_neg p
  have hqc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q :=
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property
  have hsum : manifoldMorseIndex 𝓘(ℝ, E) (-f) p + manifoldMorseIndex 𝓘(ℝ, E) f q = finrank ℝ E :=
    hqc.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) (-f) p = 0
  swap
  · rw [augmentationSign_of_morseIndex_ne_zero _ hp,
      IsAdaptedPseudoGradient.fundamentalSign_of_morseIndex_ne (by omega)]
  have hq' : manifoldMorseIndex 𝓘(ℝ, E) f q = finrank ℝ E := by omega
  rw [augmentationSign_of_morseIndex_eq_zero _ hp,
    IsAdaptedPseudoGradient.fundamentalSign_of_morseIndex_eq hq']
  -- The unstable orientation, scaled by the complementary sign, is the orientation of `M`.
  have key := IsAdaptedPseudoGradient.reindex_unstableFrameOrientation_complementaryOrientation
    (hX := hX) (𝔬.coord_mfderiv_chart q) hf hqc oM (𝔬.orientation q)
  rw [IsAdaptedPseudoGradient.unstableFrameOrientation_def] at key
  have key' := (Orientation.reindex_ofExact_of_right_eq_zero _ _ _ (𝔬.orientation q)
    ((𝔬.dual hX hf oM).orientation p) _ _ _ hq'
    (LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart q) q).toLinearMap
      (IsAdaptedPseudoGradient.bijective_unstableFrame_self 𝔬 hq')) (fun _ ↦ rfl)).symm.trans key
  rw [← IsAdaptedPseudoGradient.unstableOrientation_def 𝔬 hq'] at key'
  generalize ((𝔬.dual hX hf oM).orientation p).signBasis _ = s at key' ⊢
  rw [← key']
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [Orientation.intCast_units_smul_eq_ite, ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1),
      ite_eq_right (Module.Ray.ne_neg_self _), Units.val_neg, Units.val_one]

end MorseOrientation

end TauCeti
