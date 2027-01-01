/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold

/-!
# Morse–Smale maps between one-dimensional manifolds

Between compact one-dimensional manifolds, a map with surjective derivative is Morse–Smale as soon
as it sends no critical point of index `0` to a critical point of index `1`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.of_finrank_eq_one`). Indeed, away from this case
either the unstable manifold of the source is open, or the stable manifold of the target is.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.of_finrank_eq_one`: the criterion.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

open Function Set Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {φ : M → M'}

/-- **The Morse–Smale criterion in dimension one.** Between compact one-dimensional manifolds, a map
`φ` with surjective derivative is Morse–Smale for adapted pseudo-gradients, the source function
being Morse, if it sends no critical point of index `0` to a critical point of index `1`. -/
theorem IsMorseSmaleMap.of_finrank_eq_one (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hE : finrank ℝ E = 1)
    (hE' : finrank ℝ E' = 1) (hφ : ∀ y, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y))
    (h : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ a = 0 → manifoldMorseIndex 𝓘(ℝ, E) f₀ a = 0 →
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ b = 0 → manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 1 → φ a ≠ b) :
    IsMorseSmaleMap hX₀ hX₁ φ := by
  rw [isMorseSmaleMap_iff]
  rintro a b y ⟨hya, hyb⟩
  have ha := hX₀.mfderiv_eq_zero_of_mem_unstableSet hya
  have hb := hX₁.mfderiv_eq_zero_of_mem_stableSet hyb
  rcases manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one (I := 𝓘(ℝ, E)) hE f₀ a
    with hai | hai
  · -- The unstable manifold of `a` is `{a}`, so the stable manifold of `b` has to be open.
    rw [hX₀.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf₀ ha hai,
      mem_singleton_iff] at hya
    subst hya
    have hbi : manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 0 := by
      refine (manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one
        (I := 𝓘(ℝ, E')) hE' f₁ b).resolve_right fun hbi ↦ ?_
      exact h y b ha hai hb (hbi.trans hE')
        (hX₁.eq_of_mem_stableSet_of_finrank_eq_one hE' hb (by omega) hyb)
    exact top_unique (le_sup_of_le_right (span_mtangentConeAt_eq_top_of_mem_nhds
      ((hX₁.isOpen_stableSet_of_manifoldMorseIndex_eq_zero hb hbi).mem_nhds hyb)).ge)
  · -- The unstable manifold of `a` is open, and `φ` is a submersion.
    rw [span_mtangentConeAt_eq_top_of_mem_nhds
      ((hX₀.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf₀ ha hai).mem_nhds hya)]
    exact top_unique (le_sup_of_le_left ((Submodule.map_top _).trans
      (LinearMap.range_eq_top_of_surjective _ (hφ y))).ge)

end IsAdaptedPseudoGradient

end TauCeti
