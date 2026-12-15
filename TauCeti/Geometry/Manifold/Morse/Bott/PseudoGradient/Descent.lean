/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Descent
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# Morse–Bott pseudo-gradients descend along local diffeomorphisms

Let `p : N → M` be a smooth surjective local diffeomorphism, such as the projection of a covering
space, `f` a function on `M`, and `Y` a vector field on `N` which is a pseudo-gradient adapted to
`f ∘ p` in the Morse–Bott sense (`TauCeti.IsBottAdaptedPseudoGradient`). If a vector field `X` on
`M` is `p`-related to `Y`, that is `dp_z (Y z) = X (p z)` for every `z`, then `X` is adapted to
`f` in the Morse–Bott sense (`TauCeti.IsBottAdaptedPseudoGradient.descend`). All three conditions
are local, and `p` identifies a neighbourhood of each point `z` with a neighbourhood of `p z`:

* **Smoothness.** Near `p z`, the section `y ↦ X y` is the image of the section `Y` under the
  tangent map of `p`, read through a local inverse `σ` of `p`: `X y = dp (Y (σ y))`.
* **Decrease.** The differential of `f ∘ p` at `z` is that of `f` at `p z` composed with the
  invertible `dp_z`, so it vanishes exactly when that of `f` does, and
  `d(f ∘ p)_z (Y z) = df_{p z} (X (p z))`.
* **Morse–Bott charts.** A Morse–Bott chart `φ` of `f ∘ p` at `z`, in which `Y` is linear, gives
  the Morse–Bott chart `L ∘ φ ∘ σ` of `f` at `p z` (`TauCeti.MorseBottChart.descend`), for the
  isomorphism `L = dp_z` between the model spaces of `N` and `M`. It has the same weights, and
  `X` is linear in it, since `σ` carries `X` to `Y`.

The model spaces of `N` and `M` may differ, as for the projection of a torus onto a Klein bottle
whose charts take values in different normed spaces.

## Main declarations

* `TauCeti.IsBottAdaptedPseudoGradient.descend`: adapted pseudo-gradients descend along smooth
  surjective local diffeomorphisms.
-/

public section

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] {p : N → M} {f : M → ℝ}

namespace IsBottAdaptedPseudoGradient

variable {X : (y : M) → TangentSpace 𝓘(ℝ, E) y} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}

/-- **Morse–Bott pseudo-gradients descend along local diffeomorphisms.** Let `p : N → M` be a
smooth surjective local diffeomorphism and `Y` a pseudo-gradient adapted to `f ∘ p` in the
Morse–Bott sense. A vector field `X` on `M` which is `p`-related to `Y`, `dp_z (Y z) = X (p z)`, is
a pseudo-gradient adapted to `f` in the Morse–Bott sense: it is smooth
(`IsLocalDiffeomorph.contMDiff_of_related`), `f` decreases along it away from its critical points,
and the Morse–Bott charts of `f ∘ p` descend to Morse–Bott charts of `f` in which it is linear
(`TauCeti.MorseBottChart.coord_mfderiv_descend`). -/
theorem descend (hY : IsBottAdaptedPseudoGradient (f ∘ p) Y)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ p) (hsurj : Surjective p)
    (hXY : ∀ z, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) p z (Y z) = X (p z)) :
    IsBottAdaptedPseudoGradient f X := by
  refine ⟨hp.contMDiff_of_related hsurj (by simp) hY.contMDiff hXY, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj y
    have hd := (hp z).mvfderiv_comp (by simp) f
    -- `z` is a regular point of `f ∘ p` exactly when `p z` is one of `f`.
    have hz : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) (f ∘ p) z ≠ 0 := by
      rw [ne_eq, ← mem_criticalPoints_iff_mfderiv_eq_zero,
        ← isRegularPoint_iff_notMem_criticalPoints, (hp z).isRegularPoint_comp_iff (by simp),
        isRegularPoint_iff_notMem_criticalPoints, mem_criticalPoints_iff_mfderiv_eq_zero]
      exact hy
    have h := hY.mvfderiv_apply_lt_zero z hz
    rwa [hd, ContinuousLinearMap.comp_apply, hXY] at h
  · obtain ⟨z, rfl⟩ := hsurj y
    have hz : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) (f ∘ p) z = 0 := by
      rw [(hp z).mfderiv_comp (by simp), hy, ContinuousLinearMap.zero_comp]
    obtain ⟨φ, hφ⟩ := hY.exists_morseBottChart z hz
    exact ⟨φ.descend (hp z), fun y' hy' ↦
      MorseBottChart.coord_mfderiv_descend (hp z) φ (fun w _ ↦ hXY w) hφ hy'⟩

end IsBottAdaptedPseudoGradient

end TauCeti
