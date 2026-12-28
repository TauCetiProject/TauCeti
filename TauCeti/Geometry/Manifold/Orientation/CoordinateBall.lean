/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Oriented coordinate balls

Every point of a smooth manifold `M` without boundary modelled on a finite-dimensional real inner
product space `E` is the centre of a coordinate ball, an open embedding `E → M` which is a smooth
local diffeomorphism (`TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph`). When `E` is
nontrivial, the ball can be chosen to preserve any given orientations of `E` and of `M` at
every point (`exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt`): on the
connected space `E`, its orientation is the pullback orientation or its opposite. In the latter
case, precomposing with a reflection of `E` makes the ball preserve orientations everywhere.

Composing with a linear equivalence `ℝⁿ ≃ E` gives the same balls parametrized by Euclidean space
`EuclideanSpace ℝ (Fin n)` with its standard orientation
(`exists_isOpenEmbedding_contMDiff_isOrientationPreservingAt_euclideanSpace`), the form of local
parametrization in which planar computations, such as winding numbers about a point of a surface,
are transported to `M`.

A smooth embedding `E → M` precomposed with a suitable linear isometry of `E` preserves the
given orientations at the origin
(`SmoothEmbedding.exists_linearIsometryEquiv_isOrientationPreservingAt_zero`).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} [Fintype ι]

/-- **Oriented coordinate balls exist.** If `E` is nontrivial, every point `x` of a smooth manifold
without boundary modelled on `E` is the centre `e 0` of an open embedding `e : E → M`, a smooth
local diffeomorphism, which preserves given orientations of `E` and of `M` everywhere. -/
theorem exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt
    (oE : Manifold.Orientation 𝓘(ℝ, E) E ι) (oM : Manifold.Orientation 𝓘(ℝ, E) M ι) (x : M) :
    ∃ e : E → M, e 0 = x ∧ IsOpenEmbedding e ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e ∧
      ∀ v, oE.IsOrientationPreservingAt oM e v := by
  obtain ⟨e, he0, he, de, -⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (F := E) (n := ⊤) x
    Filter.univ_mem
  have hdf : ∀ v, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e v).IsInvertible := de.isInvertible_mfderiv (by simp)
  have hce : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e := de.contMDiff.of_le (by simp)
  rcases oE.eq_or_eq_neg (oM.pullback hce hdf oM.card_eq) with h | h
  · exact ⟨e, he0, he, de, (eq_pullback_iff oM hce hdf oM.card_eq).1 h⟩
  · have hrev : ∀ v, IsOrientationReversingAt oE oM e v := fun v ↦ by
      rw [← isOrientationPreservingAt_neg_left, h, neg_neg]
      exact isOrientationPreservingAt_pullback oM hce hdf oM.card_eq v
    obtain ⟨R, hR⟩ := TauCeti.exists_det_neg (F := E)
    exact ⟨e ∘ R, by simpa using he0, he.comp_linearIsometryEquiv R,
      de.comp_linearIsometryEquiv R,
      fun v ↦ isOrientationPreservingAt_comp_of_det_neg (hrev (R v)) hR⟩

/-- **Oriented coordinate balls parametrized by Euclidean space.** If `E` is nontrivial, every
point `x` of a smooth manifold without boundary modelled on `E`, oriented by `oM`, is the centre
`e 0` of a smooth open embedding `e : ℝⁿ → M` which preserves orientations everywhere, from the
standard orientation of `ℝⁿ = EuclideanSpace ℝ (Fin n)` to `oM`. -/
theorem exists_isOpenEmbedding_contMDiff_isOrientationPreservingAt_euclideanSpace {n : ℕ}
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)) (x : M) :
    ∃ e : EuclideanSpace ℝ (Fin n) → M, e 0 = x ∧ IsOpenEmbedding e ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ e ∧
      ∀ v, (euclideanSpace n).IsOrientationPreservingAt oM e v := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := oM.card_eq
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hcard)
  -- Orient `E` so that `L` preserves orientations: pull the Euclidean orientation back along
  -- `L⁻¹`.
  let Φ := L.symm.toDiffeomorph
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hdΦ (v : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ v).IsInvertible :=
    (Φ.isLocalDiffeomorph v).isInvertible_mfderiv (by simp)
  let oE := (euclideanSpace n).pullback hΦ hdΦ hcard
  have hL (v : EuclideanSpace ℝ (Fin n)) :
      (euclideanSpace n).IsOrientationPreservingAt oE L v := by
    have h := isOrientationPreservingAt_pullback (euclideanSpace n) hΦ hdΦ hcard (Φ.symm v)
    -- `Φ⁻¹` is `L` by definition (`ContinuousLinearEquiv.coe_toDiffeomorph_symm`).
    exact h.diffeomorph_symm (by simp)
  obtain ⟨e, he0, he, de, hpres⟩ :=
    exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt oE oM x
  exact ⟨e ∘ L, by simpa using he0, he.comp L.toHomeomorph.isOpenEmbedding,
    de.contMDiff.comp L.contDiff.contMDiff, fun v ↦ (hpres (L v)).comp (hL v)⟩

end TauCeti.Manifold.Orientation

namespace TauCeti.SmoothEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- Precomposing a smooth embedding with an orthogonal frame makes it preserve the chosen
orientations at the origin. -/
theorem exists_linearIsometryEquiv_isOrientationPreservingAt_zero
    (f : TauCeti.SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) n E M) (hn : 1 ≤ n)
    (oE : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι)
    (oM : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M ι) :
    ∃ R : E ≃ₗᵢ[ℝ] E, oE.IsOrientationPreservingAt oM (f ∘ R) 0 := by
  have hd := (f.isImmersion.of_le hn).isLocalDiffeomorph rfl le_rfl 0
  rcases hd.isOrientationPreservingAt_or_isOrientationReversingAt (by simp) oE oM with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simpa using h⟩
  · obtain ⟨R, hR⟩ := TauCeti.exists_det_neg (F := E)
    refine ⟨R, ?_⟩
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_comp_of_det_neg
      (by simpa using h) hR

end TauCeti.SmoothEmbedding
