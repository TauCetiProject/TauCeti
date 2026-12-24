/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Pseudo-gradient flows under diffeomorphisms

Let `σ : M → M'` be a diffeomorphism between compact boundaryless manifolds, and `X`, `X'`
pseudo-gradients adapted to functions `f` on `M` and `f'` on `M'` which `σ` intertwines:
`dσ (X y) = X' (σ y)`. The image under `σ` of an orbit of `X` is an integral curve of `X'`, so `σ`
conjugates the flows, `Φ'_t ∘ σ = σ ∘ Φ_t`, and carries the stable and unstable manifolds of `X`
to those of `X'`. In the pullback of a Morse chart along `σ`, the linear flow is that of the chart.

Every pseudo-gradient `X'` adapted to `f'` arises this way: its pullback
`σ^* X' = (dσ)⁻¹ ∘ X' ∘ σ` (Mathlib's `VectorField.mpullback`) is a pseudo-gradient adapted to
`f' ∘ σ`, which `σ` intertwines with `X'` (`Diffeomorph.mfderiv_apply_mpullback`), so the
results below apply to it. This is how a continuation carries the pseudo-gradient
of one end of a slab back to the other end through the transition diffeomorphism of the slab.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.preimage_flowDiffeomorph_unstableSet`,
  `TauCeti.IsAdaptedPseudoGradient.preimage_flowDiffeomorph_stableSet`: the time maps of the flow
  preserve the unstable and stable manifolds.
* `TauCeti.IsAdaptedPseudoGradient.mpullback`: the pullback of an adapted pseudo-gradient along a
  diffeomorphism is adapted to the pulled-back function.
* `TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_criticalPointsEquivOfComp`: the bijection of
  critical points preserves Morse indices.
* `TauCeti.IsAdaptedPseudoGradient.flow_apply_diffeomorph`,
  `TauCeti.IsAdaptedPseudoGradient.flow_apply_diffeomorph_eq_apply_iff`: the diffeomorphism
  conjugates the flows.
* `TauCeti.IsAdaptedPseudoGradient.preimage_unstableSet_diffeomorph`,
  `TauCeti.IsAdaptedPseudoGradient.preimage_stableSet_diffeomorph`,
  `TauCeti.IsAdaptedPseudoGradient.apply_mem_unstableSet_inter_stableSet_diffeomorph_iff`: it
  carries unstable and stable manifolds to those of `X'`.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
  {f : M → ℝ} {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'}
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ M']

omit [IsManifold 𝓘(ℝ, E) ∞ M'] in
/-- The linear flow of the pullback is the linear flow of `φ`. -/
@[simp]
theorem MorseChart.pullback_linearFlow (hf : f' ∘ σ = f) {x : M} (φ : MorseChart E f' (σ x)) :
    (φ.pullback hf).linearFlow = φ.linearFlow := by
  ext t z i
  simp

namespace IsAdaptedPseudoGradient

/-- **Pulling back an adapted pseudo-gradient along a diffeomorphism.** If `X'` is a
pseudo-gradient adapted to `f'` and `σ : M → M'` is a diffeomorphism, then the pullback
`σ^* X' = (dσ)⁻¹ ∘ X' ∘ σ` is a pseudo-gradient adapted to `f' ∘ σ`. It is smooth as the pullback
of a smooth field by a smooth map with invertible differential, `f' ∘ σ` decreases along it since
`d (f' ∘ σ) (σ^* X') = df' (X' ∘ σ)`, and a Morse chart in which `X'` is linear pulls back to one
in which `σ^* X'` is linear. -/
theorem mpullback [CompleteSpace E] (hX' : IsAdaptedPseudoGradient f' X')
    (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M') :
    IsAdaptedPseudoGradient (f' ∘ σ) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) σ X') where
  contMDiff := hX'.contMDiff.mpullback_vectorField σ.contMDiff
    (fun _ ↦ σ.isInvertible_mfderiv (by simp)) le_rfl
  mvfderiv_apply_lt_zero x hx := by
    rw [(σ.isLocalDiffeomorph x).mvfderiv_comp (by simp), ContinuousLinearMap.comp_apply,
      σ.mfderiv_apply_mpullback (by simp)]
    refine hX'.mvfderiv_apply_lt_zero (σ x) fun h ↦ hx ?_
    rw [(σ.isLocalDiffeomorph x).mfderiv_comp (by simp), h, ContinuousLinearMap.zero_comp]
  exists_morseChart x hx := by
    -- `σ x` is a critical point of `f'`, since `dσ` is surjective.
    have hx' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f' (σ x) = 0 := by
      rw [(σ.isLocalDiffeomorph x).mfderiv_comp (by simp)] at hx
      exact ContinuousLinearMap.ext fun v ↦ by
        obtain ⟨w, rfl⟩ := (σ.isInvertible_mfderiv (x := x) (by simp)).surjective v
        exact congr($hx w)
    obtain ⟨φ, hφ⟩ := hX'.exists_morseChart (σ x) hx'
    exact ⟨φ.pullback rfl, MorseChart.coord_mfderiv_pullback rfl
      (σ.mfderiv_apply_mpullback (by simp) X') hφ⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **The bijection of critical points preserves Morse indices** for a function with an adapted
pseudo-gradient: if `f' ∘ σ = f`, the Morse index of `f'` at the critical point matched with a
critical point `x` of `f` is the Morse index of `f` at `x`. The Morse charts of `X'` supply the
regularity of `f'` that `TauCeti.manifoldMorseIndex_criticalPointsEquivOfComp` asks for. -/
theorem manifoldMorseIndex_criticalPointsEquivOfComp (hX' : IsAdaptedPseudoGradient f' X')
    (hf : f' ∘ σ = f) (x : criticalPoints 𝓘(ℝ, E) f) :
    manifoldMorseIndex 𝓘(ℝ, E) f' (criticalPointsEquivOfComp hf x) =
      manifoldMorseIndex 𝓘(ℝ, E) f x :=
  TauCeti.manifoldMorseIndex_criticalPointsEquivOfComp hf x
    ((hX'.contMDiffAt_of_mfderiv_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1
      (criticalPointsEquivOfComp hf x).property)).of_le (by simp))

section Flow

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] (hX : IsAdaptedPseudoGradient f X)

/-- The time-`t` diffeomorphism of the flow preserves the unstable sets. -/
@[simp]
theorem preimage_flowDiffeomorph_unstableSet (t : ℝ) (a : M) :
    hX.flowDiffeomorph t ⁻¹' hX.flow.unstableSet a = hX.flow.unstableSet a := by
  ext z
  rw [mem_preimage, flowDiffeomorph_apply, Flow.apply_mem_unstableSet_iff]

/-- The time-`t` diffeomorphism of the flow preserves the stable sets. -/
@[simp]
theorem preimage_flowDiffeomorph_stableSet (t : ℝ) (b : M) :
    hX.flowDiffeomorph t ⁻¹' hX.flow.stableSet b = hX.flow.stableSet b := by
  ext z
  rw [mem_preimage, flowDiffeomorph_apply, Flow.apply_mem_stableSet_iff]

end Flow

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M']
  (hX : IsAdaptedPseudoGradient f X) (hX' : IsAdaptedPseudoGradient f' X')
  (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y))

include hσX

/-- **A diffeomorphism intertwining two pseudo-gradients conjugates their flows**:
`Φ'_t (σ y) = σ (Φ_t y)`. This is `Diffeomorph.apply_flowOf` for the global flows. -/
theorem flow_apply_diffeomorph (t : ℝ) (y : M) : hX'.flow t (σ y) = σ (hX.flow t y) := by
  rw [hX.flow_apply, hX'.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact (σ.apply_flowOf (by simp) (hX'.contMDiff.of_le (by simp)) hσX t y).symm

/-- **A diffeomorphism intertwining two pseudo-gradients conjugates their flows**, read at a
pair of points: `Φ'_t (σ y) = σ z` exactly when `Φ_t y = z`. -/
theorem flow_apply_diffeomorph_eq_apply_iff (t : ℝ) (y z : M) :
    hX'.flow t (σ y) = σ z ↔ hX.flow t y = z := by
  rw [flow_apply_diffeomorph hX hX' hσX]
  exact σ.injective.eq_iff

/-- **`σ` carries unstable manifolds to unstable manifolds**: `W^u(p) = σ⁻¹ (W'^u(σ p))`. -/
theorem preimage_unstableSet_diffeomorph (p : M) :
    σ ⁻¹' hX'.flow.unstableSet (σ p) = hX.flow.unstableSet p := by
  ext y
  exact σ.toHomeomorph.isInducing.map_mem_unstableSet_iff fun t z ↦
    (flow_apply_diffeomorph hX hX' hσX t z).symm

/-- **`σ` carries stable manifolds to stable manifolds**: `W^s(q) = σ⁻¹ (W'^s(σ q))`. -/
theorem preimage_stableSet_diffeomorph (q : M) :
    σ ⁻¹' hX'.flow.stableSet (σ q) = hX.flow.stableSet q := by
  ext y
  exact σ.toHomeomorph.isInducing.map_mem_stableSet_iff fun t z ↦
    (flow_apply_diffeomorph hX hX' hσX t z).symm

/-- **`σ` carries connecting orbits to connecting orbits**: `σ y` lies on an orbit of `X'` from
`σ p` to `σ q` exactly when `y` lies on an orbit of `X` from `p` to `q`. -/
theorem apply_mem_unstableSet_inter_stableSet_diffeomorph_iff (y p q : M) :
    σ y ∈ hX'.flow.unstableSet (σ p) ∩ hX'.flow.stableSet (σ q) ↔
      y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q := by
  rw [← preimage_unstableSet_diffeomorph hX hX' hσX, ← preimage_stableSet_diffeomorph hX hX' hσX,
    ← preimage_inter, mem_preimage]

end IsAdaptedPseudoGradient

end TauCeti
