/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region

/-!
# Direct maps between DG Morse complexes of sublevels with coefficients on the sublevels

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` with Morse–Smale
adapted pseudo-gradients, and let `W₀` and `W₁` be regions of `M` and `M'` saturated for the
sublevels of `f₀` and `f₁` (`TauCeti.IsSublevelSaturated`): sublevels, or unions of path components
of sublevels. Let `φ : M → M'` be a continuous map which sends `W₀` into `W₁`. This file constructs
the direct map between the DG Morse complexes of the two regions
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex`), whose coefficients are defined on the
regions only.

The continuation configurations along `φ` which start in `W₀` stay in the regions, so a
continuation chain system `T` along `φ` restricts to the critical points in `W₀` and in `W₁`. Its
chains are evaluated into Moore loops through a map `θ : W₁ → Y`
(`TauCeti.IsAdaptedPseudoGradient.regionContinuationEvaluation`), and their push-forwards form a
continuation cocycle from the Barraud–Cornea cocycle of `W₀` for `θ ∘ φ` to that of `W₁` for `θ`
(`TauCeti.IsAdaptedPseudoGradient.regionContinuationCocycle`).

Now let the trajectories in `W₀` be evaluated through a map `θ₀ : W₀ → Y₀`, let `g : Y₀ → Y` be a
based map and let `H` be a homotopy on `W₀` from `g ∘ θ₀` to `θ ∘ φ`. As for closed manifolds
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`), the continuation cocycle of `H`
followed by the continuation cocycle along `φ` gives the **direct map**

`g^* 𝓕 ⊗ ⟨Crit f₀ ∩ W₀⟩ ⟶ 𝓕 ⊗ ⟨Crit f₁ ∩ W₁⟩`

for every DG local system `𝓕` on `(Y, y₀)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplexDirectHom`), natural in `𝓕`. Neither `θ₀`,
`θ` nor `H` has to extend to the manifolds. With `Y₀ = Y` and `g` the identity, this is the form of
the transition maps between the energy sublevels which approximate a free loop space, with
coefficients in one DG local system on the loop space.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionContinuationEvaluation`: the evaluation into Moore loops of the continuation
  configurations between the regions.
* `regionContinuationCocycle`: the continuation cocycle along `φ` between the regions.
* `regionDirectCocycle`, `dgMorseRegionComplexDirectHom`: the direct map between the regions and its
  continuation cocycle.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionContinuationPath_morseContinuationSpaceSourceComp`,
  `regionContinuationPath_morseContinuationSpaceTargetComp`: the Moore paths of the configurations
  between the regions concatenate along the composition maps.
* `dgMorseRegionComplexDirectHom_naturality`: the direct map is natural in the coefficients.
* `quasiIso_dgMorseRegionComplexDirectHom_iff`: it is a quasi-isomorphism exactly when the
  continuation map along `φ` is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v uM

section General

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
  (hφ : MapsTo φ W₀ W₁)

/-! ### The continuation cocycle along a map of saturated regions -/

section Cocycle

variable [Countable ι] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-- **The Moore paths in `W₁` concatenate when a configuration breaks at the source.** -/
theorem regionContinuationPath_morseContinuationSpaceSourceComp
    (x y : criticalPointsIn (E := E) f₀ W₀) (r : criticalPointsIn (E := E') f₁ W₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w)) =
      ((hX₀.regionLevelPath hf₀ hdense₀ hW₀ x y a).map (φ.restrictMapsTo hφ)).trans
        (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ y r w)
        (by rw [MoorePath.target_map, target_regionLevelPath, source_regionContinuationPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationPath, MoorePath.map_map,
    ContinuousMap.subtypeVal_comp_restrictMapsTo]
  simp only [← MoorePath.map_map, map_subtypeVal_regionLevelPath]
  exact hX₀.morseContinuationPath_morseContinuationSpaceSourceComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ x y r a w

/-- **The Moore paths in `W₁` concatenate when a configuration breaks at the target.** -/
theorem regionContinuationPath_morseContinuationSpaceTargetComp
    (p : criticalPointsIn (E := E) f₀ W₀) (y z : criticalPointsIn (E := E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)) =
      (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p y
          w).trans (hX₁.regionLevelPath hf₁ hdense₁ hW₁ y z b)
        (by rw [target_regionContinuationPath, source_regionLevelPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationPath, map_subtypeVal_regionLevelPath]
  exact hX₀.morseContinuationPath_morseContinuationSpaceTargetComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ p y z w b

variable {Y : Type*} [TopologicalSpace Y] {θ : C(W₁, Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPointsIn (E := E) f₀ W₀,
    θ.comp (φ.restrictMapsTo hφ) ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn (E := E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)

/-- **The evaluation into Moore loops of the continuation configurations between saturated
regions**: the Moore path in `W₁` of a configuration along `φ`, mapped by an evaluation map
`θ : W₁ → Y` which sends the critical points of `f₁` in `W₁` and the images under `φ` of those of
`f₀` in `W₀` to `y₀`. -/
def regionContinuationEvaluation (p : criticalPointsIn (E := E) f₀ W₀)
    (r : criticalPointsIn (E := E') f₁ W₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun w := ⟨(hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p
      r w).map θ,
    by rw [MoorePath.source_map, source_regionContinuationPath, ← ContinuousMap.comp_apply, hθφ],
    by rw [MoorePath.target_map, target_regionContinuationPath, hθ]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ p r).continuous

/-- The Moore loop of a configuration is its Moore path in `W₁` mapped by `θ`. -/
@[simp]
theorem toMoorePath_regionContinuationEvaluation (p : criticalPointsIn (E := E) f₀ W₀)
    (r : criticalPointsIn (E := E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationEvaluation φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
        p r w).toMoorePath =
      (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
        w).map θ :=
  (rfl)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ} {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The continuation cocycle along a map of saturated regions**, for a map `φ` sending `W₀` into
`W₁` and an evaluation map `θ` defined on `W₁` only: the push-forwards of the chains of a
continuation chain system `T` along `φ` between critical points in the regions, from the
Barraud–Cornea cocycle of `W₀` for `θ ∘ φ` to that of `W₁` for `θ`. -/
def regionContinuationCocycle :
    ContinuationCocycle
      (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ (θ := θ.comp (φ.restrictMapsTo hφ))
        hθφ S₀)
      (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ S₁) :=
  (T.restrict (criticalPointsIn f₀ W₀) (criticalPointsIn f₁ W₁)
    (hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀)
    (hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁)
    (hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁)).continuationCocycle
    (hX₀.regionContinuationEvaluation φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ)
    (mooreLoopEvaluation_mul _ _ _
      (hX₀.regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
    (mooreLoopEvaluation_mul _ _ _
      (hX₁.regionLevelPath_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hW₁ hc₁))
    (fun x y r a w ↦ MooreLoopSpace.ext <| by
      rw [MooreLoopSpace.toMoorePath_mul]
      simp only [toMoorePath_regionContinuationEvaluation, toMoorePath_mooreLoopEvaluation,
        regionContinuationPath_morseContinuationSpaceSourceComp, MoorePath.map_trans,
        MoorePath.map_map])
    (fun p y z w b ↦ MooreLoopSpace.ext <| by
      rw [MooreLoopSpace.toMoorePath_mul]
      simp only [toMoorePath_regionContinuationEvaluation, toMoorePath_mooreLoopEvaluation,
        regionContinuationPath_morseContinuationSpaceTargetComp, MoorePath.map_trans])

/-- The entries of the continuation cocycle along a map of saturated regions are the push-forwards
of the chains of the continuation chain system. -/
@[simp]
theorem regionContinuationCocycle_ν (p : criticalPointsIn (E := E) f₀ W₀)
    (r : criticalPointsIn (E := E') f₁ W₁) :
    (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
        T).ν p r =
      cubicalChainSumMap R (hX₀.regionContinuationEvaluation φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁
        hdense₀ hdense₁ hθφ hθ p r) (T.chain p r) := by
  rw [regionContinuationCocycle, ContinuationChainSystem.continuationCocycle_ν,
    ContinuationChainSystem.restrict_chain]

/-! ### The continuation cocycle of the direct map -/

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(W₀, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPointsIn (E := E) f₀ W₀, θ₀ ⟨x, x.property⟩ = x₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp (φ.restrictMapsTo hφ)))
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  (Tm : (hX₀.regionChainSystem hf₀ hdense₀ hW₀ hc₀ S₀).MarkedHomotopy
    (hX₀.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))

/-- **The continuation cocycle of the direct map between saturated regions**: the continuation
cocycle of the homotopy `H` on `W₀` from `g ∘ θ₀` to `θ ∘ φ`, followed by the continuation cocycle
along `φ`. -/
def regionDirectCocycle :
    ContinuationCocycle
      (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ (θ := g.comp θ₀)
        (fun x ↦ by rw [ContinuousMap.comp_apply, hθ₀, hg]) S₀)
      (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ S₁) :=
  (hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀ _ hθφ H Tm).comp (loopChain_isDGAlgebra Y y₀ R)
    (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T)

/-- The continuation cocycle of the direct map between saturated regions is the composite of the
continuation cocycle of the homotopy of evaluation maps with the continuation cocycle along `φ`. -/
theorem regionDirectCocycle_def :
    hX₀.regionDirectCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
        T hθ₀ g hg H Tm =
      (hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀
          (fun x ↦ by rw [ContinuousMap.comp_apply, hθ₀, hg]) hθφ H Tm).comp
        (loopChain_isDGAlgebra Y y₀ R)
        (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
          hθφ hθ T) :=
  (rfl)

/-- The entries of the continuation cocycle of the direct map between saturated regions are the
matrix products of the entries of the continuation cocycle of the homotopy of evaluation maps and
of the continuation cocycle along `φ`. -/
@[simp]
theorem regionDirectCocycle_ν (x : criticalPointsIn (E := E) f₀ W₀)
    (z : criticalPointsIn (E := E') f₁ W₁) :
    (hX₀.regionDirectCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
        T hθ₀ g hg H Tm).ν x z =
      ∑ y, (hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀
          (fun x ↦ by rw [ContinuousMap.comp_apply, hθ₀, hg]) hθφ H Tm).ν x y *
        (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
          hθφ hθ T).ν y z := by
  rw [regionDirectCocycle_def, ContinuationCocycle.comp_ν_apply]

end Cocycle

end IsAdaptedPseudoGradient

end General

/-! ### The direct map -/

section DirectMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (hφ : MapsTo φ W₀ W₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(W₀, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPointsIn (E := E) f₀ W₀, θ₀ ⟨x, x.property⟩ = x₀)
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]

section Hom

variable {Y : Type*} [TopologicalSpace Y] {θ : C(W₁, Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPointsIn (E := E) f₀ W₀,
    θ.comp (φ.restrictMapsTo hφ) ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn (E := E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp (φ.restrictMapsTo hφ)))
  {R : Type*} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : (hX₀.regionChainSystem hf₀ hdense₀ hW₀ hc₀ S₀).MarkedHomotopy
    (hX₀.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The direct map of DG Morse complexes between saturated regions.** Let `φ : M → M'` send `W₀`
into `W₁`, let `θ₀ : W₀ → Y₀` and `θ : W₁ → Y` be evaluation maps defined on the regions only, and
let `H` be a homotopy on `W₀` from `g ∘ θ₀` to `θ ∘ φ`, for a based map `g : Y₀ → Y`. A continuation
chain system `T` along `φ` then gives a morphism from the DG Morse complex of `W₀` with coefficients
in the pullback `g^* 𝓕` to the DG Morse complex of `W₁` with coefficients in `𝓕`. -/
def dgMorseRegionComplexDirectHom (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseRegionComplex hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseRegionComplex hf₁ hdense₁ hW₁ hc₁ hθ S₁ 𝓕 :=
  (hX₀.regionDirectCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T hθ₀ g
    hg H Tm).directHom (loopChainMap R g hg)
      (hX₀.map_loopChainMap_regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀ g hg _) 𝓕

/-- The direct map between saturated regions is the direct map of twisted complexes
(`TauCeti.ContinuationCocycle.directHom`) of `regionDirectCocycle`. -/
theorem dgMorseRegionComplexDirectHom_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseRegionComplexDirectHom φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T 𝓕 =
      (hX₀.regionDirectCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
        hθ₀ g hg H Tm).directHom (loopChainMap R g hg)
          (hX₀.map_loopChainMap_regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀ g hg _) 𝓕 :=
  (rfl)

/-- **The direct map between saturated regions is natural in the coefficients.** -/
@[reassoc]
theorem dgMorseRegionComplexDirectHom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseRegionComplexFunctor hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀).map
          ((DGLocalSystem.pullback R g hg).map ψ) ≫
        hX₀.dgMorseRegionComplexDirectHom φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T 𝓖 =
      hX₀.dgMorseRegionComplexDirectHom φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T 𝓕 ≫
        (hX₁.dgMorseRegionComplexFunctor hf₁ hdense₁ hW₁ hc₁ hθ S₁).map ψ := by
  rw [dgMorseRegionComplexFunctor_map, dgMorseRegionComplexFunctor_map,
    dgMorseRegionComplexDirectHom_def, dgMorseRegionComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the restriction of scalars along `loopChainMap`.
  exact ContinuationCocycle.directHom_naturality _ _ _ ψ

end Hom

section QuasiIso

variable {Y : Type v} [TopologicalSpace Y] {θ : C(W₁, Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPointsIn (E := E) f₀ W₀,
    θ.comp (φ.restrictMapsTo hφ) ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn (E := E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp (φ.restrictMapsTo hφ)))
  {R : Type v} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : (hX₀.regionChainSystem hf₀ hdense₀ hW₀ hc₀ S₀).MarkedHomotopy
    (hX₀.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The direct map between saturated regions is a quasi-isomorphism exactly when the continuation
map along `φ` is**: the change of evaluation map along the homotopy `H` is a quasi-isomorphism. -/
theorem quasiIso_dgMorseRegionComplexDirectHom_iff (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    QuasiIso (hX₀.dgMorseRegionComplexDirectHom φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕) ↔
      QuasiIso ((hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
        hdense₁ hθφ hθ T).continuationHom 𝓕.isDGRightModule) := by
  have hgθ (x : criticalPointsIn (E := E) f₀ W₀) : g.comp θ₀ ⟨x, x.property⟩ = y₀ := by
    rw [ContinuousMap.comp_apply, hθ₀, hg]
  have : QuasiIso ((hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀ hgθ hθφ H Tm).continuationHom
      𝓕.isDGRightModule) := by
    rw [← dgMorseRegionComplexCollapseHom_def]
    exact hX₀.quasiIso_dgMorseRegionComplexCollapseHom hf₀ hdense₀ hW₀ hc₀ hgθ hθφ H Tm h₀ 𝓕
  rw [dgMorseRegionComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the restriction of scalars along `loopChainMap`.
  refine (ContinuationCocycle.quasiIso_directHom_iff _ _ _ 𝓕).trans ?_
  rw [regionDirectCocycle_def, ContinuationCocycle.continuationHom_comp]
  exact quasiIso_iff_comp_left _ _

end QuasiIso

end IsAdaptedPseudoGradient

end DirectMap

end TauCeti
