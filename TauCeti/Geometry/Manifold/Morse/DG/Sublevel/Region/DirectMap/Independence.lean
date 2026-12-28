/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.MarkedEvaluation.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Geometry.Manifold.Morse.Stable.SublevelRegion.ContinuationPath
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# Independence of the direct map between saturated regions from the choices

Let `φ : M → M'` be a Morse–Smale map of class `C¹` between closed manifolds with Morse functions
`f₀` and `f₁` and Morse–Smale pseudo-gradients, sending a region `W₀` saturated for the sublevels of
`f₀` into a region `W₁` saturated for those of `f₁`. Let `θ₀ : W₀ → Y` and `θ : W₁ → Y` be
evaluation maps, and let `H` be a homotopy from `θ₀` to `θ ∘ φ` on `W₀`. The direct map between the
DG Morse complexes of the regions is the change of evaluation map along `H`
(`TauCeti.IsAdaptedPseudoGradient.regionCollapseCocycle`), which is built from a marked homotopy,
followed by the continuation map along `φ`
(`TauCeti.IsAdaptedPseudoGradient.regionContinuationCocycle`), which is built from a continuation
chain system. This file shows that the composite does not depend on these two choices, nor on `H` up
to homotopy relative to its ends: any two such composites are related by a parametrized cocycle
(`nonempty_parametrizedCocycle_regionCollapseCocycle_comp`, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`).
The coefficient ring is arbitrary; the two continuation chain systems have to represent the same
classes of the continuation spaces relative to their boundaries.

The abstract result is `TauCeti.nonempty_parametrizedCocycle_mooreHomotopyCocycle_comp`, applied to
the continuation spaces between critical points in the regions, whose configurations are cut into
their two halves (`TauCeti.IsAdaptedPseudoGradient.regionContinuationPath_eq_trans`). Its
topological hypothesis is that the maps `H_n(N(x, y)) → H_n(N(x, y), ∂N(x, y))` are injective for
`n = ind x - ind y`. It holds in every index difference, since the boundary is a manifold of
dimension `n - 1` (`injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary`, in the same
namespace).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary`: the injectivity condition of
  homotopy uniqueness for the continuation spaces.
* `nonempty_parametrizedCocycle_regionCollapseCocycle_comp`: the composite cocycles of two marked
  homotopies, two representing continuation chain systems and two homotopic homotopies of evaluation
  maps are related by a parametrized cocycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type v} [Countable ι]

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}

/-- **The continuation spaces satisfy the injectivity condition of homotopy uniqueness**, in every
index difference: for `n = ind x - ind y`, the map `H_n(N(x, y)) → H_n(N(x, y), ∂N(x, y))` of
normalized cubical homology is injective, with coefficients in any ring. By the long exact sequence
of the pair its kernel comes from `H_n(∂N(x, y))`, which vanishes because the boundary is empty when
`ind x ≤ ind y`, and a manifold of dimension `n - 1` otherwise. -/
theorem IsMorseSmaleMap.injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (k : Type (max u v)) [Ring k] {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) :
    Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).map))
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat).hom := by
  refine TopPair.injective_homologyMap_cokernel_π_of_isZero k _ _ ?_
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f₀ x) (manifoldMorseIndex 𝓘(ℝ, E') f₁ y)
    with hxy | hxy
  · -- A broken configuration lowers the index.
    have : IsEmpty (TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).snd :=
      Set.isEmpty_coe_sort.2 (h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hxy)
    exact isZero_normalizedCubicalChainComplex_homology_of_isEmpty (R := k) _ _
  · -- Otherwise the boundary is a manifold of dimension `ind x - ind y - 1`.
    obtain ⟨_⟩ := h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁
      hdense₀ hdense₁ (d := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1)
      fun _ ↦ by omega
    have : IsZero (((normalizedCubicalChainComplex k).obj
        (TopCat.of (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y))).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat) :=
      isZero_normalizedCubicalChainComplex_homology_of_lt k
        (n := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1)
        finrank_euclideanSpace_fin (by omega)
    -- The subspace of the pair is the boundary itself, with the subspace topology: the `snd` of
    -- `TopPair.ofSubset` is `TopCat.of` of the subset, by unfolding the abbreviation.
    exact this

variable {W₀ : Set M} {W₁ : Set M'} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (hφ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) (hW₀ : IsSublevelSaturated f₀ W₀)
  (hW₁ : IsSublevelSaturated f₁ W₁) (hφ : MapsTo φ W₀ W₁) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (hθφ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀,
    θ.comp (φ.mapsToRestrict hφ) ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {k : Type (max u v)} [CommRing k]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}
  {ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {T T' : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν)
  (hT' : T'.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν)
  (Tm Tm' : TwistingChainSystem.MarkedHomotopy.{u, u, max u v, max u v}
    (S := hX₀.regionChainSystem hf₀ hdense₀ hW₀ hc₀ S₀)
    (hX₀.length_regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
  {H H' : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ))}
  (F : H.Homotopic H')

include h hφ' hT hT' F in
/-- **The direct map between saturated regions does not depend on the chain-level choices, and
depends on the homotopy of evaluation maps only up to homotopy.** Let `φ` be a Morse–Smale map of
class `C¹` sending `W₀` into `W₁`, let `T` and `T'` be continuation chain systems along `φ`
representing the same classes of the continuation spaces relative to their boundaries, let `Tm` and
`Tm'` be marked homotopies of the chain system of `W₀`, and let `H` and `H'` be homotopies from `θ₀`
to `θ ∘ φ` which are homotopic relative to their ends. Then the continuation cocycle of `H` and `Tm`
followed by that of `T`, and the continuation cocycle of `H'` and `Tm'` followed by that of `T'`,
are related by a parametrized cocycle, over any commutative ring. -/
theorem IsMorseSmaleMap.nonempty_parametrizedCocycle_regionCollapseCocycle_comp :
    Nonempty (ParametrizedCocycle
      ((hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ hθφ H Tm).comp
        (loopChain_isDGAlgebra Y y₀ k)
        (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
          hθφ hθ T))
      ((hX₀.regionCollapseCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ hθφ H' Tm').comp
        (loopChain_isDGAlgebra Y y₀ k)
        (hX₀.regionContinuationCocycle φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
          hθφ hθ T'))) := by
  have hs₀ := hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀
  have hs₁ := hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁
  have hs := hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀
    hc₁ hdense₀ hdense₁
  rw [regionCollapseCocycle_def, regionCollapseCocycle_def]
  -- The configurations between critical points in the regions, cut into their two halves.
  exact nonempty_parametrizedCocycle_mooreHomotopyCocycle_comp
    (N := fun (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (S' := hX₁.regionChainSystem hf₁ hdense₁ hW₁ hc₁ S₁)
    (p := fun x y ↦ hX₀.regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ x y)
    (b := fun x y ↦ (⟨MoorePath.map θ, MoorePath.continuous_map θ⟩ : C(_, _)).comp
      (hX₀.regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ x y))
    (r := hX₀.regionContinuationEvaluation φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
      hθφ hθ)
    (hX₀.source_regionLevelPath hf₀ hdense₀ hW₀) (hX₀.target_regionLevelPath hf₀ hdense₀ hW₀)
    (hX₀.regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀) hθ₀ hθφ
    (hT.restrict _ _ hs₀ hs₁ hs) (hT'.restrict _ _ hs₀ hs₁ hs) Tm Tm' F
    (fun x y ↦ hX₀.source_regionContinuationSourcePath φ hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ x y)
    (fun x y n ↦ by
      simpa using congrArg θ (hX₀.source_regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀
        hc₀ hc₁ hdense₀ hdense₁ x y n).symm)
    (fun x y n ↦ by
      simpa using (congrArg θ (hX₀.target_regionContinuationTargetPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁
        hf₀ hc₀ hc₁ hdense₀ hdense₁ x y n)).trans (hθ y))
    (fun x y n ↦ by
      simp only [toMoorePath_regionContinuationEvaluation, regionContinuationPath_eq_trans,
        MoorePath.map_trans, MoorePath.map_map]
      rfl)
    (fun x z y u v ↦ regionContinuationSourcePath_morseContinuationSpaceSourceComp ..)
    (fun x z y u v ↦ congrArg (MoorePath.map θ)
      (regionContinuationTargetPath_morseContinuationSpaceSourceComp ..))
    (fun x z y u v ↦ regionContinuationSourcePath_morseContinuationSpaceTargetComp ..)
    (fun x z y u v ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        regionContinuationTargetPath_morseContinuationSpaceTargetComp, MoorePath.map_trans,
        toMoorePath_mooreLoopEvaluation])
    (fun x w z y ↦ hX₀.morseContinuationSpaceSourceComp_assoc φ hX₁ hf₁ hc₀ x w z y)
    (fun x w z y ↦ hX₀.morseContinuationSpaceTargetComp_sourceComp φ hX₁ hf₁ hc₀ hc₁ x w z y)
    (fun x w z y ↦ hX₀.morseContinuationSpaceTargetComp_assoc φ hX₁ hf₁ hc₁ x w z y)
    (fun x z y w ↦ morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀
      (hdense₀ x z) w)
    (fun x z y w ↦ morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁
      (hdense₁ z y) w)
    (fun x y _ ↦ h.injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ'
      hc₀ hc₁ k (hdense₀ x) fun w ↦ hdense₁ w y)
    (mooreLoopEvaluation_mul (hX₁.source_regionLevelPath hf₁ hdense₁ hW₁) _ hθ
      (hX₁.regionLevelPath_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hW₁ hc₁)) rfl
    (fun x y ↦ by rw [regionContinuationCocycle_ν, ContinuationChainSystem.restrict_chain])
    (fun x y ↦ by rw [regionContinuationCocycle_ν, ContinuationChainSystem.restrict_chain])

end IsAdaptedPseudoGradient

end TauCeti
