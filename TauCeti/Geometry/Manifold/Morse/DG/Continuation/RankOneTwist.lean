/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.RankOneTwist

/-!
# Twisting continuation maps of DG Morse complexes by a local system of rank one

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` with
Morse–Smale adapted pseudo-gradients, `φ : M → M'` a continuous map and `θ : M' → Y` a map sending
the critical points of `f₁`, and the images under `φ` of those of `f₀`, to `y₀`. Let `T` be a
continuation chain system on the continuation spaces along `φ`, from a chain system `S₀` on the
trajectory spaces of `f₀` to one `S₁` on those of `f₁`.

A rank-one local system `L` on `(Y, y₀)` has a holonomy along every broken continuation trajectory,
through its Moore loop (`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation`). The holonomy
is locally constant, and multiplicative when a continuation trajectory breaks at the source or at
the target. So scaling the cubes of `T` by the holonomy at their origins gives a continuation chain
system from the twist of `S₀` by `L` to the twist of `S₁` by `L`
(`TauCeti.IsAdaptedPseudoGradient.continuationRankOneTwist`).

The isomorphisms `C(S; 𝓕 ⊗ L) ≅ C(S twisted by L; 𝓕)` which move a twist from the coefficients to
the chain system (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`) carry the continuation
map of `T` with coefficients in `𝓕 ⊗ L` to that of the twist of `T` with coefficients in `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.continuationRankOneTwist`: the twist of a continuation chain
  system on the continuation spaces by a rank-one local system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `zeroEquiv_continuationRankOneTwist_chain`: the `0`-chains of the twist, the counts of rigid
  continuation trajectories weighted by their holonomy.
* `morseContinuationCocycle_continuationRankOneTwist_ν`: the entries of the continuation cocycle of
  the twist are the twists by `L` of those of the continuation cocycle.
* `dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom`,
  `dgMorseComplexTensorIso_inv_comp_dgMorseComplexContinuationHom`: the identifications of the
  twisted coefficients with the twisted chain systems commute with the continuation maps.
* `quasiIso_dgMorseComplexContinuationHom_continuationRankOneTwist_iff`: the twisted continuation
  map with coefficients in `𝓕` is a quasi-isomorphism exactly when the continuation map with
  coefficients in `𝓕 ⊗ L` is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.3.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The twisted continuation chain system -/

section ChainSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (L : RankOneLocalSystem Y y₀ R)
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The twist of a continuation chain system by a rank-one local system** `L` on `(Y, y₀)`: every
cube of continuation trajectories along `φ` is scaled by the holonomy of `L` along the trajectory at
its origin, the unit by which `L` acts on the Moore loop of that trajectory
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation`). It runs from the twist of `S₀` by
`L`, read through `θ ∘ φ`, to the twist of `S₁` by `L`, read through `θ`. -/
noncomputable def continuationRankOneTwist :
    ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z)
      (hX₀.rankOneTwist (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ L S₀)
      (hX₁.rankOneTwist hf₁ hdense₁ hθ₁ hc₁ L S₁) :=
  T.twist (hX₀.rankOneTwist_chain (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ L S₀)
    (hX₁.rankOneTwist_chain hf₁ hdense₁ hθ₁ hc₁ L S₁)
    (fun x y ↦ L.character ∘
      hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x y)
    (fun _ _ _ _ h ↦ L.character_eq_of_joined (h.map (ContinuousMap.continuous _)))
    (fun x z y a b ↦ (congrArg L.character
      (hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ) (fun _ ↦ rfl) x z y a b)).trans (map_mul _ _ _))
    (fun x z y a b ↦ (congrArg L.character
      (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ₁ x z y a b)).trans (map_mul _ _ _))

/-- The chains of the twist of `T` by `L` are the twists of the chains of `T` by the holonomy of
`L`. -/
@[simp]
theorem continuationRankOneTwist_chain (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L T).chain
        x y =
      cubicalChainSumTwist (L.character ∘
        hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x y)
          (T.chain x y) :=
  ContinuationChainSystem.twist_chain ..

/-- **The `0`-chains of the twist of a continuation chain system by `L`**: the coefficient of a
continuation trajectory `u` is multiplied by the holonomy of `L` along `u`. -/
theorem zeroEquiv_continuationRankOneTwist_chain (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y) :
    NormalizedCubicalChain.zeroEquiv _ R ((hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ₁ L T).chain x y 0) u =
      (L.ρ (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x y
          u) : R) * NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) u :=
  (T.zeroEquiv_twist_chain _ _ _ _ _ _ x y u).trans (by
    rw [Function.comp_apply, RankOneLocalSystem.character_apply])

/-- **The continuation cocycle of the twist of a continuation chain system by `L`**: its entries are
the images of those of the continuation cocycle under the automorphism `Φ^L` of the chains on the
Moore loops. -/
theorem morseContinuationCocycle_continuationRankOneTwist_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ)
        (fun _ ↦ rfl) (hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθ₁ L T)).ν x y =
      L.twist ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        (θ.comp φ) (fun _ ↦ rfl) T).ν x y) := by
  -- The multiplicativity of the evaluations into Moore loops, which define both cocycles.
  have hq := hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp (θ := θ.comp φ)
    hf₀ hdense₀ hθ₀ hc₀
  have hq' := hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁
    hc₁
  have hκ := hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ) (fun _ ↦ rfl)
  have hκ' := hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
  rw [morseContinuationCocycle_ν, morseContinuationCocycle_ν, RankOneLocalSystem.twist_def,
    ← T.continuationCocycle_ν hq hq' hκ hκ',
    ← ContinuationChainSystem.continuationCocycle_ν _ hq hq' hκ hκ']
  exact T.continuationCocycle_twist_ν _ _ L.character L.character_eq_of_joined _ _ hq hq' hκ hκ' x y

end ChainSystem

/-! ### Continuation maps with coefficients in `𝓕 ⊗ L` -/

section Complex

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (L : RankOneLocalSystem Y y₀ R)
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem.{uM} Y y₀ R)

/-- **Continuation maps commute with moving a twist from the coefficients to the chain systems**:
through the isomorphisms `dgMorseComplexTensorIso`, the continuation map of `T` with coefficients in
`𝓕 ⊗ L` is the continuation map of the twist of `T` by `L` with coefficients in `𝓕`. -/
@[reassoc]
theorem dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom :
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
          (L.tensor.obj 𝓕) ≫
        (hX₁.dgMorseComplexTensorIso hf₁ hdense₁ hθ₁ hc₁ S₁ L 𝓕).hom =
      (hX₀.dgMorseComplexTensorIso (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ L 𝓕).hom ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          (hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L T)
            𝓕 := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def,
    dgMorseComplexTensorIso_def, dgMorseComplexTensorIso_def]
  exact ContinuationCocycle.continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom L.twist _ _
    (hX₀.barraudCorneaCocycle_rankOneTwist (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ L S₀).symm
    (hX₁.barraudCorneaCocycle_rankOneTwist hf₁ hdense₁ hθ₁ hc₁ L S₁).symm
    (hX₀.morseContinuationCocycle_continuationRankOneTwist_ν φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ₁ L T) 𝓕

/-- The form of `dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom` for the
inverses. -/
@[reassoc]
theorem dgMorseComplexTensorIso_inv_comp_dgMorseComplexContinuationHom :
    (hX₀.dgMorseComplexTensorIso (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ L 𝓕).inv ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
          (L.tensor.obj 𝓕) =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          (hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L T)
            𝓕 ≫
        (hX₁.dgMorseComplexTensorIso hf₁ hdense₁ hθ₁ hc₁ S₁ L 𝓕).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom]

/-- **The twisted continuation map with coefficients in `𝓕` is a quasi-isomorphism exactly when the
continuation map with coefficients in `𝓕 ⊗ L` is.** -/
theorem quasiIso_dgMorseComplexContinuationHom_continuationRankOneTwist_iff :
    QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        (hX₀.continuationRankOneTwist φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L T) 𝓕) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθ₁ T (L.tensor.obj 𝓕)) := by
  rw [← quasiIso_iff_comp_left
      (hX₀.dgMorseComplexTensorIso (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ L 𝓕).hom,
    ← dgMorseComplexContinuationHom_comp_dgMorseComplexTensorIso_hom, quasiIso_iff_comp_right]

end Complex

end IsAdaptedPseudoGradient

end TauCeti
