/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Pullback

/-!
# The direct map of DG Morse complexes with a coefficient morphism

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients, and let `φ : M → M'` be continuous. The continuation map
along `φ` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) goes from the DG Morse
complex of `M` whose trajectories are evaluated into a space `Y` through `θ ∘ φ` to the DG Morse
complex of `M'` whose trajectories are evaluated through `θ`, with the same DG local system `𝓕` on
`(Y, y₀)`. The direct map `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)` of Barraud, Damian, Humilière and
Oancea has as its source the DG Morse homology of `M` itself, evaluated through its own collapse
map, with coefficients in the pulled-back local system. This file identifies the two sources and
assembles the direct map.

Let `θ' : M → Z` send every critical point of `f₀` to `z₀`, such as the collapse map of `M`, and
let `g : (Z, z₀) → (Y, y₀)` be a based map with `g ∘ θ'` homotopic to `θ ∘ φ`; for the collapse
maps of `M` and `M'`, both homotopic to the identity, `g` is `φ` itself, as soon as `φ` respects the
base points. The DG Morse complex of `M` for `θ'` with coefficients in `g^* 𝓕` is the one for
`g ∘ θ'` with coefficients in `𝓕` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso`),
and a homotopy from `g ∘ θ'` to `θ ∘ φ` gives a continuation map to the one for `θ ∘ φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`). Their composite
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`) is a quasi-isomorphism under
the Morse–Smale condition, natural in `𝓕`.

The **direct map** with coefficient morphism `α : 𝓖 → g^* 𝓕`, for a DG local system `𝓖` on
`(Z, z₀)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`), is the composite

`𝓖 ⊗ ⟨Crit f₀⟩ → g^* 𝓕 ⊗ ⟨Crit f₀⟩ → 𝓕 ⊗ ⟨Crit f₀⟩ → 𝓕 ⊗ ⟨Crit f₁⟩`

of the map induced by `α`, the comparison above and the continuation map along `φ`. So the direct
map retains its specified coefficient morphism. It is natural in both coefficients: precomposing
`α` with a morphism `𝓖' → 𝓖` precomposes the direct map with the induced map, and composing `α`
with the pullback of a morphism `𝓕 → 𝓕'` composes it with the induced map. When `α` is a
quasi-isomorphism, the direct map is a quasi-isomorphism exactly when the continuation map along
`φ` is.

The continuation chain system along `φ` is an input here, as in
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`: these files do not construct
fundamental chains of the continuation spaces, so the independence of the direct map of the
choices and its identity and composition laws are not proved here.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexPullbackCollapseHom`: the comparison of the DG Morse complex for `θ'` with
  coefficients `g^* 𝓕` with the one for a map homotopic to `g ∘ θ'`, with coefficients `𝓕`.
* `dgMorseHomologyPullbackCollapseIso`: the induced isomorphism of DG Morse homology.
* `dgMorseComplexDirectMap`: the direct map of DG Morse complexes along `φ` with a coefficient
  morphism `𝓖 → g^* 𝓕`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexCollapseHom_comp_dgMorseComplexFunctor_map` and
  `dgMorseComplexContinuationHom_comp_dgMorseComplexFunctor_map`: the continuation maps of a
  homotopy of collapse maps and along `φ` are natural in the coefficients.
* `quasiIso_dgMorseComplexPullbackCollapseHom`: the comparison is a quasi-isomorphism.
* `dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom`: it is natural in
  `𝓕`.
* `dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap` and
  `dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map`: the direct map is natural in both
  coefficients.
* `quasiIso_dgMorseComplexDirectMap_iff`: for a quasi-isomorphism of coefficients, the direct map
  is a quasi-isomorphism exactly when the continuation map along `φ` is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

/-! ### The source of the direct map -/

section Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {Z : Type*} [TopologicalSpace Z] {θ : C(M, Z)} {z₀ : Z}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = z₀)
  {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (g : C(Z, Y)) (hg : g z₀ = y₀)
  {ψ : C(M, Y)} (hψ : ∀ x : criticalPoints 𝓘(ℝ, E) f, ψ x = y₀) (H : (g.comp θ).Homotopy ψ)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The continuation map of a homotopy of collapse maps is natural in the coefficients**: it
commutes with the maps induced by a morphism `β : 𝓕 → 𝓕'` of DG local systems on `(Y, y₀)`. -/
@[reassoc]
theorem dgMorseComplexCollapseHom_comp_dgMorseComplexFunctor_map {θ₀ θ₁ : C(M, Y)}
    (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
    (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₀) (H' : θ₀.Homotopy θ₁)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (β : 𝓕 ⟶ 𝓕') :
    hX.dgMorseComplexCollapseHom hf hdense hθ₀ hθ₁ hc H' T 𝓕 ≫
        (hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map β =
      (hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map β ≫
        hX.dgMorseComplexCollapseHom hf hdense hθ₀ hθ₁ hc H' T 𝓕' := by
  rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def]
  exact (hX.barraudCorneaCollapseCocycle hf hdense hθ₀ hθ₁ hc H'
    T).continuationHom_twistedCochainComplexMap 𝓕.isDGRightModule 𝓕'.isDGRightModule β

/-- **The DG Morse complex with pulled-back coefficients, compared with a homotopic evaluation.**
For a based map `g : (Z, z₀) → (Y, y₀)` and a homotopy `H` from `g ∘ θ` to a map `ψ : M → Y`
sending every critical point to `y₀`, the isomorphism `dgMorseComplexPullbackIso` from the DG
Morse complex for `θ` with coefficients `g^* 𝓕` to the one for `g ∘ θ` with coefficients `𝓕`,
followed by the continuation map `dgMorseComplexCollapseHom` of `H` to the one for `ψ`. -/
def dgMorseComplexPullbackCollapseHom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ hc S ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX.dgMorseComplex hf hdense hψ hc S 𝓕 :=
  (hX.dgMorseComplexPullbackIso hf hdense hθ g hg hc S 𝓕).hom ≫
    hX.dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T 𝓕

/-- The comparison `dgMorseComplexPullbackCollapseHom` is the isomorphism with pulled-back
coefficients followed by the continuation map of the homotopy. -/
@[simp]
theorem dgMorseComplexPullbackCollapseHom_def
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕 =
      (hX.dgMorseComplexPullbackIso hf hdense hθ g hg hc S 𝓕).hom ≫
        hX.dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T
          𝓕 :=
  (rfl)

/-- **The comparison with pulled-back coefficients is a quasi-isomorphism**, under the Morse–Smale
condition: it is an isomorphism followed by the continuation map of a homotopy of collapse maps
(`quasiIso_dgMorseComplexCollapseHom`). -/
theorem quasiIso_dgMorseComplexPullbackCollapseHom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) :=
  have := hX.quasiIso_dgMorseComplexCollapseHom hf hdense (comp_apply_criticalPoints_eq hθ g hg)
    hψ hc H hMS T 𝓕
  quasiIso_comp _ _

/-- **The comparison with pulled-back coefficients is natural in the coefficients**: for a
morphism `β : 𝓕 → 𝓕'` of DG local systems on `(Y, y₀)`, it intertwines the map induced by the
pullback `g^* β` with the map induced by `β`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (β : 𝓕 ⟶ 𝓕') :
    (hX.dgMorseComplexFunctor hf hdense hθ hc S).map ((DGLocalSystem.pullback R g hg).map β) ≫
        hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕' =
      hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕 ≫
        (hX.dgMorseComplexFunctor hf hdense hψ hc S).map β := by
  -- The naturality square of `dgMorseComplexFunctorPullbackIso`, whose components are the
  -- isomorphisms `dgMorseComplexPullbackIso`.
  have hpull := (hX.dgMorseComplexFunctorPullbackIso hf hdense hθ g hg hc S).hom.naturality β
  rw [← Iso.app_hom, ← Iso.app_hom, dgMorseComplexFunctorPullbackIso_app,
    dgMorseComplexFunctorPullbackIso_app, Functor.comp_map] at hpull
  have hcol := hX.dgMorseComplexCollapseHom_comp_dgMorseComplexFunctor_map hf hdense hc
    (comp_apply_criticalPoints_eq hθ g hg) hψ H T β
  rw [dgMorseComplexPullbackCollapseHom_def, dgMorseComplexPullbackCollapseHom_def]
  -- Paste the square `hpull` of the isomorphisms, then the square `hcol` of the continuation maps.
  -- The objects of the composites are written through `dgMorseComplexFunctor` in the maps it
  -- induces and through `dgMorseComplex` in the comparison maps. They agree by the definitional
  -- lemma `dgMorseComplexFunctor_obj`, which `rw` and `simp` cannot apply inside the objects of a
  -- composite, so the squares are pasted with `erw`, and `rfl` closes the goal, whose two sides
  -- then differ only in how these objects are written.
  erw [reassoc_of% hpull, ← hcol]
  rfl

/-- **The isomorphism of DG Morse homology with pulled-back coefficients**, under the Morse–Smale
condition: the DG Morse homology for `θ` with coefficients `g^* 𝓕` is the DG Morse homology for
any map `ψ` homotopic to `g ∘ θ`, with coefficients `𝓕`, through the map induced by the
quasi-isomorphism `dgMorseComplexPullbackCollapseHom`. -/
def dgMorseHomologyPullbackCollapseIso (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S ((DGLocalSystem.pullback R g hg).obj 𝓕)).homology n ≅
      (hX.dgMorseComplex hf hdense hψ hc S 𝓕).homology n :=
  have := hX.quasiIso_dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H hMS T 𝓕
  asIso (HomologicalComplex.homologyMap
    (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) n)

/-- The isomorphism of DG Morse homology with pulled-back coefficients is the map induced by the
comparison `dgMorseComplexPullbackCollapseHom`. -/
@[simp]
theorem dgMorseHomologyPullbackCollapseIso_hom (hMS : hX.IsMorseSmale)
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    (hX.dgMorseHomologyPullbackCollapseIso hf hdense hc hθ g hg hψ H hMS T 𝓕 n).hom =
      HomologicalComplex.homologyMap
        (hX.dgMorseComplexPullbackCollapseHom hf hdense hc hθ g hg hψ H T 𝓕) n :=
  (rfl)

end Source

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

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {Z : Type*} [TopologicalSpace Z] {θ' : C(M, Z)} {z₀ : Z}
  (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ' x = z₀) (g : C(Z, Y)) (hg : g z₀ = y₀)
  (H : (g.comp θ').Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation map along `φ` is natural in the coefficients**: it commutes with the maps
induced by a morphism `β : 𝓕 → 𝓕'` of DG local systems on `(Y, y₀)`. -/
@[reassoc]
theorem dgMorseComplexContinuationHom_comp_dgMorseComplexFunctor_map
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (β : 𝓕 ⟶ 𝓕') :
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 ≫
        (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map β =
      (hX₀.dgMorseComplexFunctor (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).map β ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
          𝓕' := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def]
  exact (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
    T).continuationHom_twistedCochainComplexMap 𝓕.isDGRightModule 𝓕'.isDGRightModule β

/-- **The direct map of DG Morse complexes along `φ` with coefficient morphism `α`.** For a DG
local system `𝓖` on `(Z, z₀)`, a DG local system `𝓕` on `(Y, y₀)` and a morphism
`α : 𝓖 → g^* 𝓕`, the composite of the map induced by `α`, the comparison
`dgMorseComplexPullbackCollapseHom` of the DG Morse complex of `M` with pulled-back coefficients
with the one evaluated through `θ ∘ φ`, and the continuation map `dgMorseComplexContinuationHom`
along `φ` of the continuation chain system `T`. It goes from the DG Morse complex of `M`, evaluated
through `θ'`, with coefficients `𝓖`, to the DG Morse complex of `M'`, evaluated through `θ`, with
coefficients `𝓕`. -/
def dgMorseComplexDirectMap {𝓖 : DGLocalSystem Z z₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ' hc₀ S₀ 𝓖 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ' hc₀ S₀).map α ≫
    hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ' g hg hθ₀ H Tm 𝓕 ≫
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕

/-- The direct map is the map induced by the coefficient morphism, followed by the comparison with
pulled-back coefficients and the continuation map along `φ`. -/
@[simp]
theorem dgMorseComplexDirectMap_def {𝓖 : DGLocalSystem Z z₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ' g hg H Tm
        T α =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ' hc₀ S₀).map α ≫
        hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ' g hg hθ₀ H Tm
          𝓕 ≫
          hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
            𝓕 :=
  (rfl)

/-- **The direct map is natural in the source coefficients**: precomposing the coefficient morphism
with `γ : 𝓖' → 𝓖` precomposes the direct map with the map induced by `γ`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap {𝓖 𝓖' : DGLocalSystem Z z₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} (γ : 𝓖' ⟶ 𝓖) (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ' hc₀ S₀).map γ ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ' g hg
          H Tm T α =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ' g hg H
        Tm T (γ ≫ α) := by
  rw [dgMorseComplexDirectMap_def, dgMorseComplexDirectMap_def, Functor.map_comp,
    Category.assoc]

/-- **The direct map is natural in the target coefficients**: composing the coefficient morphism
with the pullback `g^* β` of a morphism `β : 𝓕 → 𝓕'` composes the direct map with the map induced
by `β`. -/
@[reassoc]
theorem dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map {𝓖 : DGLocalSystem Z z₀ R}
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) (β : 𝓕 ⟶ 𝓕') :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ' g hg H Tm
        T α ≫ (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map β =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ' g hg H
        Tm T (α ≫ (DGLocalSystem.pullback R g hg).map β) := by
  have hcont := hX₀.dgMorseComplexContinuationHom_comp_dgMorseComplexFunctor_map φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T β
  have hsrc := hX₀.dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom
    (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ' g hg hθ₀ H Tm β
  rw [dgMorseComplexDirectMap_def, dgMorseComplexDirectMap_def, Functor.map_comp_assoc]
  -- Paste the square `hcont` of the continuation maps along `φ`, then the square `hsrc` of the
  -- comparisons, with `erw` and `rfl` for the reason given in
  -- `dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom`.
  erw [Category.assoc, Category.assoc, hcont, ← reassoc_of% hsrc]
  rfl

/-- **The direct map is a quasi-isomorphism exactly when the continuation map along `φ` is**, for
a quasi-isomorphism `α` of coefficients: the map induced by `α` and the comparison with
pulled-back coefficients are quasi-isomorphisms, under the Morse–Smale condition on `X₀`. -/
theorem quasiIso_dgMorseComplexDirectMap_iff {𝓖 : DGLocalSystem Z z₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} {α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕}
    (hα : DGRightModuleCat.IsQuasiIso α) :
    QuasiIso (hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθ'
        g hg H Tm T α) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθ₁ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexFunctor_map hf₀ hdense₀ hθ' hc₀ S₀ hα
  have := hX₀.quasiIso_dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ' g hg
    hθ₀ H h₀ Tm 𝓕
  rw [dgMorseComplexDirectMap_def]
  exact (quasiIso_iff_comp_left ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ' hc₀ S₀).map α) _).trans
    (quasiIso_iff_comp_left
      (hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ' g hg hθ₀ H Tm 𝓕) _)

end DirectMap

end IsAdaptedPseudoGradient

end TauCeti
