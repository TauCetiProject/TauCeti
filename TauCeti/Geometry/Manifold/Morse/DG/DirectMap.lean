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
# The direct map of DG Morse complexes with pulled-back coefficients

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients. Barraud, Damian, Humilière and
Oancea define the direct map

`φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)`

for a DG local system `𝓕` on `M'`. Its source is DG Morse homology of `M` with coefficients in the
pullback of `𝓕`, a DG local system on `M`. This file builds the chain-level map with this source
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`), in the following generality.

The DG Morse complex of `M` evaluates the trajectories of `f₀` into the Moore loops of a space
`Y₀` at `x₀` through a map `θ₀ : M → Y₀` sending every critical point of `f₀` to `x₀`, and takes
coefficients in DG local systems on `(Y₀, x₀)`; that of `M'` does the same through `θ : M' → Y`
at `y₀`. A based map `g : (Y₀, x₀) → (Y, y₀)` pulls a DG local system `𝓕` on `(Y, y₀)` back to
`g^* 𝓕` on `(Y₀, x₀)`, and a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ` compares the two evaluations.
For `Y₀ = M`, `Y = M'`, `g = φ` and collapse maps `θ₀`, `θ` homotopic to the identities, such a
homotopy exists (`φ ∘ θ₀ ≃ φ ≃ θ ∘ φ`), and the source is the DG Morse complex of `M` with
coefficients in `φ^* 𝓕`. The direct map is the composite of three maps:

* the isomorphism `𝓕 ⊗_{θ₀} ⟨Crit f₀⟩` with coefficients `g^* 𝓕` `≅` `𝓕 ⊗_{g ∘ θ₀} ⟨Crit f₀⟩`
  which reads the pulled-back coefficients through the pushed-forward cocycle
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso`);
* the change of collapse map along `H`, from `g ∘ θ₀` to `θ ∘ φ`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`), a quasi-isomorphism;
* the continuation map along `φ` of a continuation chain system `T` on the continuation spaces of
  the pair of Morse functions (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`),
  which counts the trajectories of `f₀` followed by `φ` and trajectories of `f₁`. When `T` is given
  by fundamental chains of the continuation spaces, which these files do not construct, the
  composite models `φ_*`.

The direct map is natural in the coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctorDirectHom`): it retains every morphism of DG
local systems, pulled back on the source. Since the first two factors are quasi-isomorphisms, it
is a quasi-isomorphism exactly when the continuation map along `φ` is one
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`).

The continuation chain system along `φ` and the marked homotopy of the chain system of `f₀` are
inputs, as for `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` and
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`. All spaces and the ground ring lie in
one universe, as the change of collapse map requires.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`: the direct map
  `𝓕 ⊗ ⟨Crit f₀⟩` with coefficients `g^* 𝓕` `⟶` `𝓕 ⊗ ⟨Crit f₁⟩`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctorDirectHom`: the direct maps as a natural
  transformation between the DG Morse complex functors.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`: the direct map is natural
  in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`: the direct map is a
  quasi-isomorphism exactly when the continuation map along `φ` is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.1.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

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

variable {Y₀ : Type u} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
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

/-- **The direct map of DG Morse complexes along `φ`**, from the DG Morse complex of `S₀` for `θ₀`
with coefficients in the pullback `g^* 𝓕` to the DG Morse complex of `S₁` for `θ` with
coefficients in `𝓕`: read the pulled-back coefficients through the cocycle pushed forward by `g`
(`dgMorseComplexPullbackIso`), change the collapse map from `g ∘ θ₀` to `θ ∘ φ` along the
homotopy `H` (`dgMorseComplexCollapseHom`), and apply the continuation map along `φ` of the
continuation chain system `T` (`dgMorseComplexContinuationHom`). For `Y₀ = M`, `Y = M'`, `g = φ`
and `T` given by fundamental chains of the continuation spaces, it models the chain-level direct
map `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)`. -/
def dgMorseComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
    hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
      H Tm 𝓕 ≫
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓕

/-- The direct map is the pulled-back coefficient isomorphism, followed by the change of collapse
map and the continuation map along `φ`. -/
theorem dgMorseComplexDirectHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
          H Tm 𝓕 ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          𝓕 :=
  (rfl)

/-- **The direct map is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local
systems on `(Y, y₀)`, the direct map commutes with the morphism of DG Morse complexes induced by
`ψ` on the target and by its pullback `g^* ψ` on the source. -/
@[reassoc]
theorem dgMorseComplexDirectHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map ψ) ≫
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓖 =
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 ≫
      (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map ψ := by
  have hP : (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map ψ) ≫
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓖).hom =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        (hX₀.dgMorseComplexFunctor hf₀ hdense₀ (θ := g.comp θ₀)
          (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀).map ψ := by
    have h := (hX₀.dgMorseComplexFunctorPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀).hom.naturality ψ
    rwa [Functor.comp_map, ← Iso.app_hom, ← Iso.app_hom, dgMorseComplexFunctorPullbackIso_app,
      dgMorseComplexFunctorPullbackIso_app] at h
  -- The change of collapse map and the continuation map along `φ` are continuation maps of
  -- continuation cocycles, which commute with the maps induced on the coefficients.
  have hC : (hX₀.dgMorseComplexFunctor hf₀ hdense₀ (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀).map ψ ≫
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
        H Tm 𝓖 =
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
        H Tm 𝓕 ≫ (hX₀.dgMorseComplexFunctor hf₀ hdense₀ (θ := θ.comp φ) hθφ hc₀ S₀).map ψ := by
    rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def]
    exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm
  have hK : (hX₀.dgMorseComplexFunctor hf₀ hdense₀ (θ := θ.comp φ) hθφ hc₀ S₀).map ψ ≫
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓖 =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓕 ≫
        (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map ψ := by
    rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def]
    exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm
  -- The objects of `hP`, `hC` and `hK` are stated through `dgMorseComplexFunctor.obj`, those of the
  -- goal through `dgMorseComplex`; the two agree only after unfolding the functor, so `rw` and
  -- `simp` cannot rewrite with them in the goal, and the steps are chained as terms.
  have hCK := (Category.assoc _ _ _).symm.trans ((eq_whisker hC _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hK).trans (Category.assoc _ _ _).symm)))
  rw [dgMorseComplexDirectHom_def, dgMorseComplexDirectHom_def]
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hP _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hCK).trans (Category.assoc _ _ _).symm)))

/-- **The direct maps as a natural transformation**: the direct maps form a natural transformation
from the DG Morse complex functor of `S₀` for `θ₀`, precomposed with the pullback along `g`, to the
DG Morse complex functor of `S₁` for `θ`. -/
def dgMorseComplexFunctorDirectHom :
    DGLocalSystem.pullback R g hg ⋙ hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ ⟶
      hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ where
  app 𝓕 :=
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T 𝓕
  naturality _ _ ψ :=
    hX₀.dgMorseComplexDirectHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
      g hg H Tm T ψ

/-- The components of `dgMorseComplexFunctorDirectHom` are the direct maps. -/
@[simp]
theorem dgMorseComplexFunctorDirectHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseComplexFunctorDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).app 𝓕 =
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕 :=
  (rfl)

/-- **The direct map is a quasi-isomorphism exactly when the continuation map along `φ` is**: the
pulled-back coefficient isomorphism and the change of collapse map, the first two factors of the
direct map, are quasi-isomorphisms under the Morse–Smale condition. -/
theorem quasiIso_dgMorseComplexDirectHom_iff (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T 𝓕) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
        hθ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexCollapseHom hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H h₀ Tm 𝓕
  rw [dgMorseComplexDirectHom_def, quasiIso_iff_comp_left, quasiIso_iff_comp_left]

end IsAdaptedPseudoGradient

end TauCeti
