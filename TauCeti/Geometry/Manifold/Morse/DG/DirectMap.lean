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

The first two factors, for any target `ψ` of the homotopy, form the comparison
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`), a quasi-isomorphism natural
in `𝓕`, inducing an isomorphism of DG Morse homology
(`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyPullbackCollapseIso`). The **direct map with
coefficient morphism** `α : 𝓖 → g^* 𝓕`, for a DG local system `𝓖` on `(Y₀, x₀)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`), is the composite

`𝓖 ⊗ ⟨Crit f₀⟩ → g^* 𝓕 ⊗ ⟨Crit f₀⟩ → 𝓕 ⊗ ⟨Crit f₀⟩ → 𝓕 ⊗ ⟨Crit f₁⟩`

of the map induced by `α`, the comparison and the continuation map along `φ`; for `α = 𝟙` it is
the direct map above. It is natural in both coefficients, and when `α` is a quasi-isomorphism it
is a quasi-isomorphism exactly when the continuation map along `φ` is.

The continuation chain system along `φ` and the marked homotopy of the chain system of `f₀` are
inputs, as for `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` and
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`. The manifolds lie in one universe,
as the continuation map along `φ` requires, and the target space `Y` and the ground ring in one
universe, as the change of collapse map requires.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`: the direct map
  `𝓕 ⊗ ⟨Crit f₀⟩` with coefficients `g^* 𝓕` `⟶` `𝓕 ⊗ ⟨Crit f₁⟩`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctorDirectHom`: the direct maps as a natural
  transformation between the DG Morse complex functors.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`: the comparison of the DG
  Morse complex for `θ₀` with coefficients `g^* 𝓕` with the one for a map homotopic to `g ∘ θ₀`,
  with coefficients `𝓕`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyPullbackCollapseIso`: the induced isomorphism of
  DG Morse homology.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`: the direct map along `φ` with a
  coefficient morphism `𝓖 → g^* 𝓕`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`: the direct map is natural
  in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`: the direct map is a
  quasi-isomorphism exactly when the continuation map along `φ` is.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexPullbackCollapseHom`: the comparison is
  a quasi-isomorphism.
* `dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom`, in the same
  namespace: the comparison is natural in `𝓕`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap` and
  `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map`: the
  direct map with a coefficient morphism is natural in both coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectMap_iff`: for a quasi-isomorphism
  of coefficients, it is a quasi-isomorphism exactly when the continuation map along `φ` is.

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
  have hpull := hX.dgMorseComplexPullbackIso_hom_naturality hf hdense hθ g hg hc S β
  have hcol := hX.dgMorseComplexCollapseHom_naturality hf hdense
    (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T β
  rw [dgMorseComplexPullbackCollapseHom_def, dgMorseComplexPullbackCollapseHom_def]
  -- Paste the square `hpull` of the isomorphisms, then the square `hcol` of the continuation maps.
  -- Their objects are stated through `dgMorseComplexFunctor.obj`, those of the goal through
  -- `dgMorseComplex`; the two agree only after unfolding the functor, so `rw` and `simp` cannot
  -- rewrite with them in the goal, and the steps are chained as terms.
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hpull _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hcol).trans (Category.assoc _ _ _).symm)))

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

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  have hP := hX₀.dgMorseComplexPullbackIso_hom_naturality hf₀ hdense₀ hθ₀ g hg hc₀ S₀ ψ
  have hC := hX₀.dgMorseComplexCollapseHom_naturality hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H Tm ψ
  have hK := hX₀.dgMorseComplexContinuationHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθφ hθ T ψ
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

/-- **The direct map of DG Morse complexes along `φ` with coefficient morphism `α`.** For a DG
local system `𝓖` on `(Y₀, x₀)`, a DG local system `𝓕` on `(Y, y₀)` and a morphism
`α : 𝓖 → g^* 𝓕`, the composite of the map induced by `α`, the comparison
`dgMorseComplexPullbackCollapseHom` of the DG Morse complex of `M` with pulled-back coefficients
with the one evaluated through `θ ∘ φ`, and the continuation map `dgMorseComplexContinuationHom`
along `φ` of the continuation chain system `T`. It goes from the DG Morse complex of `M`, evaluated
through `θ₀`, with coefficients `𝓖`, to the DG Morse complex of `M'`, evaluated through `θ`, with
coefficients `𝓕`. -/
def dgMorseComplexDirectMap {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓖 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
    hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕 ≫
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓕

/-- The direct map is the map induced by the coefficient morphism, followed by the comparison with
pulled-back coefficients and the continuation map along `φ`. -/
@[simp]
theorem dgMorseComplexDirectMap_def {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
        hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm
          𝓕 ≫
          hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
            𝓕 :=
  (rfl)

/-- For the identity coefficient morphism of `g^* 𝓕`, the direct map is
`dgMorseComplexDirectHom`. -/
theorem dgMorseComplexDirectMap_id (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T (𝟙 ((DGLocalSystem.pullback R g hg).obj 𝓕)) =
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 := by
  rw [dgMorseComplexDirectMap_def, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- **The direct map is natural in the source coefficients**: precomposing the coefficient morphism
with `γ : 𝓖' → 𝓖` precomposes the direct map with the map induced by `γ`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap {𝓖 𝓖' : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} (γ : 𝓖' ⟶ 𝓖) (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map γ ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T α =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (γ ≫ α) := by
  rw [dgMorseComplexDirectMap_def, dgMorseComplexDirectMap_def, Functor.map_comp,
    Category.assoc]

/-- **The direct map is natural in the target coefficients**: composing the coefficient morphism
with the pullback `g^* β` of a morphism `β : 𝓕 → 𝓕'` composes the direct map with the map induced
by `β`. -/
@[reassoc]
theorem dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) (β : 𝓕 ⟶ 𝓕') :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α ≫ (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map β =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (α ≫ (DGLocalSystem.pullback R g hg).map β) := by
  have hcont := hX₀.dgMorseComplexContinuationHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθφ hθ T β
  have hsrc := hX₀.dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom
    (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm β
  rw [dgMorseComplexDirectMap_def, dgMorseComplexDirectMap_def, Functor.map_comp_assoc]
  -- Paste the square `hcont` of the continuation maps along `φ`, then the square `hsrc` of the
  -- comparisons, with `erw` and `rfl` for the reason given in
  -- `dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom`.
  erw [Category.assoc, Category.assoc, ← hcont, ← reassoc_of% hsrc]
  rfl

/-- **The direct map is a quasi-isomorphism exactly when the continuation map along `φ` is**, for
a quasi-isomorphism `α` of coefficients: the map induced by `α` and the comparison with
pulled-back coefficients are quasi-isomorphisms, under the Morse–Smale condition on `X₀`. -/
theorem quasiIso_dgMorseComplexDirectMap_iff {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} {α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕}
    (hα : DGRightModuleCat.IsQuasiIso α) :
    QuasiIso (hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T α) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
        hθ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexFunctor_map hf₀ hdense₀ hθ₀ hc₀ S₀ hα
  have := hX₀.quasiIso_dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ₀ g hg
    hθφ H h₀ Tm 𝓕
  rw [dgMorseComplexDirectMap_def]
  exact (quasiIso_iff_comp_left ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α) _).trans
    (quasiIso_iff_comp_left
      (hX₀.dgMorseComplexPullbackCollapseHom (ψ := θ.comp φ) hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕) _)

end DirectMap

end IsAdaptedPseudoGradient

end TauCeti
