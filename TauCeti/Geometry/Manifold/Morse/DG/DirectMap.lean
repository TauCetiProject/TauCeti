/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Pullback
import TauCeti.Algebra.MonoidAlgebra.Units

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

The two continuation maps compose to the continuation map of a single continuation cocycle
(`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`), the matrix product of the cocycle of the
homotopy of collapse maps and of the cocycle along `φ`, from the Barraud–Cornea cocycle of `M` for
`g ∘ θ₀` to that of `M'` for `θ`. So the direct map is the isomorphism with pulled-back
coefficients followed by one continuation map
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_comp_continuationHom`).

The first two factors form the comparison
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackCollapseHom`) of the DG Morse complex for
`θ₀` with coefficients `g^* 𝓕` with the one for any map homotopic to `g ∘ θ₀`, with coefficients
`𝓕`; it is a quasi-isomorphism under the Morse–Smale condition, natural in `𝓕`, and induces an
isomorphism of DG Morse homology
(`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyPullbackCollapseIso`).

More generally, the **direct map with coefficient morphism** `α : 𝓖 → g^* 𝓕`, for a DG local
system `𝓖` on `(Y₀, x₀)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`), is the map
induced by `α` followed by the direct map. It is natural in both coefficients, and when `α` is a
quasi-isomorphism, it is a quasi-isomorphism exactly when the continuation map along `φ` is
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectMap_iff`).

The direct map is also natural in the target: for a based map `g' : (Y, y₀) → (Y', y₁)` and a DG
local system `𝓖` on `(Y', y₁)`, the direct map for `θ` and `g` with coefficients in `g'^* 𝓖` is
the direct map for `g' ∘ θ` and `g' ∘ g` with coefficients in `𝓖`, up to the pullback isomorphism
on `M'` and the composition isomorphism of pullbacks on `M`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom`).
This rests on the naturality in the target of the continuation cocycle along `φ` and of the
continuation cocycle of a homotopy of collapse maps: their entries for `g' ∘ θ` are the images of
their entries for `θ` under `C_*(Ωg')`.

The continuation chain system along `φ` and the marked homotopy of the chain system of `f₀` are
inputs, as for `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` and
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`. The manifolds lie in one universe, as
the continuation map along `φ` requires, and the target space and the ground ring in another, as
the change of collapse map requires.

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
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`: the direct map with a coefficient
  morphism `𝓖 → g^* 𝓕`.
* `TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`: the continuation cocycle of the direct
  map.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_comp_continuationHom`: the direct
  map is the isomorphism with pulled-back coefficients followed by the continuation map of
  `morseDirectCocycle`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_directHom`: equivalently, it is the
  direct map of twisted complexes (`TauCeti.ContinuationCocycle.directHom`) of
  `morseDirectCocycle`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_naturality`: the direct map is natural
  in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexPullbackCollapseHom` and
  `dgMorseComplexFunctor_map_pullback_comp_dgMorseComplexPullbackCollapseHom` (in the same
  namespace): the comparison is a quasi-isomorphism, natural in the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectHom_iff`: the direct map is a
  quasi-isomorphism exactly when the continuation map along `φ` is.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap` and
  `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map`: the
  direct map with a coefficient morphism is natural in both coefficients.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexDirectMap_iff`: for a quasi-isomorphism
  of coefficients, it is a quasi-isomorphism exactly when the continuation map along `φ` is.
* `TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseDirectCocycle_ν`: in degree zero,
  the continuation cocycle of the direct map has the augmentations of the continuation cocycle
  along `φ`.
* `TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle_ν_of_manifoldMorseIndex_eq_zero` and
  `isUnit_loopChainToGroupAlgebra_morseDirectCocycle_ν_of_eq_single` (in the same namespace): from
  a critical point of index `0`, the continuation cocycle of the direct map is the track of the
  homotopy of collapse maps times the continuation cocycle along `φ`, a unit of the group ring
  when the chain of `T` is a unit multiple of a single configuration.
* `TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle_ν_eq_zero_of_mapsTo`: if `φ` maps
  `{f₀ ≤ a}` into `{f₁ ≤ b}`, the continuation cocycle of the direct map vanishes from the sublevel
  `{f₀ ≤ a}` to the critical points above `b`.
* `TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt`: if `φ` maps
  `{f₀ < a}` into `{f₁ < b}`, it vanishes from the strict sublevel `{f₀ < a}` to the critical points
  at or above `b`.
* `TauCeti.IsAdaptedPseudoGradient.loopChainMap_morseContinuationCocycle_ν` and
  `loopChainMap_barraudCorneaCollapseCocycle_ν` (in the same namespace): the continuation cocycle
  along `φ` and the continuation cocycle of a homotopy of collapse maps are natural in the target.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom`
  and `dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom` (in the same namespace): their
  continuation maps commute with the pulled-back DG Morse complexes.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom`: the
  direct map is natural in the target.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.1.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v uM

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
  have hP := hX.dgMorseComplexPullbackIso_hom_naturality hf hdense hθ g hg hc S β
  have hC := hX.dgMorseComplexCollapseHom_naturality hf hdense
    (comp_apply_criticalPoints_eq hθ g hg) hψ hc H T β
  rw [dgMorseComplexPullbackCollapseHom_def, dgMorseComplexPullbackCollapseHom_def]
  -- The objects of `hP` and `hC` are stated through `dgMorseComplexFunctor.obj`, those of the goal
  -- through `dgMorseComplex`, so the squares are pasted as terms, as in
  -- `dgMorseComplexDirectHom_naturality`.
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hP _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hC).trans (Category.assoc _ _ _).symm)))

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
homotopy `H` (`dgMorseComplexCollapseHom`), these two steps forming the comparison
`dgMorseComplexPullbackCollapseHom`, and apply the continuation map along `φ` of the
continuation chain system `T` (`dgMorseComplexContinuationHom`). For `Y₀ = M`, `Y = M'`, `g = φ`
and `T` given by fundamental chains of the continuation spaces, it models the chain-level direct
map `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)`. -/
def dgMorseComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕 ≫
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

/-- The direct map is the comparison with pulled-back coefficients
(`dgMorseComplexPullbackCollapseHom`) followed by the continuation map along `φ`. -/
theorem dgMorseComplexDirectHom_eq_comp (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕 ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          𝓕 := by
  rw [dgMorseComplexDirectHom_def, dgMorseComplexPullbackCollapseHom_def, Category.assoc]

/-- **The continuation cocycle of the direct map**: the composite of the continuation cocycle of
the homotopy `H` of collapse maps, from the Barraud–Cornea cocycle of `S₀` for `g ∘ θ₀` to the one
for `θ ∘ φ`, with the continuation cocycle along `φ`, to the Barraud–Cornea cocycle of `S₁` for
`θ`. After reading the pulled-back coefficients through `dgMorseComplexPullbackIso`, the direct map
is its continuation map (`dgMorseComplexDirectHom_eq_comp_continuationHom`). -/
def morseDirectCocycle :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁) :=
  (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
      H Tm).comp (loopChain_isDGAlgebra Y y₀ R)
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
      (fun _ ↦ rfl) T)

/-- The continuation cocycle of the direct map is the composite of the continuation cocycle of the
homotopy of collapse maps with the continuation cocycle along `φ`. -/
theorem morseDirectCocycle_def :
    hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
          H Tm).comp (loopChain_isDGAlgebra Y y₀ R)
        (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
          (fun _ ↦ rfl) T) :=
  (rfl)

/-- The entries of the continuation cocycle of the direct map are the matrix products of the
entries of the continuation cocycle of the homotopy of collapse maps and of the continuation
cocycle along `φ`. -/
@[simp]
theorem morseDirectCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).ν x z =
      ∑ y, (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg)
          hθφ hc₀ H Tm).ν x y *
        (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
          (fun _ ↦ rfl) T).ν y z := by
  simp [morseDirectCocycle, Matrix.mul_apply]

/-- **The augmentations of the entries of the continuation cocycle of the direct map** are those
of the continuation cocycle along `φ`: the continuation cocycle of the homotopy of collapse maps
has Kronecker augmentation (`loopChainAugmentation_barraudCorneaCollapseCocycle_ν`), so in degree
zero the direct map counts what the continuation map along `φ` counts. -/
theorem loopChainAugmentation_morseDirectCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).ν x z) =
      loopChainAugmentation Y y₀ R
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
          (θ.comp φ) (fun _ ↦ rfl) T).ν x z) :=
  hX₀.loopChainAugmentation_barraudCorneaCollapseCocycle_comp_ν hf₀ hdense₀
    (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H h₀ Tm _ x z

/-- **The continuation cocycle of the direct map from a critical point of index `0`.** Its entry
from a critical point `p` of index `0` of `f₀`, a minimum, to `r` is the diagonal entry at `p` of
the continuation cocycle of the homotopy of collapse maps times the entry from `p` to `r` of the
continuation cocycle along `φ`: no trajectory of `f₀` leaves `p`, so the continuation cocycle of
the homotopy of collapse maps has no other entry from `p`. -/
theorem morseDirectCocycle_ν_of_manifoldMorseIndex_eq_zero {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) (r : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).ν p r =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ
          hc₀ H Tm).ν p p *
        (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
          (fun _ ↦ rfl) T).ν p r := by
  rw [morseDirectCocycle_ν]
  refine Finset.sum_eq_single p (fun y _ hy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p) h)
  rw [hX₀.barraudCorneaCollapseCocycle_ν_eq_zero_of_le hf₀ hdense₀ _ hθφ hc₀ H h₀ Tm
    (by rw [hp]; exact Nat.zero_le _) (Ne.symm hy), zero_mul]

/-- **The continuation cocycle of the direct map vanishes from a critical point of index `0` along
a vanishing chain.** If the chain `T(p, r)` of the continuation chain system from a critical point
`p` of index `0` of `f₀` to `r` vanishes, as when the continuation space `N(p, r)` is empty, so
does the entry of the continuation cocycle of the direct map from `p` to `r`. -/
theorem morseDirectCocycle_ν_eq_zero_of_chain_eq_zero
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    {r : criticalPoints 𝓘(ℝ, E') f₁} (hT : T.chain p r = 0) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).ν p r = 0 := by
  rw [morseDirectCocycle_ν_of_manifoldMorseIndex_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T hp, morseContinuationCocycle_ν, hT, map_zero, mul_zero]

/-- **The continuation cocycle of the direct map along a map of sublevels.** If `φ` maps
`{f₀ ≤ a}` into `{f₁ ≤ b}`, the entry of the continuation cocycle of the direct map from a critical
point `x` of `f₀` with `f₀ x ≤ a` to a critical point `z` of `f₁` with `b < f₁ z` vanishes: the
homotopy of collapse maps does not raise `f₀`, and the continuation cocycle along `φ` vanishes from
the sublevel `{f₀ ≤ a}` to the points above `b`. -/
theorem morseDirectCocycle_ν_eq_zero_of_mapsTo {a b : ℝ}
    (hab : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) {x : criticalPoints 𝓘(ℝ, E) f₀}
    {z : criticalPoints 𝓘(ℝ, E') f₁} (hx : f₀ x ≤ a) (hz : b < f₁ z) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν x
      z = 0 := by
  rw [morseDirectCocycle_ν]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases lt_or_ge (f₀ x) (f₀ y) with hxy | hyx
  · rw [barraudCorneaCollapseCocycle_ν_eq_zero_of_value_le _ _ _ _ _ _ _ _ hxy.le
      fun h ↦ hxy.ne (by rw [h]), zero_mul]
  · rw [morseContinuationCocycle_ν_eq_zero_of_mapsTo hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθφ hθ _ _ T hab (hyx.trans hx) hz, mul_zero]

/-- **The continuation cocycle of the direct map along a map of strict sublevels.** If `φ` maps
`{f₀ < a}` into `{f₁ < b}`, the entry of the continuation cocycle of the direct map from a critical
point `x` of `f₀` with `f₀ x < a` to a critical point `z` of `f₁` with `b ≤ f₁ z` vanishes: `φ` maps
the compact sublevel `{f₀ ≤ f₀ x}` into a sublevel `{f₁ ≤ b'}` with `b' < b`. -/
theorem morseDirectCocycle_ν_eq_zero_of_mapsTo_lt {a b : ℝ}
    (hφ : MapsTo φ {m | f₀ m < a} {m | f₁ m < b})
    {x : criticalPoints 𝓘(ℝ, E) f₀} {z : criticalPoints 𝓘(ℝ, E') f₁} (hx : f₀ x < a)
    (hz : b ≤ f₁ z) :
    (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν x
      z = 0 := by
  obtain ⟨m, hm, hmax⟩ := (isClosed_le hf₀.contMDiff.continuous continuous_const).isCompact
    |>.exists_isMaxOn (s := {m | f₀ m ≤ f₀ x}) ⟨x, le_refl (f₀ x)⟩
      (hf₁.contMDiff.continuous.comp φ.continuous).continuousOn
  exact morseDirectCocycle_ν_eq_zero_of_mapsTo hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T (fun _ hy ↦ hmax hy) le_rfl ((hφ (hm.trans_lt hx)).trans_le hz)

/-- **The continuation cocycle of the direct map from a critical point of index `0` is a unit
along a single configuration.** If the `0`-chain of `T` on the continuation space `N(p, r)` from a
critical point `p` of index `0` of `f₀` is `c [u]`, supported at a single configuration `u` with a
unit coefficient `c`, as for a fundamental chain of a point, then the entry of the continuation
cocycle of the direct map from `p` to `r`, read in the group ring `R[π₁(Y, y₀)]`, is a unit: it is
`c` times the product of the classes of two loops, the track of the homotopy of collapse maps at
`p` and the loop of `u`. -/
theorem isUnit_loopChainToGroupAlgebra_morseDirectCocycle_ν_of_eq_single
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0)
    {r : criticalPoints 𝓘(ℝ, E') f₁} {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r} {c : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) = Finsupp.single u c)
    (hc : IsUnit c) :
    IsUnit (loopChainToGroupAlgebra Y y₀ R
      ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).ν p r)) := by
  rw [morseDirectCocycle_ν_of_manifoldMorseIndex_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T hp, map_mul]
  refine IsUnit.mul ?_ ?_
  · -- The diagonal entry of the collapse cocycle is the class of the track of the homotopy.
    have e := hX₀.loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self hf₀ hdense₀
      (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H Tm p
    exact (congrArg IsUnit e).mpr ((Group.isUnit _).map (MonoidAlgebra.of R _))
  · -- The entry along `φ` is the monomial `c` times the class of the loop of `u`.
    rw [morseContinuationCocycle_ν, loopChainToGroupAlgebra_cubicalChainSumMap, hu,
      Finsupp.sum_single_index (by exact MonoidAlgebra.single_zero _)]
    nontriviality R
    exact (MonoidAlgebra.isUnit_single_iff _ _).2 ⟨Group.isUnit _, hc⟩

/-- **The direct map is a single continuation map**: after the isomorphism
`dgMorseComplexPullbackIso` reading the pulled-back coefficients through the pushed-forward
cocycle, the direct map is the continuation map of the continuation cocycle of the direct map. -/
theorem dgMorseComplexDirectHom_eq_comp_continuationHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫
        (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).continuationHom 𝓕.isDGRightModule := by
  rw [dgMorseComplexDirectHom_def, dgMorseComplexCollapseHom_def, dgMorseComplexContinuationHom_def]
  -- The composite of the two continuation maps is stated through `dgMorseComplex`, the
  -- composition rule through the twisted complexes it unfolds to, so the rule is applied as a
  -- term rather than by `rw`.
  exact congrArg ((hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθ₀ g hg hc₀ S₀ 𝓕).hom ≫ ·)
    (ContinuationCocycle.continuationHom_comp
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ
        hc₀ H Tm)
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ (θ.comp φ)
        (fun _ ↦ rfl) T) 𝓕.isDGRightModule).symm

/-- The direct map of DG Morse complexes is the direct map of twisted complexes of its continuation
cocycle `morseDirectCocycle`. -/
theorem dgMorseComplexDirectHom_eq_directHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).directHom (loopChainMap R g hg)
        (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀) 𝓕 := by
  rw [dgMorseComplexDirectHom_eq_comp_continuationHom, ContinuationCocycle.directHom_def,
    dgMorseComplexPullbackIso_def]
  -- The two sides differ only in writing the DG Morse complexes as twisted complexes.
  rfl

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
`α : 𝓖 → g^* 𝓕`, the map induced by `α` followed by the direct map
`dgMorseComplexDirectHom`. It goes from the DG Morse complex of `M`, evaluated through `θ₀`, with
coefficients `𝓖`, to the DG Morse complex of `M'`, evaluated through `θ`, with coefficients `𝓕`. -/
def dgMorseComplexDirectMap {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓖 ⟶ hX₁.dgMorseComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T 𝓕

/-- The direct map with coefficient morphism `α` is the map induced by `α`, followed by the direct
map. -/
@[simp]
theorem dgMorseComplexDirectMap_def {𝓖 : DGLocalSystem Y₀ x₀ R} {𝓕 : DGLocalSystem Y y₀ R}
    (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
        hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕 :=
  (rfl)

/-- **The direct map is natural in the source coefficients**: precomposing the coefficient morphism
with `γ : 𝓖' → 𝓖` precomposes the direct map with the map induced by `γ`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap {𝓖 𝓖' : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} (γ : 𝓖' ⟶ 𝓖) (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map γ ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T α =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (γ ≫ α) :=
  (Category.assoc _ _ _).symm.trans
    (eq_whisker ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map_comp γ α).symm _)

/-- **The direct map is natural in the target coefficients**: composing the coefficient morphism
with the pullback `g^* β` of a morphism `β : 𝓕 → 𝓕'` composes the direct map with the map induced
by `β`. -/
@[reassoc]
theorem dgMorseComplexDirectMap_comp_dgMorseComplexFunctor_map {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 𝓕' : DGLocalSystem Y y₀ R} (α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕) (β : 𝓕 ⟶ 𝓕') :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T α ≫ (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map β =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T (α ≫ (DGLocalSystem.pullback R g hg).map β) :=
  -- The objects of the naturality square are stated through `dgMorseComplexFunctor.obj`, those of
  -- the direct maps through `dgMorseComplex`, so the steps are chained as terms.
  (Category.assoc _ _ _).trans ((whisker_eq _ (hX₀.dgMorseComplexDirectHom_naturality φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T β).symm).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀
      S₀).map_comp α ((DGLocalSystem.pullback R g hg).map β)).symm _)))

/-- **The direct map with a quasi-isomorphism of coefficients is a quasi-isomorphism exactly when
the continuation map along `φ` is**: the map induced by `α` is then a quasi-isomorphism
(`quasiIso_dgMorseComplexFunctor_map`), and so is the comparison with pulled-back coefficients
under the Morse–Smale condition (`quasiIso_dgMorseComplexDirectHom_iff`). -/
theorem quasiIso_dgMorseComplexDirectMap_iff {𝓖 : DGLocalSystem Y₀ x₀ R}
    {𝓕 : DGLocalSystem Y y₀ R} {α : 𝓖 ⟶ (DGLocalSystem.pullback R g hg).obj 𝓕}
    (hα : DGRightModuleCat.IsQuasiIso α) :
    QuasiIso (hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T α) ↔
      QuasiIso (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
        hθ T 𝓕) := by
  have := hX₀.quasiIso_dgMorseComplexFunctor_map hf₀ hdense₀ hθ₀ hc₀ S₀ hα
  rw [dgMorseComplexDirectMap_def]
  exact (quasiIso_iff_comp_left ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map α) _).trans
    (hX₀.quasiIso_dgMorseComplexDirectHom_iff φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm T 𝓕)

/-! ### Naturality of the continuation maps in the target -/

section Target

variable {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'} (g' : C(Y, Y')) (hg' : g' y₀ = y₁)

omit [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The evaluation of the continuation spaces is natural in the target**: evaluating the
continuation configurations along `φ` through `g' ∘ θ` is evaluating them through `θ` and then
applying `Ωg'`. -/
theorem morseContinuationEvaluation_comp (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g'.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
        (comp_apply_criticalPoints_eq hθ g' hg') p r =
      (MooreLoopSpace.map g' hg').toContinuousMap.comp
        (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ p r) :=
  ContinuousMap.ext fun _ ↦ MooreLoopSpace.ext <| by
    rw [ContinuousMap.comp_apply, ContinuousMonoidHom.coe_toContinuousMap,
      MooreLoopSpace.toMoorePath_map, toMoorePath_morseContinuationEvaluation,
      toMoorePath_morseContinuationEvaluation, MoorePath.map_map]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation cocycle along `φ` is natural in the target**: its entries for `g' ∘ θ` are
the images of its entries for `θ` under `C_*(Ωg')`. -/
theorem loopChainMap_morseContinuationCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainMap R g' hg'
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
          (θ.comp φ) (fun _ ↦ rfl) T).ν x y) =
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g'.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
        (comp_apply_criticalPoints_eq hθ g' hg') ((g'.comp θ).comp φ) (fun _ ↦ rfl) T).ν x y := by
  rw [morseContinuationCocycle_ν, morseContinuationCocycle_ν, loopChainMap_cubicalChainSumMap,
    hX₀.morseContinuationEvaluation_comp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ g' hg']

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation map along `φ` commutes with the pulled-back DG Morse complexes**: the
continuation maps along `φ` for `θ`, with coefficients in `g'^* 𝓖`, and for `g' ∘ θ`, with
coefficients in `𝓖`, correspond under `dgMorseComplexPullbackIso` on `M` and on `M'`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ (θ := θ.comp φ) hθφ g' hg' hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (θ := g'.comp θ) (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
          (comp_apply_criticalPoints_eq hθ g' hg') T 𝓖 =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ g' hg' hc₁ S₁ 𝓖).hom := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ (θ := θ.comp φ) hθφ g'
    hg' hc₀ S₀ hX₁ hf₁ hdense₁ hθ hc₁ S₁ _ _
    (hX₀.loopChainMap_morseContinuationCocycle_ν φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
      T g' hg') 𝓖

end Target

/-! ### Naturality of the direct map in the target -/

section Target

variable {Y' : Type v} [TopologicalSpace Y'] {y₁ : Y'} (g' : C(Y, Y')) (hg' : g' y₀ = y₁)

omit [Countable ι] in
/-- **The continuation cocycle of a homotopy of collapse maps is natural in the target**: if the
homotopy `K'` is `K` followed by `g'`, the entries of the continuation cocycle of `K'` are the
images of those of `K` under `C_*(Ωg')`. -/
theorem loopChainMap_barraudCorneaCollapseCocycle_ν {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁) {ψ₀' ψ₁' : C(M, Y')}
    (hψ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀' x = y₁)
    (hψ₁' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁' x = y₁) {K' : ψ₀'.Homotopy ψ₁'}
    (hK : ∀ p, K' p = g' (K p)) (x y : criticalPoints 𝓘(ℝ, E) f₀) :
    loopChainMap R g' hg'
        ((hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀ hψ₁ hc₀ K Tm).ν x y) =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀' hψ₁' hc₀ K' Tm).ν x y := by
  rw [barraudCorneaCollapseCocycle_ν, barraudCorneaCollapseCocycle_ν, map_add,
    loopChainMap_cubicalChainSumMap, markedLoopEvaluation_comp _ _ hψ₀ hψ₁ K g' hg' hψ₀' hψ₁' hK,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hxy
  · subst hxy
    rw [loopChainMap_cubicalChainPoint, K.map_mooreTrackLoop g' hK hg']
  · rw [map_zero]

omit [Countable ι] in
/-- **The continuation map of a homotopy of collapse maps commutes with the pulled-back DG Morse
complexes**: if the homotopy `K'` from `g' ∘ ψ₀` to `g' ∘ ψ₁` is `K` followed by `g'`, the
continuation maps of `K`, with coefficients in `g'^* 𝓖`, and of `K'`, with coefficients in `𝓖`,
correspond under `dgMorseComplexPullbackIso`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁)
    {K' : (g'.comp ψ₀).Homotopy (g'.comp ψ₁)} (hK : ∀ p, K' p = g' (K p))
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₀ g' hg' hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hψ₀ g' hg')
          (comp_apply_criticalPoints_eq hψ₁ g' hg') hc₀ K' Tm 𝓖 =
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ hψ₀ hψ₁ hc₀ K Tm
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₁ g' hg' hc₀ S₀ 𝓖).hom := by
  rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ hψ₀ g' hg' hc₀ S₀ hX₀
    hf₀ hdense₀ hψ₁ hc₀ S₀ _ _
    (hX₀.loopChainMap_barraudCorneaCollapseCocycle_ν hf₀ hc₀ hdense₀ Tm g' hg' hψ₀ hψ₁ K _ _ hK) 𝓖

/-- **The direct map is natural in the target**: for a based map `g' : (Y, y₀) → (Y', y₁)`, a DG
local system `𝓖` on `(Y', y₁)` and a homotopy `H'` from `g' ∘ g ∘ θ₀` to `g' ∘ θ ∘ φ` that is `H`
followed by `g'`, the direct map along `φ` for `θ` and `g`, with coefficients in `g'^* 𝓖`, followed
by the pullback isomorphism on `M'`, is the direct map along `φ` for `g' ∘ θ` and `g' ∘ g`, with
coefficients in `𝓖`, preceded by the composition isomorphism of the pullbacks along `g` and `g'`. -/
theorem dgMorseComplexDirectHom_comp_dgMorseComplexPullbackIso_hom
    {H' : ((g'.comp g).comp θ₀).Homotopy ((g'.comp θ).comp φ)} (hH : ∀ p, H' p = g' (H p))
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          ((DGLocalSystem.pullback R g' hg').obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ g' hg' hc₁ S₁ 𝓖).hom =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓖) ≫
        hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          (θ := g'.comp θ) (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθφ g' hg')
          (comp_apply_criticalPoints_eq hθ g' hg') (g'.comp g)
          (by rw [ContinuousMap.comp_apply, hg, hg']) H' Tm T 𝓖 := by
  have hK := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T g' hg' 𝓖
  have hC := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom hf₀ hc₀ hdense₀ Tm g'
    hg' (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ H (K' := H') hH 𝓖
  have hP := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexPullbackIso_hom hf₀ hdense₀ hθ₀
    g hg hc₀ S₀ g' hg' 𝓖
  rw [dgMorseComplexDirectHom_def, dgMorseComplexDirectHom_def, Category.assoc, Category.assoc,
    ← hK, ← reassoc_of% hC, reassoc_of% hP]
  -- The two sides differ in the bracketing and in writing `(g' ∘ θ) ∘ φ` for `g' ∘ (θ ∘ φ)`.
  exact Category.assoc _ _ _

end Target

end DirectMap

end IsAdaptedPseudoGradient

end TauCeti
