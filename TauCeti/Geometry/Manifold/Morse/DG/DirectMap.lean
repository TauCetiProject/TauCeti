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

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients, let `φ : M → M'` be continuous, and let `θ : M' → Y` send
every critical point of `f₁`, and the image under `φ` of every critical point of `f₀`, to `y₀`.
For a continuation chain system `T` on the continuation spaces along `φ`, the continuation map
along `φ` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) goes from the DG Morse
complex of `M` whose trajectories are evaluated through `θ ∘ φ` to the DG Morse complex
`𝓕 ⊗ ⟨Crit f₁⟩` of `M'`, with the same coefficients `𝓕` on `(Y, y₀)`. The source of the direct map
`φ_* : H_*(M; (θ ∘ φ)^* 𝓕) → H_*(M'; 𝓕)` of Barraud, Damian, Humilière and Oancea is instead the
DG Morse complex of `M` with coefficients in the pullback `(θ ∘ φ)^* 𝓕`, a DG local system on
`(M, x₀)`, whose trajectories are evaluated into `M` itself through a collapse map `θM : M → M`
that sends every critical point of `f₀` to `x₀` and is homotopic to the identity, as the collapse
of an embedded tree followed by a homotopy inverse of the collapse is.

This file identifies the two sources and so defines the direct map with pulled-back coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`), as the composite of

* the isomorphism of the DG Morse complex for `θM` with coefficients in `(θ ∘ φ)^* 𝓕` with the DG
  Morse complex for `θ ∘ φ ∘ θM` with coefficients in `𝓕`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexPullbackIso`);
* the continuation map of the homotopy from `θ ∘ φ ∘ θM` to `θ ∘ φ` given by a homotopy `H` from
  `θM` to the identity (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`), a
  quasi-isomorphism under the Morse–Smale condition;
* the continuation map along `φ`.

The direct map is natural in the coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMapNatTrans`), and natural in the target:
for a based map `g : (Y, y₀) → (Y', y₁)` and a DG local system `𝓖` on `(Y', y₁)`, the direct map
for `θ` with coefficients in `g^* 𝓖` is the direct map for `g ∘ θ` with coefficients in `𝓖`, up to
the pullback isomorphisms on `M'` and the composition isomorphism of pullbacks on `M`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap_comp_dgMorseComplexPullbackIso_hom`).
This rests on the naturality in the target of the continuation cocycle along `φ` and of the
continuation cocycle of a homotopy of collapse maps: their entries for `g ∘ θ` are the images of
their entries for `θ` under `C_*(Ωg)`.

The continuation chain system `T` and the marked homotopy of the chain system of `f₀` are inputs, as
in `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` and
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`; this file does not construct
fundamental chains of the continuation spaces.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexDirectMap`: the direct map along `φ` from the DG Morse complex of `M` with
  coefficients in `(θ ∘ φ)^* 𝓕` to the DG Morse complex of `M'` with coefficients in `𝓕`.
* `dgMorseComplexDirectMapNatTrans`: the direct maps as a natural transformation of DG Morse
  complex functors.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexFunctor_map_comp_dgMorseComplexCollapseHom`,
  `dgMorseComplexFunctor_map_comp_dgMorseComplexContinuationHom`,
  `dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap`: the continuation map of a homotopy of
  collapse maps, the continuation map along `φ` and the direct map are natural in the
  coefficients.
* `loopChainMap_morseContinuationCocycle_ν`, `loopChainMap_barraudCorneaCollapseCocycle_ν`: the
  continuation cocycle along `φ` and the continuation cocycle of a homotopy of collapse maps are
  natural in the target.
* `dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom`,
  `dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom`: their continuation maps commute
  with the pulled-back DG Morse complexes.
* `dgMorseComplexDirectMap_comp_dgMorseComplexPullbackIso_hom`: the direct map is natural in the
  target.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, §2.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v uM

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
  {θM : C(M, M)} {x₀ : M} (hθM : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θM x = x₀)
  (hx₀ : θ (φ x₀) = y₀) (H : θM.Homotopy (ContinuousMap.id M))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (TH : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-! ### The direct map -/

/-- **The direct map of DG Morse complexes along `φ`, with pulled-back coefficients**, from the DG
Morse complex of `S₀` for the collapse map `θM : M → M`, with coefficients in the pullback
`(θ ∘ φ)^* 𝓕` of a DG local system `𝓕` on `(Y, y₀)`, to the DG Morse complex `𝓕 ⊗ ⟨Crit f₁⟩` of
`S₁` for `θ`. It is the pullback isomorphism to the DG Morse complex for `θ ∘ φ ∘ θM`, followed by
the continuation map of the homotopy from `θ ∘ φ ∘ θM` to `θ ∘ φ` that `H` induces, with the marked
homotopy `TH`, and by the continuation map along `φ` of the continuation chain system `T`. -/
def dgMorseComplexDirectMap (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplex hf₀ hdense₀ hθM hc₀ S₀
        ((DGLocalSystem.pullback R (θ.comp φ) hx₀).obj 𝓕) ⟶
      hX₁.dgMorseComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 :=
  (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθM (θ.comp φ) hx₀ hc₀ S₀ 𝓕).hom ≫
    hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθM (θ.comp φ) hx₀)
      hθ₀ hc₀ (((ContinuousMap.Homotopy.refl (θ.comp φ)).comp H).cast rfl
        (θ.comp φ).comp_id) TH 𝓕 ≫
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕

/-- The direct map along `φ` is the composite of the pullback isomorphism, the continuation map of
the homotopy from `θ ∘ φ ∘ θM` to `θ ∘ φ` induced by `H`, and the continuation map along `φ`. -/
theorem dgMorseComplexDirectMap_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T
        𝓕 =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθM (θ.comp φ) hx₀ hc₀ S₀ 𝓕).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hθM (θ.comp φ) hx₀)
          hθ₀ hc₀ (((ContinuousMap.Homotopy.refl (θ.comp φ)).comp H).cast rfl
            (θ.comp φ).comp_id) TH 𝓕 ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 :=
  (rfl)

/-! ### Naturality in the coefficients -/

omit [Countable ι] in
/-- **The continuation map of a homotopy of collapse maps is natural in the coefficients**: it
commutes with the morphisms of DG Morse complexes induced by a morphism `α : 𝓕 ⟶ 𝓖` of DG local
systems. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexCollapseHom {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁)
    {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (α : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hψ₀ hc₀ S₀).map α ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ hψ₀ hψ₁ hc₀ K TH 𝓖 =
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ hψ₀ hψ₁ hc₀ K TH 𝓕 ≫
        (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hψ₁ hc₀ S₀).map α := by
  rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def, dgMorseComplexFunctor_map,
    dgMorseComplexFunctor_map]
  exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _
    (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀ hψ₁ hc₀ K TH) α).symm

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation map along `φ` is natural in the coefficients**: it commutes with the
morphisms of DG Morse complexes induced by a morphism `α : 𝓕 ⟶ 𝓖` of DG local systems. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexContinuationHom
    {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (α : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).map α ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓖 =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 ≫
        (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map α := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def,
    dgMorseComplexFunctor_map, dgMorseComplexFunctor_map]
  exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T) α).symm

/-- **The direct map is natural in the coefficients**: for a morphism `α : 𝓕 ⟶ 𝓖` of DG local
systems on `(Y, y₀)`, the direct maps along `φ` with coefficients `𝓕` and `𝓖` commute with the
morphisms of DG Morse complexes induced by `α` and by its pullback `(θ ∘ φ)^* α`. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (α : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθM hc₀ S₀).map
        ((DGLocalSystem.pullback R (θ.comp φ) hx₀).map α) ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH
          T 𝓖 =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T
          𝓕 ≫
        (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map α := by
  -- The factors of the direct map commute with the morphisms induced by `α` one at a time. The
  -- objects of the DG Morse complex functors are the DG Morse complexes only after unfolding the
  -- functors, so the three squares are combined by `Category.assoc` rather than by rewriting.
  have hP : (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθM hc₀ S₀).map
        ((DGLocalSystem.pullback R (θ.comp φ) hx₀).map α) ≫
        (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθM (θ.comp φ) hx₀ hc₀ S₀ 𝓖).hom =
      (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hθM (θ.comp φ) hx₀ hc₀ S₀ 𝓕).hom ≫
        (hX₀.dgMorseComplexFunctor hf₀ hdense₀
          (comp_apply_criticalPoints_eq hθM (θ.comp φ) hx₀) hc₀ S₀).map α := by
    have h :=
      (hX₀.dgMorseComplexFunctorPullbackIso hf₀ hdense₀ hθM (θ.comp φ) hx₀ hc₀ S₀).hom.naturality α
    simp only [Functor.comp_map, ← Iso.app_hom, dgMorseComplexFunctorPullbackIso_app] at h
    exact h
  have hC := hX₀.dgMorseComplexFunctor_map_comp_dgMorseComplexCollapseHom hf₀ hc₀ hdense₀ TH
    (comp_apply_criticalPoints_eq hθM (θ.comp φ) hx₀) hθ₀
    (((ContinuousMap.Homotopy.refl (θ.comp φ)).comp H).cast rfl (θ.comp φ).comp_id) α
  have hK := hX₀.dgMorseComplexFunctor_map_comp_dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T α
  exact ((Category.assoc _ _ _).symm.trans (eq_whisker hP _)).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker hC _).trans ((Category.assoc _ _ _).trans (whisker_eq _ hK))))).trans <|
    (whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- **The direct map as a natural transformation**: the direct maps along `φ` form a natural
transformation from the DG Morse complex functor of `M`, precomposed with the pullback along
`θ ∘ φ`, to the DG Morse complex functor of `M'`. -/
def dgMorseComplexDirectMapNatTrans :
    DGLocalSystem.pullback.{uM} R (θ.comp φ) hx₀ ⋙
        hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθM hc₀ S₀ ⟶
      hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁ where
  app 𝓕 :=
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T 𝓕
  naturality _ _ α :=
    hX₀.dgMorseComplexFunctor_map_comp_dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T α

/-- The components of `dgMorseComplexDirectMapNatTrans` are the direct maps. -/
@[simp]
theorem dgMorseComplexDirectMapNatTrans_app (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX₀.dgMorseComplexDirectMapNatTrans φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀
        H TH T).app 𝓕 =
      hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T
        𝓕 :=
  (rfl)

/-! ### Naturality of the continuation maps in the target -/

section Target

variable {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'} (g : C(Y, Y')) (hg : g y₀ = y₁)

omit [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The evaluation of the continuation spaces is natural in the target**: evaluating the
continuation configurations along `φ` through `g ∘ θ` is evaluating them through `θ` and then
applying `Ωg`. -/
theorem morseContinuationEvaluation_comp (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθ₀ g hg)
        (comp_apply_criticalPoints_eq hθ₁ g hg) p r =
      (MooreLoopSpace.map g hg).toContinuousMap.comp
        (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p r) :=
  ContinuousMap.ext fun _ ↦ MooreLoopSpace.ext <| by
    rw [toMoorePath_morseContinuationEvaluation, ContinuousMap.comp_apply]
    simp only [ContinuousMap.coe_mk, ContinuousMonoidHom.coe_toMonoidHom, OneHom.toFun_eq_coe,
      MonoidHom.toOneHom_coe, MonoidHom.coe_ofClass, MooreLoopSpace.toMoorePath_map]
    rw [toMoorePath_morseContinuationEvaluation, MoorePath.map_map]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation cocycle along `φ` is natural in the target**: its entries for `g ∘ θ` are
the images of its entries for `θ` under `C_*(Ωg)`. -/
theorem loopChainMap_morseContinuationCocycle_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (y : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainMap R g hg
        ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          T).ν x y) =
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g.comp θ)
        (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθ₀ g hg)
        (comp_apply_criticalPoints_eq hθ₁ g hg) T).ν x y := by
  rw [morseContinuationCocycle_ν, morseContinuationCocycle_ν, loopChainMap_cubicalChainSumMap,
    hX₀.morseContinuationEvaluation_comp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ g hg]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **The continuation map along `φ` commutes with the pulled-back DG Morse complexes**: the
continuation maps along `φ` for `θ`, with coefficients in `g^* 𝓖`, and for `g ∘ θ`, with
coefficients in `𝓖`, correspond under `dgMorseComplexPullbackIso` on `M` and on `M'`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ (θ := θ.comp φ) hθ₀ g hg hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (θ := g.comp θ) (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθ₀ g hg)
          (comp_apply_criticalPoints_eq hθ₁ g hg) T 𝓖 =
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
          ((DGLocalSystem.pullback R g hg).obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ₁ g hg hc₁ S₁ 𝓖).hom := by
  rw [dgMorseComplexContinuationHom_def, dgMorseComplexContinuationHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ (θ := θ.comp φ) hθ₀ g hg
    hc₀ S₀ hX₁ hf₁ hdense₁ hθ₁ hc₁ S₁ _ _
    (hX₀.loopChainMap_morseContinuationCocycle_ν φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
      T g hg) 𝓖

end Target

/-! ### Naturality of the direct map in the target -/

section Target

variable {Y' : Type v} [TopologicalSpace Y'] {y₁ : Y'} (g : C(Y, Y')) (hg : g y₀ = y₁)

omit [Countable ι] in
/-- **The continuation cocycle of a homotopy of collapse maps is natural in the target**: if the
homotopy `K'` is `K` followed by `g`, the entries of the continuation cocycle of `K'` are the images
of those of `K` under `C_*(Ωg)`. -/
theorem loopChainMap_barraudCorneaCollapseCocycle_ν {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁) {ψ₀' ψ₁' : C(M, Y')}
    (hψ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀' x = y₁)
    (hψ₁' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁' x = y₁) {K' : ψ₀'.Homotopy ψ₁'}
    (hK : ∀ p, K' p = g (K p)) (x y : criticalPoints 𝓘(ℝ, E) f₀) :
    loopChainMap R g hg
        ((hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀ hψ₁ hc₀ K TH).ν x y) =
      (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ hψ₀' hψ₁' hc₀ K' TH).ν x y := by
  rw [barraudCorneaCollapseCocycle_ν, barraudCorneaCollapseCocycle_ν, map_add,
    loopChainMap_cubicalChainSumMap, markedLoopEvaluation_comp _ _ hψ₀ hψ₁ K g hg hψ₀' hψ₁' hK,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hxy
  · subst hxy
    rw [loopChainMap_cubicalChainPoint, K.map_mooreTrackLoop g hK hg]
  · rw [map_zero]

omit [Countable ι] in
/-- **The continuation map of a homotopy of collapse maps commutes with the pulled-back DG Morse
complexes**: if the homotopy `K'` from `g ∘ ψ₀` to `g ∘ ψ₁` is `K` followed by `g`, the
continuation maps of `K`, with coefficients in `g^* 𝓖`, and of `K'`, with coefficients in `𝓖`,
correspond under `dgMorseComplexPullbackIso`. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom {ψ₀ ψ₁ : C(M, Y)}
    (hψ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₀ x = y₀)
    (hψ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ₁ x = y₀) (K : ψ₀.Homotopy ψ₁)
    {K' : (g.comp ψ₀).Homotopy (g.comp ψ₁)} (hK : ∀ p, K' p = g (K p))
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₀ g hg hc₀ S₀ 𝓖).hom ≫
        hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ (comp_apply_criticalPoints_eq hψ₀ g hg)
          (comp_apply_criticalPoints_eq hψ₁ g hg) hc₀ K' TH 𝓖 =
      hX₀.dgMorseComplexCollapseHom hf₀ hdense₀ hψ₀ hψ₁ hc₀ K TH
          ((DGLocalSystem.pullback R g hg).obj 𝓖) ≫
        (hX₀.dgMorseComplexPullbackIso hf₀ hdense₀ hψ₁ g hg hc₀ S₀ 𝓖).hom := by
  rw [dgMorseComplexCollapseHom_def, dgMorseComplexCollapseHom_def]
  exact hX₀.dgMorseComplexPullbackIso_hom_comp_continuationHom hf₀ hdense₀ hψ₀ g hg hc₀ S₀ hX₀ hf₀
    hdense₀ hψ₁ hc₀ S₀ _ _
    (hX₀.loopChainMap_barraudCorneaCollapseCocycle_ν hf₀ hc₀ hdense₀ TH g hg hψ₀ hψ₁ K _ _ hK) 𝓖

/-- **The direct map is natural in the target**: for a based map `g : (Y, y₀) → (Y', y₁)` and a DG
local system `𝓖` on `(Y', y₁)`, the direct map along `φ` for `θ`, with coefficients in `g^* 𝓖`,
followed by the pullback isomorphism on `M'`, is the direct map along `φ` for `g ∘ θ`, with
coefficients in `𝓖`, preceded by the composition isomorphism of the pullbacks along `θ ∘ φ` and
`g`. -/
theorem dgMorseComplexDirectMap_comp_dgMorseComplexPullbackIso_hom
    (𝓖 : DGLocalSystem.{uM} Y' y₁ R) :
    hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ hθM hx₀ H TH T
          ((DGLocalSystem.pullback R g hg).obj 𝓖) ≫
        (hX₁.dgMorseComplexPullbackIso hf₁ hdense₁ hθ₁ g hg hc₁ S₁ 𝓖).hom =
      (hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθM hc₀ S₀).map
          ((DGLocalSystem.pullbackComp R g (θ.comp φ) hg hx₀).inv.app 𝓖) ≫
        hX₀.dgMorseComplexDirectMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ (θ := g.comp θ)
          (comp_apply_criticalPoints_eq (θ := θ.comp φ) hθ₀ g hg)
          (comp_apply_criticalPoints_eq hθ₁ g hg) hθM (by rw [ContinuousMap.comp_apply, hx₀, hg]) H
          TH T 𝓖 := by
  have hK := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T g hg 𝓖
  have hC := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexCollapseHom hf₀ hc₀ hdense₀ TH g
    hg (comp_apply_criticalPoints_eq hθM (θ.comp φ) hx₀) hθ₀
    (((ContinuousMap.Homotopy.refl (θ.comp φ)).comp H).cast rfl (θ.comp φ).comp_id)
    (K' := (((ContinuousMap.Homotopy.refl ((g.comp θ).comp φ)).comp H).cast rfl
      ((g.comp θ).comp φ).comp_id)) (fun _ ↦ rfl) 𝓖
  have hP := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexPullbackIso_hom hf₀ hdense₀ hθM
    (θ.comp φ) hx₀ hc₀ S₀ g hg 𝓖
  rw [dgMorseComplexDirectMap_def, dgMorseComplexDirectMap_def, Category.assoc, Category.assoc,
    ← hK, ← reassoc_of% hC, reassoc_of% hP]
  -- The two sides differ in the bracketing and in writing `(g ∘ θ) ∘ φ` for `g ∘ (θ ∘ φ)`.
  exact Category.assoc _ _ _

end Target

end IsAdaptedPseudoGradient

end TauCeti
