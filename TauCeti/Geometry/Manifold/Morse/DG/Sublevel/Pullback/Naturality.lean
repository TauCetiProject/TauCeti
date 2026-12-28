/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Pullback

/-!
# Naturality and invariance of the cochain pullbacks of sublevel pairs

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds which maps the sublevel
`{f₀ ≤ a}` of a Morse function on `M` into the sublevel `{f₁ ≤ b}` of a Morse function on `M'`. The
DG Morse cochain pullback of `φ` restricts to the cochains relative to the sublevels and descends to
the cochains of the sublevels, which gives the cochain pullbacks of the pairs
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainPullbackHom`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainPullbackHom`)

`C^*(M', {f₁ ≤ b}; 𝓕) → C^*(M, {f₀ ≤ a}; g^* 𝓕)` and `C^*({f₁ ≤ b}; 𝓕) → C^*({f₀ ≤ a}; g^* 𝓕)`.

This file proves for them the two laws which the cochain pullback of `φ` itself satisfies
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom_naturality`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHomHomotopy`).

**Naturality in the coefficients.** Both pullbacks commute with the morphisms of cochain complexes
induced by a morphism of DG local systems and by its pullback along `g`, so each of them is a
natural transformation of functors of the coefficients. The pullback relative to the sublevels goes
from the functor `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplexFunctor` of
`f₁` at the level `b` to the same functor of `f₀` at the level `a`, precomposed with the pullback of
DG local systems along `g`. The pullback of the sublevels goes from the functor
`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplexFunctor` of `f₁` at the level `b` to
the same functor of `f₀` at the level `a`, again precomposed with the pullback along `g`.

**Independence of the continuation chain system.** Let `T` and `T'` be two continuation chain
systems along `φ`, joined by a parametrized chain system on the constant homotopy at `φ`. The
parametrized spaces of continuation trajectories from the sublevel `{f₀ ≤ a}` to the critical points
of `f₁` above `b` are empty
(`TauCeti.IsAdaptedPseudoGradient.isEmpty_morseParametrizedSpace_of_mapsTo`), so the parametrized
cochain cocycle joining the cochain continuation cocycles of `T` and `T'` never runs from the
critical points above `b` to the sublevel `{f₀ ≤ a}`
(`morseDirectCochainParametrizedCocycle_h_eq_zero_of_mapsTo`). It therefore restricts to both sides
of the levels, and the pullbacks of pairs built from `T` and from `T'` are chain homotopic and agree
in cohomology.

These are the cochain-level laws from which those of the Umkehr maps of sublevel pairs follow by
Poincaré–Lefschetz duality.

The names without namespace are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main definitions

* `dgMorseStrictSuperlevelCochainComplexFunctorPullbackHom`,
  `dgMorseSublevelCochainComplexFunctorPullbackHom`: the cochain pullbacks of pairs as natural
  transformations.
* `morseDirectCochainStrictSuperlevelParametrizedCocycle`,
  `morseDirectCochainSublevelParametrizedCocycle`: the restrictions of the parametrized cochain
  cocycle to the two sides of the levels.
* `dgMorseStrictSuperlevelCochainPullbackHomHomotopy`, `dgMorseSublevelCochainPullbackHomHomotopy`:
  the chain homotopies between the cochain pullbacks of pairs of two continuation chain systems.

## Main results

* `dgMorseStrictSuperlevelCochainPullbackHom_naturality`,
  `dgMorseSublevelCochainPullbackHom_naturality`: the cochain pullbacks of pairs are natural in the
  coefficients.
* `homologyMap_dgMorseStrictSuperlevelCochainPullbackHom_eq`,
  `homologyMap_dgMorseSublevelCochainPullbackHom_eq`: in cohomology they do not depend on the
  continuation chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 6 and 9 (continuation maps and cochain pullbacks).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Pullback

universe u v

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-! ### Naturality in the coefficients -/

open ContinuationCocycle in
/-- **The cochain pullback relative to the sublevels is natural in the coefficients**: for a
morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of cochain
complexes induced by `ψ` on the source and by its pullback `g^* ψ` on the target. -/
@[reassoc]
theorem dgMorseStrictSuperlevelCochainPullbackHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX₁.dgMorseStrictSuperlevelCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b).map ψ ≫
      hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓖 =
    hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕 ≫
      (hX₀.dgMorseStrictSuperlevelCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a).map
        ((DGLocalSystem.pullback R g hg).map ψ) := by
  rw [dgMorseStrictSuperlevelCochainPullbackHom_def, dgMorseStrictSuperlevelCochainPullbackHom_def]
  -- The goal is stated through the coefficient functors and `(DGLocalSystem.pullback R g hg).map`,
  -- the lemmas through `twistedCochainComplexMap` and `(DGRightModuleCat.restrictScalars _).map`;
  -- the two agree only after unfolding the functors, so `rw` cannot rewrite with the lemmas in
  -- the goal, and the steps are chained as terms.
  refine (continuationHom_twistedCochainComplexMap_assoc _ _ _ ψ _).symm.trans
    ((whisker_eq _ (continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_naturality
      _ _ ψ)).trans ?_)
  exact ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

/-- **The cochain pullbacks relative to the sublevels as a natural transformation** from the functor
`𝓕 ↦ C^*(M', {f₁ ≤ b}; 𝓕)` to the functor `𝓕 ↦ C^*(M, {f₀ ≤ a}; g^* 𝓕)`, which is the functor
`C^*(M, {f₀ ≤ a}; ·)` precomposed with the pullback of DG local systems along `g`. -/
def dgMorseStrictSuperlevelCochainComplexFunctorPullbackHom :
    hX₁.dgMorseStrictSuperlevelCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b ⟶
      DGLocalSystem.pullback R g hg ⋙
        hX₀.dgMorseStrictSuperlevelCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a where
  app 𝓕 := hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T hφ 𝓕
  naturality _ _ ψ := hX₀.dgMorseStrictSuperlevelCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ

@[simp]
theorem dgMorseStrictSuperlevelCochainComplexFunctorPullbackHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSuperlevelCochainComplexFunctorPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ).app 𝓕 =
      hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

open ContinuationCocycle in
/-- **The cochain pullback of the sublevels is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of cochain complexes
induced by `ψ` on the source and by its pullback `g^* ψ` on the target. -/
@[reassoc]
theorem dgMorseSublevelCochainPullbackHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₁.dgMorseSublevelCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b).map ψ ≫
      hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓖 =
    hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕 ≫
      (hX₀.dgMorseSublevelCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a).map
        ((DGLocalSystem.pullback R g hg).map ψ) := by
  rw [dgMorseSublevelCochainPullbackHom_def, dgMorseSublevelCochainPullbackHom_def]
  -- The goal is stated through the coefficient functors and `(DGLocalSystem.pullback R g hg).map`,
  -- the lemmas through `twistedCochainComplexMap` and `(DGRightModuleCat.restrictScalars _).map`;
  -- the two agree only after unfolding the functors, so `rw` cannot rewrite with the lemmas in
  -- the goal, and the steps are chained as terms.
  refine (continuationHom_twistedCochainComplexMap_assoc _ _ _ ψ _).symm.trans
    ((whisker_eq _ (continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_naturality
      _ _ ψ)).trans ?_)
  exact ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

/-- **The cochain pullbacks of the sublevels as a natural transformation** from the functor
`𝓕 ↦ C^*({f₁ ≤ b}; 𝓕)` to the functor `𝓕 ↦ C^*({f₀ ≤ a}; g^* 𝓕)`, which is the functor
`C^*({f₀ ≤ a}; ·)` precomposed with the pullback of DG local systems along `g`. -/
def dgMorseSublevelCochainComplexFunctorPullbackHom :
    hX₁.dgMorseSublevelCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b ⟶
      DGLocalSystem.pullback R g hg ⋙
        hX₀.dgMorseSublevelCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a where
  app 𝓕 := hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T hφ 𝓕
  naturality _ _ ψ := hX₀.dgMorseSublevelCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
    hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ

@[simp]
theorem dgMorseSublevelCochainComplexFunctorPullbackHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseSublevelCochainComplexFunctorPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ).app 𝓕 =
      hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

/-! ### Independence of the continuation chain system -/

variable {T} {T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')

/-- **The strict superlevel parametrized cochain cocycle**: the restriction of
`morseDirectCochainParametrizedCocycle` to the critical points above `b` and above `a`, a
parametrized cocycle between the restrictions of the cochain continuation cocycles of `T` and of
`T'`. -/
def morseDirectCochainStrictSuperlevelParametrizedCocycle :=
  (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm η).restrictSubcomplex {z | b < f₁ z}
      (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₁ hdense₁ hθ hc₁ S₁ b)
      {x | a < f₀ x}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero
        (loopChainMap R g hg)
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀ a))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hz (not_lt.1 hx))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ hz (not_lt.1 hx))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainParametrizedCocycle_h_eq_zero_of_mapsTo φ hX₁ h₀ h₁
        hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm η hφ hz (not_lt.1 hx))

@[simp]
theorem morseDirectCochainStrictSuperlevelParametrizedCocycle_h
    (z : {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z})
    (x : {x : criticalPoints 𝓘(ℝ, E) f₀ | a < f₀ x}) :
    (hX₀.morseDirectCochainStrictSuperlevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).h z x =
      (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm η).h z x :=
  ParametrizedCocycle.restrictSubcomplex_h ..

/-- **The cochain pullback relative to the sublevels does not depend on the continuation chain
system, up to chain homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a
parametrized chain system `η` on the constant homotopy at `φ`, give chain homotopic pullbacks, by
the homotopy of `morseDirectCochainStrictSuperlevelParametrizedCocycle`. -/
def dgMorseStrictSuperlevelCochainPullbackHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T' hφ 𝓕)
      (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕) :=
  ((Homotopy.ofEq (hX₀.dgMorseStrictSuperlevelCochainPullbackHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)).trans
    (((hX₀.morseDirectCochainStrictSuperlevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).homotopy 𝓕.isDGRightModule).compRight _)).trans
    (Homotopy.ofEq (hX₀.dgMorseStrictSuperlevelCochainPullbackHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm)

/-- The components of the chain homotopy between the cochain pullbacks relative to the sublevels of
`T'` and of `T` are those of the homotopy of the restricted parametrized cochain cocycle, followed
by the identification of the pulled-back coefficients. -/
@[simp]
theorem dgMorseStrictSuperlevelCochainPullbackHomHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) (i j : ℤ) :
    (hX₀.dgMorseStrictSuperlevelCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η 𝓕).hom i j =
      ((hX₀.morseDirectCochainStrictSuperlevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).homotopy 𝓕.isDGRightModule).hom i j ≫
        ((ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
            ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map
              (loopChainMap R g hg) {x | a < f₀ x} _)).continuationHom 𝓕.isDGRightModule).f j ≫
          (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | a < f₀ x}
            ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero
              (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ hθ₀ hc₀ S₀
                a))).twistedCochainComplexRestrictScalarsObjIso
            (loopChainMap R g hg) 𝓕).inv.f j := by
  -- The two equalities unfolding the pullbacks contribute zero homotopies. The last step uses
  -- `Homotopy.trans_hom`, `Homotopy.ofEq_hom` and `Homotopy.compRight_hom` by definition: the
  -- homotopy is between maps of `dgMorseStrictSuperlevelCochainComplex`, its pieces between maps of
  -- `twistedCochainComplex`, and the two agree only after unfolding, so neither `rw` nor `simp`
  -- can apply these lemmas in the goal.
  rw [← HomologicalComplex.comp_f]
  exact (add_zero _).trans (zero_add _)

include η in
/-- **The cochain pullback relative to the sublevels does not depend on the continuation chain
system in cohomology**: two continuation chain systems along `φ`, joined by a parametrized chain
system on the constant homotopy at `φ`, induce the same map on the cohomology relative to the
sublevels in every degree. -/
theorem homologyMap_dgMorseStrictSuperlevelCochainPullbackHom_eq (𝓕 : DGLocalSystem Y y₀ R)
    (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕) n =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) n :=
  (hX₀.dgMorseStrictSuperlevelCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm hφ η 𝓕).homologyMap_eq n

/-- **The sublevel parametrized cochain cocycle**: the restriction of
`morseDirectCochainParametrizedCocycle` to the critical points at or below `b` and at or below `a`,
a parametrized cocycle between the restrictions of the cochain continuation cocycles of `T` and of
`T'`. -/
def morseDirectCochainSublevelParametrizedCocycle :=
  (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm η).restrictQuotient {z | f₁ z ≤ b}
      (hX₁.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₁ hdense₁ hθ hc₁ S₁ b)
      {x | f₀ x ≤ a}
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map_m_eq_zero_of_forall_eq_zero'
        (loopChainMap R g hg)
        (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀ a))
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hz) hx)
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainCocycle_ν_eq_zero_of_mapsTo φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ (not_le.1 hz) hx)
      (fun _ _ hz hx ↦ hX₀.morseDirectCochainParametrizedCocycle_h_eq_zero_of_mapsTo φ hX₁ h₀ h₁
        hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm η hφ (not_le.1 hz) hx)

@[simp]
theorem morseDirectCochainSublevelParametrizedCocycle_h
    (z : {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b})
    (x : {x : criticalPoints 𝓘(ℝ, E) f₀ | f₀ x ≤ a}) :
    (hX₀.morseDirectCochainSublevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).h z x =
      (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm η).h z x :=
  ParametrizedCocycle.restrictQuotient_h ..

/-- **The cochain pullback of the sublevels does not depend on the continuation chain system, up to
chain homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized
chain system `η` on the constant homotopy at `φ`, give chain homotopic pullbacks, by the homotopy of
`morseDirectCochainSublevelParametrizedCocycle`. -/
def dgMorseSublevelCochainPullbackHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T' hφ 𝓕)
      (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕) :=
  ((Homotopy.ofEq (hX₀.dgMorseSublevelCochainPullbackHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)).trans
    (((hX₀.morseDirectCochainSublevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).homotopy 𝓕.isDGRightModule).compRight _)).trans
    (Homotopy.ofEq (hX₀.dgMorseSublevelCochainPullbackHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm)

/-- The components of the chain homotopy between the cochain pullbacks of the sublevels of `T'` and
of `T` are those of the homotopy of the restricted parametrized cochain cocycle, followed by the
identification of the pulled-back coefficients. -/
@[simp]
theorem dgMorseSublevelCochainPullbackHomHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) (i j : ℤ) :
    (hX₀.dgMorseSublevelCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθ₀ hθφ hθ g hg H Tm hφ η 𝓕).hom i j =
      ((hX₀.morseDirectCochainSublevelParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η).homotopy 𝓕.isDGRightModule).hom i j ≫
        ((ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
            ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict_map
              (loopChainMap R g hg) {x | f₀ x ≤ a} _)).continuationHom 𝓕.isDGRightModule).f j ≫
          (((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).restrict {x | f₀ x ≤ a}
            ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mul_eq_zero_of_forall_eq_zero'
              (hX₀.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ hθ₀ hc₀ S₀
                a))).twistedCochainComplexRestrictScalarsObjIso
            (loopChainMap R g hg) 𝓕).inv.f j := by
  -- The two equalities unfolding the pullbacks contribute zero homotopies. The last step uses
  -- `Homotopy.trans_hom`, `Homotopy.ofEq_hom` and `Homotopy.compRight_hom` by definition: the
  -- homotopy is between maps of `dgMorseSublevelCochainComplex`, its pieces between maps of
  -- `twistedCochainComplex`, and the two agree only after unfolding, so neither `rw` nor `simp`
  -- can apply these lemmas in the goal.
  rw [← HomologicalComplex.comp_f]
  exact (add_zero _).trans (zero_add _)

include η in
/-- **The cochain pullback of the sublevels does not depend on the continuation chain system in
cohomology**: two continuation chain systems along `φ`, joined by a parametrized chain system on the
constant homotopy at `φ`, induce the same map on the cohomology of the sublevels in every
degree. -/
theorem homologyMap_dgMorseSublevelCochainPullbackHom_eq (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T' hφ 𝓕) n =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T hφ 𝓕) n :=
  (hX₀.dgMorseSublevelCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm hφ η 𝓕).homologyMap_eq n

end Pullback

end IsAdaptedPseudoGradient

end TauCeti
