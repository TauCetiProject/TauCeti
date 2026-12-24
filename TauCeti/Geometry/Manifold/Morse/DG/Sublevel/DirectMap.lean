/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Identity
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# The DG Morse direct map of sublevel pairs

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds, `f₀` and `f₁` Morse
functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients, and `a`, `b` real numbers such
that `φ` maps the strict sublevel `{f₀ < a}` into the strict sublevel `{f₁ < b}`. This file shows
that the DG Morse direct map `φ_* : C_*(M; g^* 𝓕) → C_*(M'; 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) is a map of the pairs
`(M, {f₀ < a}) → (M', {f₁ < b})`: it restricts to the chains of the strict sublevels and descends to
the chains relative to them, compatibly with the short exact sequences of the two pairs.

**Levels.** The continuation cocycle of the direct map
(`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`) has no entry from a critical point `x` with
`f₀ x < a` to a critical point `z` with `b ≤ f₁ z`
(`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt`). So it restricts to
the critical points below the levels, which span the strict sublevel complexes, and to those at or
above them, which span the superlevel complexes. This gives

* the **direct map of strict sublevels** `C_*({f₀ < a}; g^* 𝓕) → C_*({f₁ < b}; 𝓕)`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexDirectHom`);
* the **direct map of superlevels**, relative to the strict sublevels,
  `C_*(M, {f₀ < a}; g^* 𝓕) → C_*(M', {f₁ < b}; 𝓕)`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexDirectHom`).

Each is the direct map of twisted complexes of a restricted continuation cocycle
(`TauCeti.ContinuationCocycle.directHom`), as the direct map itself is
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_eq_directHom`), so their compatibilities
are those of direct maps of twisted complexes with subcomplexes and quotient complexes. The three
maps form a morphism of the short exact sequences of the two pairs
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexDirectHom`), and commute with
the connecting maps of the homology long exact sequences
(`TauCeti.IsAdaptedPseudoGradient.δ_comp_homologyMap_dgMorseStrictSublevelComplexDirectHom`).

No regularity of `a` and `b` is assumed. The cochain pullbacks of
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Pullback` are maps of the pairs `(M, {f₀ ≤ a})` and
`(M', {f₁ ≤ b})` of closed sublevels instead, the pairs on which the sublevel DG Morse cochain
complexes are defined, while the chain complexes are defined on strict sublevels; for regular values
the two kinds of pairs have the same critical points.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexDirectHom`, `dgMorseSuperlevelComplexDirectHom`: the direct maps of
  strict sublevels and of superlevels.
* `dgMorseStrictSublevelComplexFunctorDirectHom`, `dgMorseSuperlevelComplexFunctorDirectHom`: these
  maps as natural transformations of functors of the DG local system.
* `dgMorseStrictSublevelShortComplexDirectHom`: the morphism of the short exact sequences of the two
  pairs.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexDirectHom`,
  `dgMorseComplexDirectHom_comp_dgMorseStrictSublevelShortComplex_g`: the direct maps of pairs
  commute with the inclusions and the projections.
* `δ_comp_homologyMap_dgMorseStrictSublevelComplexDirectHom`: they commute with the connecting maps
  of the homology long exact sequences of the pairs.
* `IsMorseSmale.quasiIso_dgMorseStrictSublevelComplexDirectHom_id`,
  `IsMorseSmale.quasiIso_dgMorseSuperlevelComplexDirectHom_id`: the direct maps of pairs along the
  identity of `M` are quasi-isomorphisms when the diagonal chains of the continuation chain system
  `T` have unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 6 and 9 (continuation maps and direct maps).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

/-! ### The direct maps of strict sublevels and of superlevels -/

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m < a} {m | f₁ m < b})

/-- **The direct map of strict sublevels.** If `φ` maps `{f₀ < a}` into `{f₁ < b}`, the direct map
restricts to the strict sublevel DG Morse complexes,
`C_*({f₀ < a}; g^* 𝓕) → C_*({f₁ < b}; 𝓕)`: it is the direct map of the restriction of the
continuation cocycle `morseDirectCocycle` to the critical points below `a` and below `b`. -/
def dgMorseStrictSublevelComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSublevelComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseStrictSublevelComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 :=
  ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).restrictSubcomplex {x | f₀ x < a}
      (hX₀.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ _ hc₀ S₀ a) {z | f₁ z < b}
      (hX₁.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₁ hdense₁ hθ hc₁ S₁ b)
      fun _ _ hx hz ↦ hX₀.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hx (not_lt.1 hz)).directHom (loopChainMap R g hg)
    (TwistingCocycle.map_restrict_eq _
      (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀) _ _ _) 𝓕

/-- **The direct map of superlevels**, relative to the strict sublevels. If `φ` maps `{f₀ < a}` into
`{f₁ < b}`, the direct map descends to the superlevel DG Morse complexes, the chains relative to the
strict sublevels, `C_*(M, {f₀ < a}; g^* 𝓕) → C_*(M', {f₁ < b}; 𝓕)`: it is the direct map of the
restriction of the continuation cocycle `morseDirectCocycle` to the critical points at or above `a`
and at or above `b`. -/
def dgMorseSuperlevelComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseSuperlevelComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseSuperlevelComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 :=
  ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).restrictQuotient {x | a ≤ f₀ x}
      (hX₀.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ _ hc₀ S₀ a) {z | b ≤ f₁ z}
      (hX₁.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁ hdense₁ hθ hc₁ S₁ b)
      fun _ _ hx hz ↦ hX₀.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hx) hz).directHom (loopChainMap R g hg)
    (TwistingCocycle.map_restrict_eq _
      (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀) _ _ _) 𝓕

/-- The direct map of strict sublevels is the direct map of twisted complexes of the restriction of
`morseDirectCocycle` to the critical points below `a` and below `b`. -/
theorem dgMorseStrictSublevelComplexDirectHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hφ 𝓕 =
      ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).restrictSubcomplex {x | f₀ x < a}
          (hX₀.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₀ hdense₀ _ hc₀ S₀ a)
          {z | f₁ z < b}
          (hX₁.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₁ hdense₁ hθ hc₁ S₁ b)
          fun _ _ hx hz ↦ hX₀.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ hx (not_lt.1 hz)).directHom
        (loopChainMap R g hg) (TwistingCocycle.map_restrict_eq _
          (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀) _ _ _) 𝓕 :=
  (rfl)

/-- The direct map of superlevels is the direct map of twisted complexes of the restriction of
`morseDirectCocycle` to the critical points at or above `a` and at or above `b`. -/
theorem dgMorseSuperlevelComplexDirectHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hφ 𝓕 =
      ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T).restrictQuotient {x | a ≤ f₀ x}
          (hX₀.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₀ hdense₀ _ hc₀ S₀ a)
          {z | b ≤ f₁ z}
          (hX₁.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁ hdense₁ hθ hc₁ S₁ b)
          fun _ _ hx hz ↦ hX₀.morseDirectCocycle_ν_eq_zero_of_mapsTo_lt φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (not_le.1 hx) hz).directHom
        (loopChainMap R g hg) (TwistingCocycle.map_restrict_eq _
          (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ g hg hc₀ S₀) _ _ _) 𝓕 :=
  (rfl)

/-- **The direct map of strict sublevels is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the maps induced by `g^* ψ` and by
`ψ`. -/
@[reassoc]
theorem dgMorseStrictSublevelComplexDirectHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseStrictSublevelComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a).map
          ((DGLocalSystem.pullback R g hg).map ψ) ≫
        hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T hφ 𝓖 =
      hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕 ≫
        (hX₁.dgMorseStrictSublevelComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b).map ψ := by
  rw [dgMorseStrictSublevelComplexFunctor_map, dgMorseStrictSublevelComplexFunctor_map,
    dgMorseStrictSublevelComplexDirectHom_def, dgMorseStrictSublevelComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the abbreviation `DGRightModuleCat.restrictScalars`.
  exact ContinuationCocycle.directHom_naturality _ _ _ ψ

/-- **The direct map of superlevels is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of
DG local systems on `(Y, y₀)`, it commutes with the maps induced by `g^* ψ` and by `ψ`. -/
@[reassoc]
theorem dgMorseSuperlevelComplexDirectHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseSuperlevelComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a).map
          ((DGLocalSystem.pullback R g hg).map ψ) ≫
        hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hφ 𝓖 =
      hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hφ 𝓕 ≫
        (hX₁.dgMorseSuperlevelComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b).map ψ := by
  rw [dgMorseSuperlevelComplexFunctor_map, dgMorseSuperlevelComplexFunctor_map,
    dgMorseSuperlevelComplexDirectHom_def, dgMorseSuperlevelComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the abbreviation `DGRightModuleCat.restrictScalars`.
  exact ContinuationCocycle.directHom_naturality _ _ _ ψ

/-- **The direct maps of strict sublevels as a natural transformation** of functors of the DG local
system. -/
def dgMorseStrictSublevelComplexFunctorDirectHom :
    DGLocalSystem.pullback R g hg ⋙
        hX₀.dgMorseStrictSublevelComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a ⟶
      hX₁.dgMorseStrictSublevelComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b where
  app 𝓕 := hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T hφ 𝓕
  naturality _ _ ψ := hX₀.dgMorseStrictSublevelComplexDirectHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
    hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ

@[simp]
theorem dgMorseStrictSublevelComplexFunctorDirectHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelComplexFunctorDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθ₀ hθφ hθ g hg H Tm T hφ).app 𝓕 =
      hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

/-- **The direct maps of superlevels as a natural transformation** of functors of the DG local
system. -/
def dgMorseSuperlevelComplexFunctorDirectHom :
    DGLocalSystem.pullback R g hg ⋙ hX₀.dgMorseSuperlevelComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ a ⟶
      hX₁.dgMorseSuperlevelComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ b where
  app 𝓕 := hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
    hθ g hg H Tm T hφ 𝓕
  naturality _ _ ψ := hX₀.dgMorseSuperlevelComplexDirectHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ

@[simp]
theorem dgMorseSuperlevelComplexFunctorDirectHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseSuperlevelComplexFunctorDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ).app 𝓕 =
      hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hφ 𝓕 :=
  (rfl)

variable [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]

/-- **The direct map of strict sublevels is the restriction of the direct map**: the inclusion of
the strict sublevel complex of `f₀` followed by the direct map is the direct map of strict sublevels
followed by the inclusion of the strict sublevel complex of `f₁`. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexDirectHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).f ≫
        hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
            T 𝓕 =
      hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕 ≫
        (hX₁.dgMorseStrictSublevelShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).f := by
  rw [dgMorseStrictSublevelShortComplex_f, dgMorseStrictSublevelShortComplex_f,
    dgMorseComplexDirectHom_eq_directHom, dgMorseStrictSublevelComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the abbreviation `DGRightModuleCat.restrictScalars`.
  exact ContinuationCocycle.ofRestrict_continuationHom_comp_directHom ..

/-- **The direct map of superlevels is induced by the direct map**: the direct map followed by the
projection onto the superlevel complex of `f₁` is the projection onto the superlevel complex of `f₀`
followed by the direct map of superlevels. -/
@[reassoc]
theorem dgMorseComplexDirectHom_comp_dgMorseStrictSublevelShortComplex_g
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          𝓕 ≫
        (hX₁.dgMorseStrictSublevelShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).g =
      (hX₀.dgMorseStrictSublevelShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).g ≫
        hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T hφ 𝓕 := by
  rw [dgMorseStrictSublevelShortComplex_g, dgMorseStrictSublevelShortComplex_g,
    dgMorseComplexDirectHom_eq_directHom, dgMorseSuperlevelComplexDirectHom_def]
  -- `DGLocalSystem.pullback` is the abbreviation `DGRightModuleCat.restrictScalars`.
  exact ContinuationCocycle.directHom_comp_toRestrict_continuationHom ..

/-- **The direct map of a map of sublevel pairs** as a morphism of the short exact sequences
`0 → C_*({f < ·}) → C_*(M) → C_*(M, {f < ·}) → 0` of the two pairs: the direct map of strict
sublevels, the direct map and the direct map of superlevels. -/
def dgMorseStrictSublevelShortComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSublevelShortComplex hf₀ hdense₀ hθ₀ hc₀ S₀ a
        ((DGLocalSystem.pullback R g hg).obj 𝓕) ⟶
      hX₁.dgMorseStrictSublevelShortComplex hf₁ hdense₁ hθ hc₁ S₁ b 𝓕 where
  τ₁ := hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T hφ 𝓕
  τ₂ := hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T 𝓕
  τ₃ := hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
    g hg H Tm T hφ 𝓕
  comm₁₂ := (hX₀.dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm
  comm₂₃ := hX₀.dgMorseComplexDirectHom_comp_dgMorseStrictSublevelShortComplex_g φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕

@[simp]
theorem dgMorseStrictSublevelShortComplexDirectHom_τ₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₁ =
      hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexDirectHom_τ₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₂ =
      hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexDirectHom_τ₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₃ =
      hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hφ 𝓕 :=
  (rfl)

/-- **The direct maps of pairs commute with the connecting maps**: the connecting map
`H_*(M, {f₀ < a}; g^* 𝓕) → H_*({f₀ < a}; g^* 𝓕)` of the source pair followed by the direct map of
strict sublevels in homology is the direct map of superlevels followed by the connecting map of the
target pair. -/
@[reassoc]
theorem δ_comp_homologyMap_dgMorseStrictSublevelComplexDirectHom (𝓕 : DGLocalSystem Y y₀ R)
    (i j : ℤ) (hij : i + 1 = j) :
    (hX₀.dgMorseStrictSublevelShortComplex_shortExact hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).δ i j hij ≫
        HomologicalComplex.homologyMap
          (hX₀.dgMorseStrictSublevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
            hθφ hθ g hg H Tm T hφ 𝓕) j =
      HomologicalComplex.homologyMap
          (hX₀.dgMorseSuperlevelComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
            hθ g hg H Tm T hφ 𝓕) i ≫
        (hX₁.dgMorseStrictSublevelShortComplex_shortExact hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (hX₀.dgMorseStrictSublevelShortComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕) _ _ i j hij

end DirectMap

/-! ### The direct maps of the identity -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c₀ c₁ : ι → ℝ} (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₀ i ≠ f x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc₀ x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc₁ x y z) S₀ S₁)
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))
  (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0))) (a : ℝ)

include h hT

/-- **The direct map of strict sublevels along the identity is a quasi-isomorphism.** For a
continuation chain system `T` on the continuation spaces along the identity whose diagonal chains
have unit augmentation, `id_* : C_*({f < a}; g^* 𝓕) → C_*({f < a}; 𝓕)` is a quasi-isomorphism: the
restriction of the continuation cocycle to the critical points below `a` keeps the vanishing between
distinct critical points of equal index and the units on the diagonal. -/
theorem IsMorseSmale.quasiIso_dgMorseStrictSublevelComplexDirectHom_id (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseStrictSublevelComplexDirectHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (mapsTo_id {m | f m < a}) 𝓕) := by
  -- `hθ` and `mapsTo_id` are stated for `id`, not for the coercion of `ContinuousMap.id M`, so
  -- `dgMorseStrictSublevelComplexDirectHom_def` is applied up to unfolding rather than by `rw`.
  refine (ContinuationCocycle.quasiIso_directHom_iff ..).2
    (ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
      (fun p r hpr hne ↦ ?_) (fun p ↦ ?_) 𝓕.isDGRightModule)
  · rw [ContinuationCocycle.restrictSubcomplex_ν]
    exact h.morseDirectCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm
      (Int.ofNat_inj.1 hpr) (Subtype.coe_ne_coe.2 hne)
  · rw [ContinuationCocycle.restrictSubcomplex_ν]
    exact h.isUnit_loopChainToGroupAlgebra_morseDirectCocycle_id_ν_self hf hc₀ hc₁ hdense₀ hdense₁
      hθ T hθ₀ g hg H Tm p (hT p)

/-- **The direct map of superlevels along the identity is a quasi-isomorphism**, for a continuation
chain system `T` on the continuation spaces along the identity whose diagonal chains have unit
augmentation: `id_* : C_*(M, {f < a}; g^* 𝓕) → C_*(M, {f < a}; 𝓕)` induces isomorphisms in
homology. -/
theorem IsMorseSmale.quasiIso_dgMorseSuperlevelComplexDirectHom_id (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseSuperlevelComplexDirectHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (mapsTo_id {m | f m < a}) 𝓕) := by
  -- `hθ` and `mapsTo_id` are stated for `id`, not for the coercion of `ContinuousMap.id M`, so
  -- `dgMorseSuperlevelComplexDirectHom_def` is applied up to unfolding rather than by `rw`.
  refine (ContinuationCocycle.quasiIso_directHom_iff ..).2
    (ContinuationCocycle.quasiIso_continuationHom_of_isUnit_loopChainToGroupAlgebra _
      (fun p r hpr hne ↦ ?_) (fun p ↦ ?_) 𝓕.isDGRightModule)
  · rw [ContinuationCocycle.restrictQuotient_ν]
    exact h.morseDirectCocycle_id_ν_eq_zero hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm
      (Int.ofNat_inj.1 hpr) (Subtype.coe_ne_coe.2 hne)
  · rw [ContinuationCocycle.restrictQuotient_ν]
    exact h.isUnit_loopChainToGroupAlgebra_morseDirectCocycle_id_ν_self hf hc₀ hc₁ hdense₀ hdense₁
      hθ T hθ₀ g hg H Tm p (hT p)

end Identity

end IsAdaptedPseudoGradient

end TauCeti
