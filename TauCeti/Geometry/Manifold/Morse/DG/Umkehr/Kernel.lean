/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.ScalarRetraction
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Composition
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.IntegralDegree
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.ModTwoDegree
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Restriction
import TauCeti.Algebra.Homology.Homotopy

/-!
# The kernel of the Umkehr map of the restriction to a sublevel

Let `φ : M → M'` and `ψ : M' → M''` be continuous maps between compact boundaryless manifolds which
carry Morse functions `f₀`, `f₁`, `f₂` with Morse–Smale adapted pseudo-gradients. Let `φ` take its
values in the sublevel `W = {f₁ ≤ b}` of `M'`, and let `M` and `M''` have the same dimension. For a
regular value `b`, `W` is a compact manifold with boundary, and the Umkehr map of the restriction of
`ψ` to `W` is `(ψ|_W)_! : H_*(M''; 𝓕) → H_*(W, ∂W; g'^* 𝓕)`, with coefficients in a DG local system
`𝓕` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexSublevelUmkehrHom`). This file proves that a map
`M → W` whose composite with `ψ` has degree `d` bounds the kernel of this map: `ker (ψ|_W)_!` is
killed by `d`, and `(ψ|_W)_!` is injective when `d` is a unit of the coefficient ring.

This is the argument of Proposition 5.13 of Barraud, Damian, Humilière and Oancea, *Floer homology
with DG coefficients. Applications to cotangent bundles*, where `M''` is a closed manifold `Q`, `W`
is a compact domain in `T^*Q` and `ψ` is the projection `π`. It has two steps.

* **Composition.** `((ψ ∘ φ)|_{W₀})_! = φ_! ∘ (ψ|_W)_!`, where `W₀ = {f₀ ≤ a}` is a sublevel of `M`
  which `φ` maps into `W`, and `φ_!` is the relative Umkehr map from the pair of `W` to that of `W₀`
  (`nonempty_homotopy_dgMorseComplexSublevelUmkehrHom_comp_of_augment_eq`). It is deduced from the
  composition law of Umkehr maps of closed manifolds
  (`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`) by projecting onto the superlevel
  complexes of `-f₁` and `-f₀`. A sublevel of `f₀` containing all critical points is all of `M` for
  this purpose: the projection of the complex of `-f₀` is then an isomorphism
  (`TauCeti.IsAdaptedPseudoGradient.isIso_dgMorseStrictSublevelShortComplex_g`).
* **Degree.** `(ψ ∘ φ)_* (ψ ∘ φ)_! = d · Id`. Hence `(ψ|_W)_!` followed by `φ_!` and `(ψ ∘ φ)_*` is
  chain homotopic to `d · Id`, and `d` kills its kernel on homology
  (`Homotopy.smul_eq_zero_of_homologyMap_eq_zero`).

The manifold `W` is presented as a sublevel of a Morse function on a closed manifold `M'`, and `ψ`
is defined on all of `M'`. The hypotheses on the chain systems are those of the two laws which are
combined, in the same three forms: conditions on augmentations, over any ring; chain systems signed
by orientation data, over any ring, with `d` the integral mapping degree
(`TauCeti.continuousDegree`); and chains of fundamental classes, over a ring whose only unit is `1`,
such as `ZMod 2`, with `d` the degree with coefficients in that ring. In all three forms the DG
Morse complexes of `f₀`, `f₁`, `f₂` and `-f₂` with coefficients in the loop chains are assumed to be
Brown models, through cell chain systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ` on their Latour cells; the
composition law needs this only for `f₀`, `f₁` and `f₂`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `nonempty_homotopy_dgMorseComplexSublevelUmkehrHom_comp_of_augment_eq`: the composition law
  `((ψ ∘ φ)|_{W₀})_! = φ_! ∘ (ψ|_W)_!`, up to chain homotopy.
* `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id_of_augment_eq`,
  `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id`,
  `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id`: `(ψ|_W)_!` has a retraction up to
  chain homotopy and the scalar `d`.
* `continuousDegree_smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero`,
  `smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero`: the kernel of `(ψ|_W)_!` on
  DG Morse homology is killed by `d`.
* `homologyMap_dgMorseComplexSublevelUmkehrHom_injective_of_isUnit_continuousDegree`,
  `homologyMap_dgMorseComplexSublevelUmkehrHom_injective_of_eq_one`: `(ψ|_W)_!` is injective on DG
  Morse homology when `d` is a unit.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.13.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10
  (Proposition 10.6.1).
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Shifted maps of abstract complexes -/

section Abstract

variable {R : Type} [CommRing R] {k₁ k₂ k : ℤ}

/-- A homotopy factorisation `F ≃ s ≫ t⟦k₂⟧` passes to the quotients `B'` and `D'` of `B` and `D`
when `t` induces `t'` on them. -/
private theorem nonempty_homotopy_comp_shift_map
    {A B B' D D' : CochainComplex (ModuleCat R) ℤ} {F : A ⟶ (D⟦k₁⟧)⟦k₂⟧} {s : A ⟶ B⟦k₂⟧}
    {t : B ⟶ D⟦k₁⟧} {q₁ : B ⟶ B'} {q₀ : D ⟶ D'} {t' : B' ⟶ D'⟦k₁⟧}
    (hF : Homotopy F (s ≫ t⟦k₂⟧')) (hq : q₁ ≫ t' = t ≫ q₀⟦k₁⟧') :
    Nonempty (Homotopy (F ≫ (q₀⟦k₁⟧')⟦k₂⟧') ((s ≫ q₁⟦k₂⟧') ≫ t'⟦k₂⟧')) := by
  have e : (s ≫ q₁⟦k₂⟧') ≫ t'⟦k₂⟧' = (s ≫ t⟦k₂⟧') ≫ (q₀⟦k₁⟧')⟦k₂⟧' := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hq]
  rw [e]
  exact ⟨hF.compRight _⟩

/-- The shift by `k = k₁ + k₂` of an isomorphism `e`, followed by the identification of the shifts
and the iterated shift of an isomorphism `q₀`, is an isomorphism. -/
private theorem isIso_shift_map_comp_shiftFunctorAdd'_comp (hk : k₁ + k₂ = k)
    {D₀ D D' : CochainComplex (ModuleCat R) ℤ} {e : D₀ ⟶ D} {q₀ : D ⟶ D'}
    (_ : IsIso e) (_ : IsIso q₀) :
    IsIso ((e⟦k⟧' ≫ (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ) k₁ k₂ k hk).hom.app D) ≫
      (q₀⟦k₁⟧')⟦k₂⟧') :=
  inferInstance

end Abstract

namespace IsMorseSmale

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}
  {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {φ : C(M, M')} {ψ : C(M', M'')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
  {c₀ c₁ c₂ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E'') f₂), c₂ i ≠ f₂ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E'') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {Y₂ : Type} [TopologicalSpace Y₂] {θ₂ : C(M'', Y₂)} {z₀ : Y₂}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, θ₂ x = z₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθψ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ₂ (ψ x) = z₀)
  (hθψφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₂ (ψ.comp φ x) = z₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (g' : C(Y, Y₂)) (hg' : g' y₀ = z₀)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g'.comp θ).Homotopy (θ₂.comp ψ))
  (H'' : ((g'.comp g).comp θ₀).Homotopy (θ₂.comp (ψ.comp φ)))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E'') f₂)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₁) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceSourceComp ψ hX₂ hf₂ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceTargetComp ψ hX₂ hf₂ hc₂ x y z) S₁ S₂)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp (ψ.comp φ) hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp (ψ.comp φ) hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (Γ₂ : CellChainSystem (hX₂.morseLatourCellComp hc₂) S₂)
  (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₂ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
        (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
          (pathFromChainAugmentationHom Y₂ z₀ K R ∘
            Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u =
        (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
          (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
            (pathFromChainAugmentationHom Y₂ z₀ K R ∘
              Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u' +
          (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w' = w)
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]

/-! ### Chain systems satisfying the conditions on augmentations -/

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **`((ψ ∘ φ)|_{W₀})_! = φ_! ∘ (ψ|_W)_!`.** Let `φ : M → M'` map `W₀ = {f₀ ≤ a}` into
`W = {f₁ ≤ b}`. Under the hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`, the Umkehr map of the restriction of
`ψ` to `W` (`dgMorseComplexSublevelUmkehrHom`), followed by the relative Umkehr map of `φ` from the
pair of `W` to the pair of `W₀`
(`dgMorseSuperlevelComplexUmkehrHom`), is chain homotopic to the Umkehr map of `ψ ∘ φ` followed by
the projection onto the superlevel complex of `-f₀` at `-a`, read through the identifications of the
coefficients and of the shifts. -/
theorem nonempty_homotopy_dgMorseComplexSublevelUmkehrHom_comp_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    {a b : ℝ} (hab : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      ((hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
            hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
          (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
              ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(finrank ℝ E'' : ℤ) -
                finrank ℝ E⟧' ≫
          (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
            ((finrank ℝ E' : ℤ) - finrank ℝ E) ((finrank ℝ E'' : ℤ) - finrank ℝ E')
            ((finrank ℝ E'' : ℤ) - finrank ℝ E) (by abel)).hom.app _) ≫
        (((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
          ((DGLocalSystem.pullback R g hg).obj
            ((DGLocalSystem.pullback R g' hg').obj 𝓕))).g⟦(finrank ℝ E' : ℤ) -
              finrank ℝ E⟧')⟦(finrank ℝ E'' : ℤ) - finrank ℝ E'⟧')
      (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
          hg' H' Tm₁ T' b 𝓕 ≫
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm₀ T hab ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(finrank ℝ E'' : ℤ) -
            finrank ℝ E'⟧')) := by
  obtain ⟨h⟩ := nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂
    hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T'
    T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm'' 𝓕
  rw [dgMorseComplexSublevelUmkehrHom_def]
  exact nonempty_homotopy_comp_shift_map h
    (hX₀.dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T hab _)

variable
  (Tmd : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (Td : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E'') (-f₂)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E'') (-f₂)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₂) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₂.negMorseTwistingChainSystem hf₂ hc₂ S₂))
  (Γ : CellChainSystem ((hX₂.neg hf₂).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₂)) (hX₂.negMorseTwistingChainSystem hf₂ hc₂ S₂))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
        ((hX₂.neg hf₂).barraudCorneaCocycle hf₂.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
          (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ₂ x = z₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
          (hX₂.negMorseTwistingChainSystem hf₂ hc₂ S₂)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
          (pathFromChainAugmentationHom Y₂ z₀ K R ∘
            Γ.evaluatedChain ((hX₂.neg hf₂).morseCellEvaluation (h₂.neg hf₂) hf₂.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
              (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ₂ x = z₀))) K) u =
        (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
          ((hX₂.neg hf₂).barraudCorneaCocycle hf₂.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
            (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ₂ x = z₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
            (hX₂.negMorseTwistingChainSystem hf₂ hc₂ S₂)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
            (pathFromChainAugmentationHom Y₂ z₀ K R ∘
              Γ.evaluatedChain ((hX₂.neg hf₂).morseCellEvaluation (h₂.neg hf₂) hf₂.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
                (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ₂ x = z₀))) K) u' +
          (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w' = w)
  (hdim : finrank ℝ E = finrank ℝ E'') {b : ℝ} (hb : ∀ m, f₁ (φ m) ≤ b)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb in
/-- **The Umkehr map of the restriction to a sublevel has a retraction up to a scalar.** Let
`φ : M → M'` have image in `W = {f₁ ≤ b}`, and let `dim M = dim M''`. Let the DG Morse complexes of
`f₀`, `f₁`, `f₂` and `-f₂` with coefficients in the loop chains be Brown models, through cell chain
systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ` on their Latour cells. Suppose that the chain systems satisfy the
conditions on augmentations which give `(ψ ∘ φ)_! = φ_! ∘ ψ_!`
(`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq`) and
`(ψ ∘ φ)_* (ψ ∘ φ)_! = r · Id`
(in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`).
Then there is a chain map `ρ` such that `(ψ|_W)_!` followed by `ρ` is chain homotopic to
multiplication by `r`. -/
theorem exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (r : R) (hr : ∀ z : criticalPoints 𝓘(ℝ, E'') (-f₂), manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) z = 0 →
      ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
          (T''.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
            NormalizedCubicalChain.augment _ R (Td.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    ∃ ρ, Nonempty (Homotopy
      (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
        hg' H' Tm₁ T' b 𝓕 ≫ ρ) (r • 𝟙 _)) := by
  classical
  -- Above all critical values of `f₀`, the pair of the sublevel is the closed manifold `M`.
  obtain ⟨a, ha⟩ := (finite_range fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ f₀ x).bddAbove
  have hg₀ := (hX₀.neg hf₀).isIso_dgMorseStrictSublevelShortComplex_g hf₀.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
      (Set.equivOfEq criticalPoints_neg x) y : Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
    (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
    (fun x ↦ neg_le_neg (ha (mem_range_self (Set.equivOfEq criticalPoints_neg x))))
    ((DGLocalSystem.pullback R g hg).obj ((DGLocalSystem.pullback R g' hg').obj 𝓕))
  obtain ⟨h⟩ := nonempty_homotopy_dgMorseComplexSublevelUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀
    hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁
    T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm'' (a := a) (fun m _ ↦ hb m) 𝓕
  obtain ⟨hd⟩ :=
    nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
      hX₀ (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g)
      (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' Tmd Td K Γ hε hdim r hr 𝓕
  -- The isomorphism is given explicitly: the source of the projection is the complex of `-f₀` only
  -- after unfolding `dgMorseStrictSublevelShortComplex`, which instance search does not do.
  exact ⟨_, ⟨((Homotopy.ofEq (Category.assoc _ _ _).symm).trans h).compInvComp
    (hw := isIso_shift_map_comp_shiftFunctorAdd'_comp _ (Functor.map_isIso _ _) hg₀) hd⟩⟩

/-! ### Oriented manifolds, over any ring -/

section Oriented

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
  (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
  (hψφ' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₂.neg hf₂) (ψ.comp φ))
  (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
    ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
        (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
  (hT' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
    ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂) (v : hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y),
      NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
        (𝔬₁.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
  (hT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
    ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂)
      (v : hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y),
      NormalizedCubicalChain.zeroEquiv _ R (T''.chain x y 0) v =
        (𝔬₀.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
  (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
  (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
    NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
  (hΓ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
    NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) = (𝔬₂.augmentationSign x : R))
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  (oM'' : Manifold.Orientation 𝓘(ℝ, E'') M'' (Fin (finrank ℝ E'')))
  (hTmax : ∀ r : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ r = finrank ℝ E'' →
    ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (v : hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ p r),
      NormalizedCubicalChain.zeroEquiv _ R (T''.chain p r 0) v =
        (hX₀.fundamentalSign 𝔬₀ oM p * hX₂.fundamentalSign 𝔬₂ oM'' r *
          (oM.reindex (finCongr hdim)).orientationSign oM'' (ψ.comp φ) (v.val.1.val.1 : M) : ℤ))
  (hTd : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0 →
    ∀ (w : criticalPoints 𝓘(ℝ, E'') (-f₂))
      (v : (hX₀.neg hf₀).morseContinuationSpace (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg (-c₀) (-c₂) x w),
      NormalizedCubicalChain.zeroEquiv _ R (Td.chain x w 0) v =
        ((𝔬₀.dual hX₀ hf₀ oM).augmentationSign x *
          (𝔬₂.dual hX₂ hf₂ oM'').augmentationSign w : ℤ))
  (hΓ : ∀ w : criticalPoints 𝓘(ℝ, E'') (-f₂), manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) w = 0 →
    NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      ((𝔬₂.dual hX₂ hf₂ oM'').augmentationSign w : R))
  [ConnectedSpace M'']

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb 𝔬₀ 𝔬₁ 𝔬₂ hφ hψ hψφ hψφ' hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ hTmax hTd hΓ in
/-- **The Umkehr map of the restriction to a sublevel has a retraction up to the degree.** Let
`φ : M → M'` have image in `W = {f₁ ≤ b}`, and let `M` and `M''` be oriented of the same dimension,
with `M''` connected. Let the maps `φ`, `ψ` and `ψ ∘ φ` be Morse–Smale, the last also for the
opposite pseudo-gradients. Let the DG Morse complexes of `f₀`, `f₁`, `f₂` and `-f₂` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ`
on their Latour cells. Let the chain systems be signed by orientation data: all three continuation
chain systems at the minima, the one along `ψ ∘ φ` also at the maxima, and the one along `ψ ∘ φ` for
the opposite pseudo-gradients at the minima for the dual orientation data; and let the chains of
`Γ₀`, `Γ₁`, `Γ₂` at the minima have the augmentation signs as augmentations, and those of `Γ` the
signs of the dual orientation data. Then, over any commutative ring and for every DG local system,
there is a chain map `ρ` such that `(ψ|_W)_!` followed by `ρ` is chain homotopic to multiplication
by the mapping degree of `ψ ∘ φ`. -/
theorem exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    ∃ ρ, Nonempty (Homotopy
      (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
        hg' H' Tm₁ T' b 𝓕 ≫ ρ)
      ((continuousDegree (oM.reindex (finCongr hdim)) oM'' (ψ.comp φ) : R) • 𝟙 _)) :=
  exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂
    hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T'
    T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hψ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₁ h₂ hf₁ T' 𝔬₁ 𝔬₂ hT' Γ₁ Γ₂
      hΓ₁ hΓ₂ hx)
    (fun _ hx ↦ hψφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₂ hf₀ T'' 𝔬₀ 𝔬₂ hT''
      Γ₀ Γ₂ hΓ₀ hΓ₂ hx) _
    (hψφ.sum_augment_mul_augment_mul_augment_chain_eq_continuousDegree_mul h₀ h₂ hf₀ hf₂ hψφ' hc₀
      hc₂ T'' Td Γ 𝔬₀ 𝔬₂ oM oM'' hdim hTmax hTd hΓ) 𝓕

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb 𝔬₀ 𝔬₁ 𝔬₂ hφ hψ hψφ hψφ' hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ hTmax hTd hΓ in
/-- **The kernel of the Umkehr map of the restriction to a sublevel is killed by the degree.** Under
the hypotheses of `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id`,
if `φ : M → M'` has image in `W = {f₁ ≤ b}`, a class of DG Morse homology killed by
`(ψ|_W)_! : H_*(M''; 𝓕) → H_*(W, ∂W; g'^* 𝓕)` is killed by the mapping degree of `ψ ∘ φ`. -/
theorem continuousDegree_smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) {α}
    (hα : (homologyMap (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁
      hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' b 𝓕) k).hom α = 0) :
    (continuousDegree (oM.reindex (finCongr hdim)) oM'' (ψ.comp φ) : R) • α = 0 := by
  obtain ⟨_, ⟨h⟩⟩ := exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id
    h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H
    H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb 𝔬₀ 𝔬₁ 𝔬₂
    hφ hψ hψφ hψφ' hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ oM oM'' hTmax hTd hΓ 𝓕
  exact h.smul_eq_zero_of_homologyMap_eq_zero hα

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb 𝔬₀ 𝔬₁ 𝔬₂ hφ hψ hψφ hψφ' hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ hTmax hTd hΓ in
/-- **The Umkehr map of the restriction to a sublevel is injective when the degree is a unit.**
Under the hypotheses of
`exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id`, if `φ : M → M'` has
image in `W = {f₁ ≤ b}` and the mapping degree of `ψ ∘ φ` is a unit of `R`, then
`(ψ|_W)_! : H_*(M''; 𝓕) → H_*(W, ∂W; g'^* 𝓕)` is injective in every degree. -/
theorem homologyMap_dgMorseComplexSublevelUmkehrHom_injective_of_isUnit_continuousDegree
    (hd : IsUnit (continuousDegree (oM.reindex (finCongr hdim)) oM'' (ψ.comp φ) : R))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    Function.Injective (homologyMap (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂
      hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' b 𝓕) k).hom := by
  obtain ⟨_, ⟨h⟩⟩ := exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_continuousDegree_smul_id
    h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H
    H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb 𝔬₀ 𝔬₁ 𝔬₂
    hφ hψ hψφ hψφ' hT hT' hT'' hΓ₀ hΓ₁ hΓ₂ oM oM'' hTmax hTd hΓ 𝓕
  exact h.homologyMap_injective_of_isUnit hd k

end Oriented

/-! ### Chains of fundamental classes, over a ring whose only unit is `1` -/

section FundamentalClass

variable [Subsingleton Rˣ]
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y)).cubicalChainComplex
        R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}
  {μ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂,
    ((TopPair.ofSubset (X := TopCat.of (hX₂.morseLatourCell c₂ x))
      (hX₂.morseLatourCellBoundary c₂ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ).toNat}
  (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
  (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
  (hψφ' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₂.neg hf₂) (ψ.comp φ))
  (hψφc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') 1 (ψ.comp φ))
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
  (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μT x y))
  (hT' : T'.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
    (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
  (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
      IsFundamentalClassRel (μT' x y))
  (hT'' : T''.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
  (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μT'' x y))
  (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
    IsFundamentalClassRel (μ₀ x))
  (hΓ₀ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
    (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
  (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
    IsFundamentalClassRel (μ₁ x))
  (hΓ₁ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
    (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
  (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
    IsFundamentalClassRel (μ₂ x))
  (hΓ₂ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
    (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
  {μTd : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E'') (-f₂)),
    ((TopPair.ofSubset (X := TopCat.of
        ((hX₀.neg hf₀).morseContinuationSpace (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg (-c₀) (-c₂) x y))
      ((hX₀.neg hf₀).morseContinuationSpaceBoundary (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg (-c₀) (-c₂) x
        y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) y).toNat}
  (hTd : Td.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E'') (-f₂)) ↦
      TopCat.of ((hX₀.neg hf₀).morseContinuationSpace (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg (-c₀) (-c₂)
        x y))
    (fun x y ↦ (hX₀.neg hf₀).morseContinuationSpaceBoundary (ψ.comp φ) (hX₂.neg hf₂) hf₂.neg (-c₀)
      (-c₂) x y) μTd)
  (hμTd : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E'') (-f₂)),
    (manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x →
      IsFundamentalClassRel (μTd x y))
  {μΓ : ∀ x : criticalPoints 𝓘(ℝ, E'') (-f₂),
    ((TopPair.ofSubset (X := TopCat.of ((hX₂.neg hf₂).morseLatourCell (-c₂) x))
      ((hX₂.neg hf₂).morseLatourCellBoundary (-c₂) x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) x : ℤ).toNat}
  (hμΓ : ∀ x : criticalPoints 𝓘(ℝ, E'') (-f₂), manifoldMorseIndex 𝓘(ℝ, E'') (-f₂) x = 0 →
    IsFundamentalClassRel (μΓ x))
  (hΓ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E'') (-f₂) ↦
      TopCat.of ((hX₂.neg hf₂).morseLatourCell (-c₂) x))
    (fun x ↦ (hX₂.neg hf₂).morseLatourCellBoundary (-c₂) x) Γ μΓ)
  [ConnectedSpace M'']
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M'')).homology (ModuleCat.of R R) (finrank ℝ E) :
    ModuleCat R)} (hν : IsFundamentalClass ν) {d : R}
  (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) (finrank ℝ E)).obj
    (ModuleCat.of R R)).map (TopCat.ofHom (ψ.comp φ))).hom μ = d • ν)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb hφ hψ hψφ hψφ' hψφc hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ hTd hμTd hμΓ hΓ hμ
  hν hd in
/-- **The Umkehr map of the restriction to a sublevel has a retraction up to the mod 2 degree.**
Over a commutative ring whose only unit is `1`, such as `ZMod 2`, let `φ : M → M'` have image in
`W = {f₁ ≤ b}`, let `M` and `M''` have the same dimension, with `M''` connected, and let `ψ ∘ φ` be
of class `C¹`. Let the maps `φ`, `ψ` and `ψ ∘ φ` be Morse–Smale, the last also for the opposite
pseudo-gradients. Let the DG Morse complexes of `f₀`, `f₁`, `f₂` and `-f₂` with coefficients in the
loop chains be Brown models, through cell chain systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ` on their Latour
cells, and let the continuation chain systems and these cell chain systems represent classes, those
of the cell chain systems fundamental at the minima and those of the continuation chain systems
wherever the difference of the indices is nonnegative. Let `d` be the degree of `ψ ∘ φ` with
coefficients in `R`, `(ψ ∘ φ)_* μ = d • ν` for fundamental classes `μ` of `M` and `ν` of `M''`.
Then, for every DG local system, there is a chain map `ρ` such that `(ψ|_W)_!` followed by `ρ` is
chain homotopic to multiplication by `d`. -/
theorem exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    ∃ ρ, Nonempty (Homotopy
      (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
        hg' H' Tm₁ T' b 𝓕 ≫ ρ) (d • 𝟙 _)) :=
  exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂
    hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T'
    T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hψ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₁ h₂ hf₁ hf₂ hc₁ hc₂ T' Γ₁ Γ₂
      hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (fun _ ↦ hψφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₂ hf₀ hf₂ hc₀ hc₂ T'' Γ₀
      Γ₂ hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂) d
    (hψφ.sum_augment_mul_augment_mul_augment_chain_eq_mul h₀ h₂ hf₀ hf₂ hψφ' hψφc hc₀ hc₂ T'' Td Γ
      hT'' hμT'' hTd hμTd hμΓ hΓ hdim hμ hν hd) 𝓕

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb hφ hψ hψφ hψφ' hψφc hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ hTd hμTd hμΓ hΓ hμ
  hν hd in
/-- **The kernel of the Umkehr map of the restriction to a sublevel is killed by the mod 2 degree.**
Under the hypotheses of `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id`, if
`φ : M → M'` has image in `W = {f₁ ≤ b}`, a class of DG Morse homology killed by
`(ψ|_W)_! : H_*(M''; 𝓕) → H_*(W, ∂W; g'^* 𝓕)` is killed by the degree `d` of `ψ ∘ φ`. -/
theorem smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) {α}
    (hα : (homologyMap (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁
      hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' b 𝓕) k).hom α = 0) : d • α = 0 := by
  obtain ⟨_, ⟨h⟩⟩ := exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id
    h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H
    H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb hφ hψ hψφ
    hψφ' hψφc hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ hTd hμTd hμΓ hΓ hμ hν hd 𝓕
  exact h.smul_eq_zero_of_homologyMap_eq_zero hα

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include φ h₀ hf₀ hc₀ hdense₀ hθ₀ hθφ hθψφ g hg H H'' Tm₀ T T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε
  hdim hb hφ hψ hψφ hψφ' hψφc hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ hTd hμTd hμΓ hΓ hμ
  hν hd in
/-- **The Umkehr map of the restriction to a sublevel is injective when the mod 2 degree is `1`.**
Under the hypotheses of `exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id`, over a ring
whose only unit is `1`, if `φ : M → M'` has image in `W = {f₁ ≤ b}` and `ψ ∘ φ` has degree `1`, then
`(ψ|_W)_! : H_*(M''; 𝓕) → H_*(W, ∂W; g'^* 𝓕)` is injective in every degree. -/
theorem homologyMap_dgMorseComplexSublevelUmkehrHom_injective_of_eq_one (hd₁ : d = 1)
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    Function.Injective (homologyMap (hX₁.dgMorseComplexSublevelUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂
      hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' b 𝓕) k).hom := by
  obtain ⟨_, ⟨h⟩⟩ := exists_homotopy_dgMorseComplexSublevelUmkehrHom_comp_smul_id
    h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H
    H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ Tmd Td Γ hε hdim hb hφ hψ hψφ
    hψφ' hψφc hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ hTd hμTd hμΓ hΓ hμ hν hd 𝓕
  exact h.homologyMap_injective_of_isUnit (hd₁ ▸ isUnit_one) k

end FundamentalClass

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
