/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing

/-!
# The DG Morse direct map is the map of total spaces

Let `φ : M → M'` be a Morse–Smale map between compact boundaryless manifolds carrying Morse
functions `f₀`, `f₁` with Morse–Smale adapted pseudo-gradients, whose trajectories are evaluated
into the Moore loops of `(Y₀, x₀)` through `θ₀ : M → Y₀` and of `(Y, y₀)` through `θ : M' → Y`.
Let `g : (Y₀, x₀) → (Y, y₀)` be a based map with a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`. Under the
identifications of the DG Morse complexes with row-finite twisted complexes, the DG Morse direct
map (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) is the direct map of the row-finite
continuation cocycle `TauCeti.IsAdaptedPseudoGradient.rowFiniteMorseDirectCocycle`. Read between
the Morse Brown models of `f₀` and `f₁` (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), whose
cocycles are these Barraud–Cornea cocycles, it is
`TauCeti.IsAdaptedPseudoGradient.morseBrownModelDirectCocycle`, with the same entries.

Brown's theorem identifies the homology of the base with coefficients in the fibre chains
`C_*(F'_p)` of a map `p : Z → Y₀` with the homology of `Z`
(`TauCeti.BrownModel.fibrationHomologyIso`), and direct maps of Brown models correspond to maps of
total spaces as soon as the continuation cocycle preserves the augmentations of the generators of
index zero (`BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`,
in the namespace `TauCeti`). This file proves that degree-zero condition for the DG Morse direct
map, over a coefficient ring whose only unit is `1`, such as `ZMod 2`, when the cell chain systems
on the Latour cells and the continuation chain system along `φ` represent fundamental classes
(`IsMorseSmaleMap.augmentation_morseBrownModel_comparison_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`):

* the evaluated Latour cell of a critical point `x` of index `0` of `f₀`, a point, has
  augmentation `1`;
* the image of `x` under the direct cocycle, followed by the evaluated Latour cells of `f₁`, has
  augmentation `∑_r ε(ν(x, r)) ε(g₁(r))`. Only the critical points `r` of index `0` contribute,
  since the other entries have nonzero degree, and their cells have augmentation `1`. Changing the
  collapse map does not change the augmentations of the entries
  (`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseDirectCocycle_ν`), and the
  augmentations of the entries of the continuation cocycle along `φ` leaving `x` add up to `1`
  (`IsMorseSmaleMap.sum_loopChainAugmentation_morseContinuationCocycle_ν_eq_one`).

Hence, for a commutative square `p' ∘ k = g ∘ p` whose fibration comparisons are
quasi-isomorphisms, for instance over CW bases, the direct map of the square on homology with
fibre-chain coefficients is the map `k_* : H_n(Z) → H_n(Z')` under Brown's isomorphisms for the
Morse Brown models
(`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`, in the
namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This is the part of Theorem 7.2.1
of Barraud, Damian, Humilière and Oancea saying that direct maps correspond to maps of total
spaces, for the DG Morse complexes of given representing chain systems.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseBrownModelDirectCocycle`: the continuation cocycle of the
  DG Morse direct map, between the cocycles of the Morse Brown models.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `augmentation_morseBrownModel_comparison_eq`: the continuation cocycle of the DG Morse direct map
  preserves the augmentations of the evaluated Latour cells of the critical points of index `0`;
  `augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle` is the same statement
  for `rowFiniteMorseDirectCocycle`.
* `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`: the
  direct map of a commutative square of fibrations is the map of total spaces under Brown's
  isomorphisms.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7 (Theorem 7.2.1).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  (K : Type*) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)

variable (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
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

section DirectCocycle

variable (hX₀ φ hX₁)

/-- **The continuation cocycle of the DG Morse direct map between the Morse Brown models**: the
row-finite continuation cocycle `rowFiniteMorseDirectCocycle`, read as a continuation cocycle from
the image under `C_*(Ωg)` of the cocycle of the Morse Brown model of `f₀` to the cocycle of the
Morse Brown model of `f₁`. These cocycles are the row-finite Barraud–Cornea cocycles
(`morseBrownModel_cocycle`), and the entries are those of `rowFiniteMorseDirectCocycle`
(`morseBrownModelDirectCocycle_ν`). This is the form in which direct maps of Brown models, and
Brown's theorem, apply to the DG Morse direct map. -/
def morseBrownModelDirectCocycle :
    RowFiniteContinuationCocycle
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).cocycle.map (loopChainMap R g hg))
      (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).cocycle :=
  RowFiniteContinuationCocycle.ofTotalGrading
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν_mem_rowFiniteTotalGrading
    fun x ↦ by
      rw [morseBrownModel_cocycle, morseBrownModel_cocycle]
      exact ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T).continuation x).symm

/-- The entries of the continuation cocycle of the DG Morse direct map between the Morse Brown
models are those of `rowFiniteMorseDirectCocycle`. -/
@[simp]
theorem morseBrownModelDirectCocycle_ν :
    (hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν =
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).ν :=
  RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _

end DirectCocycle

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}

include h

/-- **The direct cocycle preserves the augmentations at the minima.** Over a coefficient ring whose
only unit is `1`, such as `ZMod 2`, let the cell chain systems `Γ₀` and `Γ₁` represent classes of
the Latour cells of `f₀` and `f₁` that are fundamental at the critical points of index `0`, and
the continuation chain system `T` along the Morse–Smale map `φ` represent fundamental classes of
the continuation spaces. Then, at every
critical point `x` of index `0` of `f₀`, the evaluated Latour cell of `x` in the Morse Brown model
of `f₀` and the image of `x` under the continuation cocycle of the DG Morse direct map, followed by
the evaluated Latour cells of `f₁`, have the same augmentation. This is the condition under which
the direct cocycle lifts the based map `g` between the Morse Brown models
(`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). -/
theorem augmentation_morseBrownModel_comparison_eq [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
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
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν x)) := by
  have hx' : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 := by exact_mod_cast hx
  rw [morseBrownModel_comparison, morseBrownModel_comparison, morseBrownModelDirectCocycle_ν,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain,
    h₀.augment_chain_eq_one_of_isRepresenting hf₀ hc₀ hμ₀ hΓ₀ hx',
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  -- Each term is the augmentation of the entry of the continuation cocycle along `φ`: the entries
  -- into critical points of nonzero index have nonzero degree, and the cells of the critical points
  -- of index `0` have augmentation `1`.
  have hterm (r : criticalPoints 𝓘(ℝ, E') f₁) :
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T).ν x r) •
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K r) =
        loopChainAugmentation Y y₀ R
          ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
            (θ.comp φ) (fun _ ↦ rfl) T).ν x r) := by
    rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def,
      rowFiniteMorseDirectCocycle_ν, loopChainAugmentation_morseDirectCocycle_ν,
      CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]
    by_cases hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = 0
    · rw [h₁.augment_chain_eq_one_of_isRepresenting hf₁ hc₁ hμ₁ hΓ₁ hr, mul_one]
    · rw [(loopChainAugmentation Y y₀ R).map_eq_zero_of_mem_ne_zero
          ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
            (θ.comp φ) (fun _ ↦ rfl) T).mem_graded x r) (by omega),
        zero_mul]
  simp_rw [hterm]
  exact (h.sum_loopChainAugmentation_morseContinuationCocycle_ν_eq_one h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ hθφ hθ T (θ.comp φ) (fun _ ↦ rfl) hT hμT hx').symm

/-- **The row-finite direct cocycle preserves the augmentations at the minima.** This is
`augmentation_morseBrownModel_comparison_eq` with the entries of `rowFiniteMorseDirectCocycle`,
which are those of `morseBrownModelDirectCocycle` (`morseBrownModelDirectCocycle_ν`). It is the
form that direct maps of Brown models take when the cocycle of a Morse Brown model is given as the
row-finite Barraud–Cornea cocycle, through `morseBrownModel_cocycle`. -/
theorem augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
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
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T).ν x)) := by
  rw [← morseBrownModelDirectCocycle_ν (K := K) (Γ₀ := Γ₀) (Γ₁ := Γ₁) (hε₀ := hε₀) (hε₁ := hε₁)]
  exact h.augmentation_morseBrownModel_comparison_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
    hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁ x hx

/-- **The DG Morse direct map is the map of total spaces.** Over a coefficient ring whose only
unit is `1`, such as `ZMod 2`, let the cell chain systems `Γ₀` and `Γ₁` represent classes of the
Latour cells of `f₀` and `f₁`, fundamental at the critical points of index `0`, and the
continuation chain system `T` along the Morse–Smale map `φ` represent fundamental classes of the
continuation spaces. For a commutative
square `p' ∘ k = g ∘ p` of maps `p : Z → Y₀` and `p' : Z' → Y` whose fibration comparisons into the
chains on the total spaces are quasi-isomorphisms, for instance over CW bases
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`), the direct map of the square
along the continuation cocycle of the DG Morse direct map, from the homology of `M` with
coefficients in `C_*(F'_p)` to the homology of `M'` with coefficients in `C_*(F'_{p'})`, is the map
`k_* : H_n(Z) → H_n(Z')` under the isomorphisms of Brown's theorem for the Morse Brown models. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom
    [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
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
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p)
    [QuasiIso
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso
      ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).projFibrationComparisonCochainMap p')]
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).fibrationDirectMap k hsq) (-n) ≫
        ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).fibrationHomologyIso p' n).hom =
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).fibrationHomologyIso p n).hom ≫
        HomologicalComplex.homologyMap
          ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n :=
  BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq _ _ _
    (h.augmentation_morseBrownModel_comparison_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
      g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁) k hsq n

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
