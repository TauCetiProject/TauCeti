/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SMul
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing

/-!
# The DG Morse direct map is the map of total spaces

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions `f₀`, `f₁` with Morse–Smale adapted pseudo-gradients, whose trajectories are evaluated
into the Moore loops of `(Y₀, x₀)` through `θ₀ : M → Y₀` and of `(Y, y₀)` through `θ : M' → Y`.
Let `g : (Y₀, x₀) → (Y, y₀)` be a based map with a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`. The
Morse–Smale condition on `φ` is used only for the corollaries in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, over rings whose only unit is `1`. Under the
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
in the namespace `TauCeti`). This file reduces that degree-zero condition for the DG Morse direct
map to a condition on the chains at the minima, over any coefficient ring
(`augmentation_morseBrownModel_comparison_eq_of_augment_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). The evaluated Latour cell of a critical point `x` of index `0`
of `f₀`, a point, has the augmentation `ε(Γ₀(x))` of its chain. The image of `x` under the direct
cocycle, followed by the evaluated Latour cells of `f₁`, has augmentation
`∑_r ε(ν(x, r)) ε(Γ₁(r))`; changing the collapse map does not change the augmentations of the
entries (`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseDirectCocycle_ν`), and the
augmentation of an entry of the continuation cocycle along `φ` is that of the chain `T(x, r)` of
the continuation chain system it evaluates. So the condition is

`ε(Γ₀(x)) = ∑_r ε(T(x, r)) ε(Γ₁(r))` at every critical point `x` of index `0` of `f₀`.

When `φ` is Morse–Smale, only the minimum `r₀` of `f₁` whose stable manifold contains `φ x`
contributes, since every other continuation space from `x` is empty; for chains of integral
fundamental classes the condition then says that the signs of the points which `Γ₀(x)`,
`T(x, r₀)` and `Γ₁(r₀)` represent are compatible. Over a coefficient ring whose only unit is `1`,
such as `ZMod 2`, it holds when `φ` is Morse–Smale and the cell chain systems on the Latour cells
and the continuation chain system along `φ` represent fundamental classes, since then all three
augmentations are `1` (`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting`, in
the namespace `TauCeti.IsAdaptedPseudoGradient`).

Hence, for a commutative square `p' ∘ k = g ∘ p` whose fibration comparisons are
quasi-isomorphisms, for instance over CW bases, the direct map of the square on homology with
fibre-chain coefficients is the map `k_* : H_n(Z) → H_n(Z')` under Brown's isomorphisms for the
Morse Brown models, over any ring under the condition on the chains at the minima
(`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq`,
in the namespace `TauCeti.IsAdaptedPseudoGradient`), and over a ring whose only unit is `1` for
chains of fundamental classes
(`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`, in the
namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This is the part of Theorem 7.2.1
of Barraud, Damian, Humilière and Oancea saying that direct maps correspond to maps of total
spaces, for the DG Morse complexes of given representing chain systems.

The same Brown-model argument applies to a continuation cocycle from the Barraud–Cornea cocycle of
a Morse function to itself. Such a cocycle is determined up to a parametrized cocycle by its
augmentations at the critical points of index `0`: if, at every such point `z`,
`∑ w, ε(ν(z, w)) ε(Γ(w)) = r ε(Γ(z))`, it is joined to `r` times the identity cocycle
(`TauCeti.IsAdaptedPseudoGradient.nonempty_parametrizedCocycle_smul_refl_of_augment_eq`, from
`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq`). When the
DG Morse complex is a Brown model and the grading `ind` is nonnegative, such a scalar `r` exists and
is unique (`TauCeti.IsAdaptedPseudoGradient.existsUnique_sum_augment_eq_mul`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseBrownModelDirectCocycle`: the continuation cocycle of the
  DG Morse direct map, between the cocycles of the Morse Brown models.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`, over any coefficient ring:

* `augmentation_morseBrownModel_comparison_eq_of_loopChainAugmentation_eq`: under the condition on
  the chains at the minima, any row of loop chains whose entries have the augmentations of the
  chains of `T` preserves the augmentations of the evaluated Latour cells of the critical points of
  index `0`.
* `augmentation_morseBrownModel_comparison_eq_of_augment_eq`: under the condition on the chains at
  the minima, the continuation cocycle of the DG Morse direct map preserves the augmentations of
  the evaluated Latour cells of the critical points of index `0`;
  `augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq` is the
  same statement for `rowFiniteMorseDirectCocycle`.
* The theorem
  `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq`:
  under the same condition, the direct map of a commutative square of fibrations is the map of
  total spaces under Brown's isomorphisms.
* `nonempty_parametrizedCocycle_smul_refl_of_augment_eq`: on a Morse Brown model, a continuation
  cocycle from the Barraud–Cornea cocycle to itself scaling the augmentations at the critical
  points of index `0` by `r` is joined to `r` times the identity cocycle.
* `existsUnique_sum_augment_eq_mul`: on a Morse Brown model whose grading `ind` is nonnegative,
  every such continuation cocycle scales these augmentations by exactly one `r`.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, over a coefficient ring whose
only unit is `1`, for chains of fundamental classes:

* `sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting`: the chains of `T` leaving a
  minimum, followed by the Latour cells of the minima of `f₁`, have total augmentation `1`.
* `augment_chain_eq_sum_augment_mul_of_isRepresenting`: the chains at the minima satisfy the
  condition.
* `augmentation_morseBrownModel_comparison_eq`: the direct cocycle preserves the augmentations at
  the minima.
* `homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`: the
  direct map of a commutative square of fibrations is the map of total spaces.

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

/-! ### The degree-zero condition over an arbitrary ring -/

section AugmentEq

variable (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
  NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
      NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))

include hnorm

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- **A row of loop chains whose entries have the augmentations of the chains of `T` preserves the
augmentations at the minima, over any ring.** Under the degree-zero condition
`ε(Γ₀(x)) = ∑ r, ε(T(x, r)) ε(Γ₁(r))` at a critical point `x` of index `0` of `f₀`, the evaluated
Latour cell of `x` in the Morse Brown model of `f₀` and the combination along a row `ν x` of the
evaluated Latour cells of `f₁` have the same augmentation, provided that each entry `ν x r` has the
augmentation `ε(T(x, r))`. The continuation cocycles of `T` and of the DG Morse direct map built
from `T` are such rows (`loopChainAugmentation_morseContinuationCocycle_ν`,
`loopChainAugmentation_morseDirectCocycle_ν`). -/
theorem augmentation_morseBrownModel_comparison_eq_of_loopChainAugmentation_eq
    (ν : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E') f₁ →₀ loopChainAlgebra Y y₀ R)
    (hν : ∀ x r, loopChainAugmentation Y y₀ R (ν x r) =
      NormalizedCubicalChain.augment _ R (T.chain x r 0))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison (ν x)) := by
  rw [morseBrownModel_comparison, morseBrownModel_comparison,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain, hnorm x (by exact_mod_cast hx),
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  -- Each term is the augmentation of an entry of `ν x`, which is that of the chain of `T` it
  -- evaluates, times the augmentation of an evaluated Latour cell.
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def, hν,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]

/-- **The direct cocycle preserves the augmentations at the minima, over any ring.** Suppose that
at every critical point `x` of index `0` of `f₀` the chain of the Latour cell of `x` has the
augmentation `∑ r, ε(T(x, r)) ε(Γ₁(r))` of the chains of the continuation spaces from `x` followed
by the chains of the Latour cells of `f₁`. Then the evaluated Latour cell of `x` in the Morse Brown
model of `f₀` and the image of `x` under the continuation cocycle of the DG Morse direct map,
followed by the evaluated Latour cells of `f₁`, have the same augmentation. This is the condition
under which the direct cocycle lifts the based map `g` between the Morse Brown models
(`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). When `φ` is Morse–Smale and the
chains are of integral fundamental classes, the hypothesis is a sign condition on the points that
they represent; over a ring whose only unit is `1` it holds when `φ` is Morse–Smale for chains
representing fundamental classes
(`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting`). -/
theorem augmentation_morseBrownModel_comparison_eq_of_augment_eq
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν x)) :=
  -- Each entry of the direct cocycle has the augmentation of the continuation cocycle along `φ`,
  -- which is that of the chain of `T` it evaluates.
  augmentation_morseBrownModel_comparison_eq_of_loopChainAugmentation_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθ T K Γ₀ Γ₁ hε₀ hε₁ hnorm _ (fun x r ↦ by
      rw [morseBrownModelDirectCocycle_ν, rowFiniteMorseDirectCocycle_ν,
        loopChainAugmentation_morseDirectCocycle_ν,
        loopChainAugmentation_morseContinuationCocycle_ν]) x hx

/-- **The row-finite direct cocycle preserves the augmentations at the minima, over any ring.**
This is `augmentation_morseBrownModel_comparison_eq_of_augment_eq` with the entries of
`rowFiniteMorseDirectCocycle`, which are those of `morseBrownModelDirectCocycle`
(`morseBrownModelDirectCocycle_ν`). -/
theorem augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T).ν x)) := by
  rw [← morseBrownModelDirectCocycle_ν (K := K) (Γ₀ := Γ₀) (Γ₁ := Γ₁) (hε₀ := hε₀) (hε₁ := hε₁)]
  exact augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hnorm x hx

/-- **The DG Morse direct map is the map of total spaces, over any ring.** Suppose that at every
critical point `x` of index `0` of `f₀` the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ₁(r))`. For a commutative square `p' ∘ k = g ∘ p` of maps `p : Z → Y₀` and
`p' : Z' → Y` whose fibration comparisons into the chains on the total spaces are
quasi-isomorphisms, for instance over CW bases
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`), the direct map of the square
along the continuation cocycle of the DG Morse direct map, from the homology of `M` with
coefficients in `C_*(F'_p)` to the homology of `M'` with coefficients in `C_*(F'_{p'})`, is the map
`k_* : H_n(Z) → H_n(Z')` under the isomorphisms of Brown's theorem for the Morse Brown models. -/
@[reassoc]
theorem
  homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq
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
    (augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hnorm) k hsq n

end AugmentEq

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

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include h₀ h₁ hf₀ in
/-- **The chains leaving a minimum, followed by the Latour cells of the minima, have augmentation
`1`.** Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let the cell chain system
`Γ₁` represent classes of the Latour cells of `f₁` that are fundamental at the critical points of
index `0`, and the continuation chain system `T` along the Morse–Smale map `φ` represent
fundamental classes of the continuation spaces. Then at every critical point `x` of index `0` of
`f₀`, `∑ r, ε(T(x, r)) ε(Γ₁(r)) = 1`: the only nonzero term is that of the minimum `r₀` of `f₁`
whose stable manifold contains `φ x`, and both of its factors are `1`. -/
theorem sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ₁.chain r 0) = 1 := by
  obtain ⟨r₀, hr₀, -⟩ :=
    h.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hx
  have hxr₀ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    hx).1 hr₀
  have hr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ hr₀
  rw [h.sum_augment_chain_mul_eq_of_mem_stableSet h₀ h₁ hf₀ hc₀ hc₁ T hx hxr₀,
    h₁.augment_chain_eq_one_of_isRepresenting hf₁ hc₁ hμ₁ hΓ₁ (by omega), mul_one]
  exact isUnit_iff_eq_one.1 (h.isUnit_augment_chain_of_isRepresenting h₀ h₁ hf₀ hc₀ hc₁ T hT hx
    hxr₀ (hμT x r₀ (by exact_mod_cast hr)))

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include h₀ h₁ hf₀ in
/-- **The chains at the minima of fundamental classes satisfy the degree-zero condition.** Over a
coefficient ring whose only unit is `1`, such as `ZMod 2`, let the cell chain systems `Γ₀` and
`Γ₁` represent classes of the Latour cells of `f₀` and `f₁` that are fundamental at the critical
points of index `0`, and the continuation chain system `T` along the Morse–Smale map `φ` represent
fundamental classes of the continuation spaces. Then at every critical point `x` of index `0` of
`f₀` the chain of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ₁(r))`: both
sides are `1`, the only nonzero term being that of the minimum `r₀` of `f₁` whose stable manifold
contains `φ x`. -/
theorem augment_chain_eq_sum_augment_mul_of_isRepresenting [Subsingleton Rˣ]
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
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
      ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ₁.chain r 0) := by
  rw [h₀.augment_chain_eq_one_of_isRepresenting hf₀ hc₀ hμ₀ hΓ₀ hx,
    h.sum_augment_chain_mul_augment_chain_eq_one_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₁ hT
      hμT hμ₁ hΓ₁ hx]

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
            g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν x)) :=
  augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ h.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁
      hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁) x hx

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

namespace IsAdaptedPseudoGradient

section BrownModel

-- The rigidity of continuation cocycles out of Brown models takes the base `Y`, the coefficients
-- `R` and the generators, the critical points of `f` in `M`, in one universe.
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {ι : Type*} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

/-- A continuation cocycle along the identity from a Brown model to itself which multiplies the
augmentations of the generators of index zero by `r` is joined by a parametrized cocycle to `r`
times the identity continuation cocycle. The cocycle of the Brown model is given up to an equation
`𝓜.cocycle = m`, since the cocycle of the Morse Brown model is the row-finite Barraud–Cornea
cocycle only through `morseBrownModel_cocycle`. -/
private theorem exists_rowFiniteParametrizedCocycle_smul_refl_of_cocycle_eq {P : Type u}
    {ind : P → ℤ} (𝓜 : BrownModel Y y₀ K R P ind)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind}
    (hm : 𝓜.cocycle = m)
    (ν : RowFiniteContinuationCocycle
      (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m) (r : R)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x)) :
    ∃ ν' : RowFiniteContinuationCocycle
        (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m,
      ν'.ν = r • (RowFiniteContinuationCocycle.refl m (loopChain_isDGAlgebra Y y₀ R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  subst hm
  exact 𝓜.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq ν r hε

/-- The scalar by which a continuation cocycle along the identity from a Brown model to itself
multiplies the augmentations (`TauCeti.BrownModel.existsUnique_augmentation_eq_mul`), for the
cocycle of the model given up to an equation `𝓜.cocycle = m`. -/
private theorem existsUnique_augmentation_eq_mul_of_cocycle_eq {P : Type u} {ind : P → ℤ}
    (𝓜 : BrownModel Y y₀ K R P ind)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind}
    (hm : 𝓜.cocycle = m) (hind : ∀ x, 0 ≤ ind x)
    (ν : RowFiniteContinuationCocycle
      (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m) :
    ∃! r : R, ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x) := by
  subst hm
  exact 𝓜.existsUnique_augmentation_eq_mul 𝓜 hind ν

include K Γ hε in
/-- **A continuation cocycle of the Morse Brown model to itself scaling the augmentations is a
multiple of the identity.** Let the DG Morse complex of `f` with coefficients in the loop chains be
a Brown model, through a cell chain system `Γ` on the Latour cells. A continuation cocycle `ν` from
the Barraud–Cornea cocycle to itself such that, at every critical point `z` of index `0`,
`∑ w, ε(ν z w) ε(Γ(w)) = r ε(Γ(z))`, is joined by a parametrized cocycle to `r` times the identity
continuation cocycle. -/
theorem nonempty_parametrizedCocycle_smul_refl_of_augment_eq
    (ν : ContinuationCocycle (hX.barraudCorneaCocycle hf hdense hθ hc S)
      (hX.barraudCorneaCocycle hf hdense hθ hc S)) (r : R)
    (hν : ∀ z, ind z = 0 →
      ∑ w, loopChainAugmentation Y y₀ R (ν.ν z w) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0)) :
    Nonempty (ParametrizedCocycle ν
      (r • ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S))) := by
  have hm : (hX.barraudCorneaCocycle hf hdense hθ hc S).map
      (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)) =
        hX.barraudCorneaCocycle hf hdense hθ hc S := by
    rw [loopChainMap_id, TwistingCocycle.map_id]
  obtain ⟨ν', hν', ⟨η⟩⟩ := exists_rowFiniteParametrizedCocycle_smul_refl_of_cocycle_eq K
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) (morseBrownModel_cocycle ..)
    (ν.toRowFiniteOfMap hm) r fun z hz ↦ by
      -- Each term is the augmentation of an entry of `ν` times that of an evaluated Latour cell.
      rw [morseBrownModel_comparison, CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain,
        ← hν z hz, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def,
        ContinuationCocycle.toRowFiniteOfMap_ν, ContinuationCocycle.toRowFinite_ν,
        CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)⟩
  · simp
  · simp
  · simp
  · simp only [hν', RowFiniteContinuationCocycle.refl_ν, ContinuationCocycle.smul_ν,
      ContinuationCocycle.refl_ν, Pi.smul_apply, FunLike.coe_smul,
      Finsupp.single_apply]
    exact congrArg _ (if_congr eq_comm rfl rfl)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
include hε in
/-- **A continuation cocycle of the Morse Brown model to itself scales the augmentations.** Let the
DG Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells, for a grading with nonnegative indices. For every continuation
cocycle `ν` from the Barraud–Cornea cocycle to itself there is exactly one scalar `r` with
`∑ w, ε(ν z w) ε(Γ(w)) = r ε(Γ(z))` at every critical point `z` of index `0`, the condition of
`nonempty_parametrizedCocycle_smul_refl_of_augment_eq`. -/
theorem existsUnique_sum_augment_eq_mul (hind : ∀ z, 0 ≤ ind z)
    (ν : ContinuationCocycle (hX.barraudCorneaCocycle hf hdense hθ hc S)
      (hX.barraudCorneaCocycle hf hdense hθ hc S)) :
    ∃! r : R, ∀ z, ind z = 0 →
      ∑ w, loopChainAugmentation Y y₀ R (ν.ν z w) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  classical
  have hm : (hX.barraudCorneaCocycle hf hdense hθ hc S).map
      (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)) =
        hX.barraudCorneaCocycle hf hdense hθ hc S := by
    rw [loopChainMap_id, TwistingCocycle.map_id]
  have h := existsUnique_augmentation_eq_mul_of_cocycle_eq K
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) (morseBrownModel_cocycle ..) hind
    (ν.toRowFiniteOfMap hm)
  simp only [morseBrownModel_comparison,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain] at h
  convert h using 6 with r z
  -- Each term is the augmentation of an entry of `ν` times that of an evaluated Latour cell.
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def,
    ContinuationCocycle.toRowFiniteOfMap_ν, ContinuationCocycle.toRowFinite_ν,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]

end BrownModel

end IsAdaptedPseudoGradient

end TauCeti
