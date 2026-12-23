/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace

/-!
# Functoriality of the DG Morse direct maps in homology

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions with Morse–Smale adapted pseudo-gradients, whose trajectories are evaluated into the
Moore loops of `(Y₀, x₀)` and of `(Y, y₀)`, and let `g : (Y₀, x₀) → (Y, y₀)` be a based map with a
homotopy `H` comparing the two collapse maps. With a marked homotopy `Tm` and a continuation chain
system `T` along `φ`, these data give the direct map of DG Morse complexes
`g_* : C_*(M; g^* 𝓕) → C_*(M'; 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`), and
with a coefficient morphism `α : 𝓖 → g^* 𝓕` the direct map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectMap`. This file shows that in homology the
direct maps form a functor of the based space `(Y, y₀)`, as in Chapter 7 of Barraud, Damian,
Humilière and Oancea:

* the direct map in homology depends only on `g`, not on `φ`, `H`, `Tm` or `T`
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`; compare
  `TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexDirectHom_eq`, for two continuation
  chain systems along the same `φ` joined by a given parametrized chain system);
* the direct map along the identity of `M` and of `Y`, read through the identification
  `id^* 𝓕 = 𝓕` of `TauCeti.DGLocalSystem.pullbackId`, is the identity
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`);
* the direct map along `ψ ∘ φ` and `g' ∘ g`, read through the identification
  `g^* g'^* 𝓕 = (g' ∘ g)^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is the composite of the
  direct maps along `φ`, `g` and along `ψ`, `g'`
  (`IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`).

These are statements in the namespace `TauCeti.IsAdaptedPseudoGradient`. The chain-level identity
`id_*` is only a quasi-isomorphism
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.quasiIso_dgMorseComplexDirectHom_id`); that it is
the identity in homology is proved here.

All three hold over any coefficient ring under the hypotheses with which the DG Morse direct map is
the direct map between Morse Brown models (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`) that
preserves the augmentations of the minima
(`TauCeti.IsAdaptedPseudoGradient.augmentation_morseBrownModel_comparison_eq_of_augment_eq`):
each DG Morse complex with coefficients in the loop chains is a Brown model, and at every critical
point `x` of index `0` of the source the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the continuation spaces from `x` followed by the chains
of the Latour cells of the target. The first condition, the hypothesis `hε` of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`, says that the DG Morse complex with
coefficients in the chains on the based path space has the homology of a point. Under these
hypotheses the direct maps are direct maps of Brown models along lifts of `g`, and direct maps of
Brown models in homology are independent of the lift and functorial
(`TauCeti.BrownModel.homologyMap_directMap_eq_of_augmentation_eq`,
`TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`,
`TauCeti.BrownModel.homologyMap_directMap_comp_of_augmentation_eq`).

Over a coefficient ring whose only unit is `1`, as `ZMod 2`, the condition on augmentations holds
when the maps are Morse–Smale, the continuation chain systems represent fundamental classes of
the continuation spaces and the cell chain systems on the Latour cells represent classes that are
fundamental at the minima
(`IsAdaptedPseudoGradient.IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting`).
The three laws are restated in that form. When the maps are Morse–Smale and the chains are of
integral fundamental classes, the condition is a compatibility of the signs of the points that the
chains at the minima represent.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`: the direct map in homology depends only
  on the based map `g`.
* `homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`: the direct map of the identity is the
  identity in homology.
* `homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`: the direct map of a composite is the
  composite of the direct maps in homology.

Over a coefficient ring whose only unit is `1`, for Morse–Smale maps and chains of fundamental
classes: `homologyMap_dgMorseComplexDirectHom_eq_of_subsingleton_units`,
`homologyMap_dgMorseComplexDirectMap_id` and `homologyMap_dgMorseComplexDirectMap_comp`.

## Implementation notes

The Morse Brown model is a definition whose body is not exposed, so its cocycle is the row-finite
Barraud–Cornea cocycle only up to the equation `morseBrownModel_cocycle`, while the DG Morse direct
map is the direct map of a continuation cocycle into that row-finite cocycle
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom`).
The private lemmas of the first section state the functoriality of Brown models for a cocycle
given up to such an equation, which they substitute away.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Direct maps along the cocycles of Brown models -/

section BrownModel

variable {Y₀ Y Y₂ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y] [TopologicalSpace Y₂]
  {x₀ : Y₀} {y₀ : Y} {z₀ : Y₂} {K R : Type} [CommRing R] {P Q W : Type} {ind : P → ℤ}
  {indQ : Q → ℤ} {indW : W → ℤ}

/-- Two continuation cocycles between Brown models which lift the same based map `g`, in the sense
that they preserve the augmentations of the generators of index zero, have the same direct map in
homology. The cocycles of the Brown models are given up to equations `𝓜ᵢ.cocycle = mᵢ`. -/
private theorem homologyMap_directMap_eq_of_cocycle_eq (𝓜₀ : BrownModel Y₀ x₀ K R P ind)
    (𝓜₁ : BrownModel Y y₀ K R Q indQ)
    {m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₀ x₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R) P ind}
    {m₁ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) Q indQ}
    (hm₀ : 𝓜₀.cocycle = m₀) (hm₁ : 𝓜₁.cocycle = m₁) {g : C(Y₀, Y)} {hg : g x₀ = y₀}
    (ν ν' : RowFiniteContinuationCocycle (m₀.map (loopChainMap R g hg)) m₁)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜₁.comparison (ν.ν x)))
    (hε' : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜₁.comparison (ν'.ν x)))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (ν.directMap 𝓕) n = homologyMap (ν'.directMap 𝓕) n := by
  subst hm₀ hm₁
  exact 𝓜₀.homologyMap_directMap_eq_of_augmentation_eq 𝓜₁ ν ν' hε hε' 𝓕 n

/-- A continuation cocycle from a Brown model to itself which lifts the identity, in the sense that
it preserves the augmentations of the generators of index zero, has the identity as direct map in
homology. The cocycle of the Brown model is given up to an equation `𝓜.cocycle = m`. -/
private theorem homologyMap_directMap_id_of_cocycle_eq (𝓜 : BrownModel Y y₀ K R P ind)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind}
    (hm : 𝓜.cocycle = m)
    (ν : RowFiniteContinuationCocycle
      (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜.comparison (ν.ν x)))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (m.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n ≫
      homologyMap (ν.directMap 𝓕) n = 𝟙 _ := by
  subst hm
  exact 𝓜.homologyMap_directMap_id_of_augmentation_eq ν hε 𝓕 n

/-- Continuation cocycles between Brown models which lift `g`, `g'` and `g' ∘ g`, in the sense that
they preserve the augmentations of the generators of index zero, have direct maps in homology
satisfying `(g' ∘ g)_* = g'_* ∘ g_*`. The cocycles of the Brown models are given up to equations
`𝓜ᵢ.cocycle = mᵢ`. -/
private theorem homologyMap_directMap_comp_of_cocycle_eq (𝓜₀ : BrownModel Y₀ x₀ K R P ind)
    (𝓜₁ : BrownModel Y y₀ K R Q indQ) (𝓜₂ : BrownModel Y₂ z₀ K R W indW)
    {m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₀ x₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R) P ind}
    {m₁ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) Q indQ}
    {m₂ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₂ z₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R) W indW}
    (hm₀ : 𝓜₀.cocycle = m₀) (hm₁ : 𝓜₁.cocycle = m₁) (hm₂ : 𝓜₂.cocycle = m₂)
    {g : C(Y₀, Y)} {hg : g x₀ = y₀} {g' : C(Y, Y₂)} {hg' : g' y₀ = z₀}
    (ν : RowFiniteContinuationCocycle (m₀.map (loopChainMap R g hg)) m₁)
    (ν' : RowFiniteContinuationCocycle (m₁.map (loopChainMap R g' hg')) m₂)
    (ν'' : RowFiniteContinuationCocycle
      (m₀.map (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) m₂)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜₁.comparison (ν.ν x)))
    (hε' : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜₁.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (ν'.ν y)))
    (hε'' : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (ν''.ν x)))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (m₀.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕)) n ≫
          homologyMap (ν''.directMap 𝓕) n =
      homologyMap (ν.directMap ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n ≫
        homologyMap (ν'.directMap 𝓕) n := by
  subst hm₀ hm₁ hm₂
  exact 𝓜₀.homologyMap_directMap_comp_of_augmentation_eq 𝓜₁ 𝓜₂ ν ν' ν'' hε hε' hε'' 𝓕 n

end BrownModel

namespace IsMorseSmale

/-! ### The identity -/

section Identity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (H : ((ContinuousMap.id Y).comp θ).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc x y z) S S)
  (K : Type) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  {μT : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset
      (X := TopCat.of (hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y))
      (hX.morseContinuationSpaceBoundary (ContinuousMap.id M) hX hf c c x y)).cubicalChainComplex
        R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y).toNat}
  {μ : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}

include K Γ hε in
/-- **The DG Morse direct map of the identity is the identity in homology, over any ring.** Let the
DG Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells, and suppose that at every critical point `x` of index `0` the chain
of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the
continuation spaces from `x` along the identity of `M` followed by the chains of the Latour cells.
Then the direct map along the identity of `M` and the identity of `Y`, for any homotopy `H` from
`θ` to itself and any marked homotopy `Tm`, with the coefficient morphism `𝓕 → id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`, is the identity of the DG Morse homology `H_n(M; 𝓕)`. -/
theorem homologyMap_dgMorseComplexDirectMap_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexDirectMap (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
      ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n = 𝟙 _ := by
  have hB := homologyMap_directMap_id_of_cocycle_eq
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) (morseBrownModel_cocycle ..)
    (hX.rowFiniteMorseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
      (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h h hf hf
      hc hc hdense hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T K Γ Γ hε
      hε hnorm) 𝓕 n
  -- The direct map is a direct map of Brown models after the identification with the row-finite
  -- twisted complex, read here in homology. The objects of the direct map are stated through
  -- `dgMorseComplex`, those of the identification through the twisted complex it unfolds to, so
  -- `rw` cannot rewrite across them, and the equations are pasted as terms.
  refine (cancel_mono (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc
    S).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n)).1 ?_
  exact ((hX.homologyMap_dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom
    (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ (ContinuousMap.id Y)
    (ContinuousMap.id_apply y₀) H Tm T ((DGLocalSystem.pullbackId R).inv.app 𝓕) n).trans
      (whisker_eq _ hB)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

include K Γ hε in
/-- **The DG Morse direct map of the identity is the identity in homology.** Over a coefficient
ring whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T` along the
identity of `M` represent fundamental classes of the continuation spaces, and let the DG Morse
complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain system
`Γ` on the Latour cells which represents classes fundamental at the minima. Then the direct map
along the identity of `M` and the identity of `Y`, for any homotopy `H` from `θ` to itself and any
marked homotopy `Tm`, with the coefficient morphism `𝓕 → id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`, is the identity of the DG Morse homology `H_n(M; 𝓕)`. This is
`homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`, whose hypothesis on augmentations holds
for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseComplexDirectMap_id [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
        TopCat.of (hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y))
      (fun x y ↦ hX.morseContinuationSpaceBoundary (ContinuousMap.id M) hX hf c c x y) μT)
    (hμT : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μT x y))
    (hμ : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      IsFundamentalClassRel (μ x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ μ)
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexDirectMap (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
      ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n = 𝟙 _ :=
  have hφ : IsMorseSmaleMap hX hX (ContinuousMap.id M) :=
    isMorseSmaleMap_id_iff.2 ((isMorseSmalePair_self_iff hX).2 h)
  homologyMap_dgMorseComplexDirectMap_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h h hf hf hc hc T Γ Γ hT hμT hμ
      hΓ hμ hΓ) 𝓕 n

end Identity

/-! ### Independence of the choices and composition -/

section Maps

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

omit [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)] in
include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse direct map in homology depends only on the based map `g`, over any ring.** Let
the DG Morse complexes of `f₀` and `f₁` with coefficients in the loop chains be Brown models,
through cell chain systems `Γ₀` and `Γ₁` on the Latour cells. Two direct maps along the same based
map `g`, built from maps `φ` and `φ'`, homotopies `H` and `Hφ'` comparing the collapse maps, marked
homotopies `Tm₀` and `Tm₀'`, and continuation chain systems `T` and `Tφ'`, agree in homology, with
coefficients in every DG local system `𝓕` on `(Y, y₀)`, as soon as at every critical point `x` of
index `0` of `f₀` the chain of the Latour cell of `x` has the augmentation
`∑ r, ε(T(x, r)) ε(Γ₁(r))`, and likewise for `Tφ'`. -/
theorem homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq
    {φ' : C(M, M')}
    (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ' x) = y₀)
    (Hφ' : (g.comp θ₀).Homotopy (θ.comp φ'))
    (Tm₀' : S₀.MarkedHomotopy
      (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
    (Tφ' : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ' hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ' hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (Tφ'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T 𝓕) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg Hφ' Tm₀' Tφ' 𝓕) n := by
  have hB := homologyMap_directMap_eq_of_cocycle_eq
    (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀)
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁)
    (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..)
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm₀ T)
    (hX₀.rowFiniteMorseDirectCocycle φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg
      Hφ' Tm₀' Tφ')
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hnorm)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg Hφ' Tm₀' Tφ' K Γ₀ Γ₁ hε₀ hε₁ hnorm') 𝓕 n
  -- Both direct maps are direct maps of Brown models after the identifications with the
  -- row-finite twisted complexes, read here in homology; as in the identity law, the equations are
  -- pasted as terms.
  refine (cancel_mono (homologyMap ((hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁
    S₁).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n)).1 ?_
  exact ((hX₀.homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom φ hX₁ h₀
    h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T 𝓕 n).trans (whisker_eq _ hB)).trans
      (hX₀.homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom φ' hX₁ h₀ h₁
        hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ' hθ g hg Hφ' Tm₀' Tφ' 𝓕 n).symm


omit [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)] in
include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse direct map in homology depends only on the based map `g`.** Over a coefficient
ring whose only unit is `1`, such as `ZMod 2`, let the DG Morse complexes of `f₀` and `f₁` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on the
Latour cells which represent classes fundamental at the minima. Two direct maps along the same
based map `g`, built from Morse–Smale maps `φ` and `φ'`, homotopies `H` and `Hφ'` comparing the
collapse maps, marked homotopies `Tm₀` and `Tm₀'`, and continuation chain systems `T` and `Tφ'`
representing fundamental classes of the continuation spaces, agree in homology, with coefficients
in every DG local system `𝓕` on `(Y, y₀)`. Compare
`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexDirectHom_eq`, over any ring, for two
continuation chain systems along the same `φ` joined by a given parametrized chain system. This is
`homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq`, whose hypotheses on augmentations hold for
chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseComplexDirectHom_eq_of_subsingleton_units [Subsingleton Rˣ]
    {φ' : C(M, M')}
    (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ' x) = y₀)
    (Hφ' : (g.comp θ₀).Homotopy (θ.comp φ'))
    (Tm₀' : S₀.MarkedHomotopy
      (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
    (Tφ' : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ' hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ' hX₁ hf₁ hc₁ x y z) S₀ S₁)
    {μTφ' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ' hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hφ' : IsMorseSmaleMap hX₀ hX₁ φ')
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hTφ' : Tφ'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ' hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ' hX₁ hf₁ c₀ c₁ x y) μTφ')
    (hμTφ' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μTφ' x y))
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
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T 𝓕) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ' hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ' hθ g hg Hφ' Tm₀' Tφ' 𝓕) n :=
  homologyMap_dgMorseComplexDirectHom_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
    hθφ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hθφ' Hφ' Tm₀' Tφ'
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hφ'.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ Tφ' Γ₀ Γ₁
      hTφ' hμTφ' hμ₀ hΓ₀ hμ₁ hΓ₁) 𝓕 n

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse direct map of a composite is the composite of the direct maps in homology, over
any ring.** Let the DG Morse complexes of `f₀`, `f₁` and `f₂` with coefficients in the loop chains
be Brown models, through cell chain systems `Γ₀`, `Γ₁` and `Γ₂` on the Latour cells, and let `T`,
`T'` and `T''` be continuation chain systems along `φ`, `ψ` and `ψ ∘ φ`. Suppose that at every
critical point `x` of index `0` of the source the chain of the Latour cell of `x` has the
augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the continuation spaces from `x` followed by
the chains of the Latour cells of the target, for each of the three. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, the direct map along `ψ ∘ φ` and `g' ∘ g`, with the coefficient morphism
`g^* g'^* 𝓕 → (g' ∘ g)^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is in homology the direct map
along `φ` and `g` with coefficients in `g'^* 𝓕` followed by the direct map along `ψ` and `g'`. -/
theorem homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq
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
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectMap (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
      hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
      ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕)) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n ≫
        homologyMap (hX₁.dgMorseComplexDirectHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
          hθ₂ g' hg' H' Tm₁ T' 𝓕) n := by
  have hB := homologyMap_directMap_comp_of_cocycle_eq
    (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀)
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁)
    (hX₂.morseBrownModel h₂ hf₂ hc₂ hdense₂ hθ₂ K Γ₂ hε₂)
    (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..)
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm₀ T)
    (hX₁.rowFiniteMorseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
      H' Tm₁ T')
    (hX₀.rowFiniteMorseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
      hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hnorm)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₁ h₂ hf₁
      hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' K Γ₁ Γ₂ hε₁ hε₂ hnorm')
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₂ hf₀
      hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g)
      (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' K Γ₀ Γ₂ hε₀ hε₂ hnorm'') 𝓕 n
  -- Each direct map is a direct map of Brown models after the identifications with the row-finite
  -- twisted complexes, read here in homology; as in the identity law, the equations are pasted as
  -- terms. The left side is `ν''_*` after `ι₀`, which `hB` splits as `ν'_* ∘ ν_*`, and the right
  -- side becomes the same once `ψ_*` and then `φ_*` are moved past the identifications.
  have e'' := hX₀.homologyMap_dgMorseComplexDirectMap_twistedCochainComplexIsoToRowFinite_hom
    (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g)
    (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
    ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕) n
  have eψ := hX₁.homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom ψ hX₂
    h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' 𝓕 n
  refine (cancel_mono (homologyMap ((hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂
    S₂).twistedCochainComplexIsoToRowFinite 𝓕.isDGRightModule).hom n)).1 ?_
  exact (e''.trans (whisker_eq _ hB)).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ eψ).trans
      (hX₀.homologyMap_dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom_assoc φ hX₁
        h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T
        ((DGLocalSystem.pullback R g' hg').obj 𝓕) n _))).symm


include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse direct map of a composite is the composite of the direct maps in homology.**
Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let the DG Morse complexes of
`f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell chain
systems on the Latour cells which represent classes fundamental at the minima, and let the
continuation chain systems `T`, `T'` and `T''` along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ`
represent fundamental classes of the continuation spaces. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, the direct map along `ψ ∘ φ` and `g' ∘ g`, with the coefficient morphism
`g^* g'^* 𝓕 → (g' ∘ g)^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is in homology the direct map
along `φ` and `g` with coefficients in `g'^* 𝓕` followed by the direct map along `ψ` and `g'`.
This is `homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq`, whose hypotheses on
augmentations hold for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseComplexDirectMap_comp [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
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
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectMap (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
      hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
      ((DGLocalSystem.pullbackComp R g' g hg' hg).inv.app 𝓕)) n =
      homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n ≫
        homologyMap (hX₁.dgMorseComplexDirectHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
          hθ₂ g' hg' H' Tm₁ T' 𝓕) n :=
  homologyMap_dgMorseComplexDirectMap_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀
    hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁
    hε₂
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hψ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₁ h₂ hf₁ hf₂ hc₁ hc₂ T' Γ₁ Γ₂
      hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (fun _ ↦ hψφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₂ hf₀ hf₂ hc₀ hc₂ T'' Γ₀ Γ₂
      hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂) 𝓕 n

end Maps

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
