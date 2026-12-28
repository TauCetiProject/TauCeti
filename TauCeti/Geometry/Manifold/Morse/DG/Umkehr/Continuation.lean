/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Identity

/-!
# The DG Morse Umkehr map along the identity between two Morse functions

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M` of dimension `n`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, twisting chain systems `S₀` and `S₁` on
their trajectory spaces, and `θ : M → Y` a map sending the critical points of both functions to
`y₀`. A continuation chain system `T` from `S₀` to `S₁` along the identity of `M` gives the cochain
pullback `id^* : C^*(f₁; 𝓕) → C^*(f₀; id^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`) and the Umkehr map
`id_! = D_{f₀}⁻¹ ∘ id^* ∘ D_{f₁} : C_*(-f₁; 𝓕) → C_*(-f₀; id^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) of Barraud, Damian, Humilière and
Oancea. A second continuation chain system `C` from `S₀` to `S₁` along the identity gives the
cochain continuation map `Ψᵀ_C : C^*(f₁; 𝓕) → C^*(f₀; 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainContinuationHom`) and, read backwards
(`TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`), the continuation map
`Ψ_C : C_*(-f₁; 𝓕) → C_*(-f₀; 𝓕)` of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`), the isomorphism of DG Morse
homology for a change of Morse function. This file shows that, read through the identification
`𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`,

* `id^*` is chain homotopic to `Ψᵀ_C`, and equal to it in DG Morse cohomology;
* `id_!` is `Ψ_C` in DG Morse homology, after identifying the shift by `n - n` with the identity:

the Umkehr map along the identity of `M` from the Morse data of `f₁` to those of `f₀` is the
continuation map. The identity law
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id` compares
`id_!` for a single Morse function with the identity instead.

The argument is the one of the identity law. The DG Morse complexes of `f₀` and `f₁` with
coefficients in the loop chains are Brown models
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`),
and both the continuation cocycle of the direct map built from `T` and the continuation cocycle of
`C` lift the identity of `Y` between them. Two such lifts preserving the augmentations of the
generators of index zero are joined by a parametrized cocycle
(`TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq`). Its transpose,
carried back by the reversal of loops, gives the chain homotopy on cochains, and the naturality of
Poincaré duality under continuation
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityIso_hom`)
and in the coefficients carries it to the Umkehr map.

The augmentation condition is the degree-zero condition `ε(Γ₀(x)) = ∑ r, ε(T(x, r)) ε(Γ₁(r))` at
the critical points `x` of index `0`, for the cell chain systems `Γ₀` and `Γ₁` on the Latour cells,
and likewise for `C`. The statements over any ring take it as a hypothesis. It holds over a ring
whose only unit is `1`, such as `ZMod 2`, for chain systems representing fundamental classes
(in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
`augment_chain_eq_sum_augment_mul_of_isRepresenting`),
and over any ring, `ℤ` included, for continuation chain systems signed by orientations of the
unstable manifolds (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_augmentationSign` through
`IsMorseSmalePair.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign`).

The private auxiliary declarations take the hypothesis that `θ` sends the critical points of `f₀`
to `y₀` a second time, as `hθφ` for `θ ∘ id`, the form in which the continuation cocycles along the
identity read it; rewriting with their lemmas needs it in that form. The main results take it once,
as `hθ₀`, and pass `hθ₀` for `hθφ`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq`,
  `homologyMap_dgMorseCochainPullbackHom_id_eq_dgMorseCochainContinuationHom_of_augment_eq`: over
  any ring, under the degree-zero conditions, the cochain pullback along the identity is the cochain
  continuation map, up to chain homotopy and in cohomology.
* `homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq`: over any
  ring, under the degree-zero conditions, the Umkehr map along the identity is the continuation map
  in homology.
* `homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom`: the same over a ring
  whose only unit is `1`, for chain systems representing fundamental classes.
* `homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_pairSign`: the same
  over any ring for continuation chain systems signed by orientations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7, 9 and 10.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ x = y₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (ContinuousMap.id M x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (H : ((ContinuousMap.id Y).comp θ).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T C : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- Two lifts of the identity between Brown models which preserve augmentations are joined by a
parametrized cocycle. The cocycles of the Brown models are given up to equations `𝓜.cocycle = m`
and `𝓝.cocycle = n`. -/
private theorem nonempty_rowFiniteParametrizedCocycle_of_cocycle_eq {K P Q : Type}
    {ind : P → ℤ} {indQ : Q → ℤ} (𝓜 : BrownModel Y y₀ K R P ind)
    (𝓝 : BrownModel Y y₀ K R Q indQ)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind}
    {n : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) Q indQ}
    (hm : 𝓜.cocycle = m) (hn : 𝓝.cocycle = n)
    (ν₀ ν₁ : RowFiniteContinuationCocycle
      (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) n)
    (hε₀ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓝.comparison (ν₀.ν x)))
    (hε₁ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓝.comparison (ν₁.ν x))) :
    Nonempty (RowFiniteParametrizedCocycle ν₀ ν₁) := by
  subst hm hn
  exact 𝓜.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq 𝓝 ν₀ ν₁
    fun x hx ↦ (hε₀ x hx).symm.trans (hε₁ x hx)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The continuation cocycle of `C` along the identity of `M`, in row-finite form, out of the image
of the Barraud–Cornea cocycle of `S₀` under `C_*(Ω id)`, the source of the lifts of the identity
between Brown models. -/
private noncomputable def rowFiniteMorseContinuationCocycleId :
    RowFiniteContinuationCocycle
      ((hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.map
        (loopChainMap R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)))
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite :=
  (hX₀.morseContinuationCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
    hθ₁ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) C).toRowFiniteOfMap
      (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ (ContinuousMap.id Y)
        (ContinuousMap.id_apply y₀) hc₀ S₀)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The entries of `rowFiniteMorseContinuationCocycleId` are those of the continuation cocycle of
`C`. -/
private theorem rowFiniteMorseContinuationCocycleId_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E) f₁) :
    (rowFiniteMorseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁
      C).ν x z =
      (hX₀.morseContinuationCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθφ hθ₁ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) C).ν x z :=
  (congrArg (fun ν ↦ ν x z) (ContinuationCocycle.toRowFiniteOfMap_ν
    (hX₀.morseContinuationCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
      hθ₁ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) C)
    (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ hθ₀ (ContinuousMap.id Y)
      (ContinuousMap.id_apply y₀) hc₀ S₀))).trans (ContinuationCocycle.toRowFinite_ν _ x z)

variable (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

variable {μT μC : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x
        y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f₁ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ).toNat}

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include K Γ₀ Γ₁ hε₀ hε₁ in
/-- The continuation cocycle of `C` along the identity, in row-finite form, preserves the
augmentations of the evaluated Latour cells at the minima under the degree-zero condition on the
chains of `C`. -/
private theorem augmentation_morseBrownModel_comparison_eq_morseContinuationCocycle
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ₁ K Γ₁ hε₁).comparison
          ((rowFiniteMorseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
            hθ₁ C).ν x)) :=
  augmentation_morseBrownModel_comparison_eq_of_loopChainAugmentation_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθ₁ C K Γ₀ Γ₁ hε₀ hε₁ hnorm _ (fun x r ↦ by
      rw [rowFiniteMorseContinuationCocycleId_ν, loopChainAugmentation_morseContinuationCocycle_ν])
    x hx

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The Barraud–Cornea cocycles of `S₀` for `id ∘ θ` and for `θ ∘ id` agree. -/
private theorem barraudCorneaCocycle_id_comp_eq_comp_id :
    hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := (ContinuousMap.id Y).comp θ)
        (comp_apply_criticalPoints_eq hθ₀ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)) hc₀
        S₀ =
      hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := θ.comp (ContinuousMap.id M)) hθφ hc₀ S₀ :=
  rfl

/-- The continuation cocycle of `C` along the identity of `M`, read out of the Barraud–Cornea
cocycle of `S₀` for `id ∘ θ`, the source of the direct cocycle along the identity of `Y`. -/
private noncomputable def morseContinuationCocycleId :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := (ContinuousMap.id Y).comp θ)
        (comp_apply_criticalPoints_eq hθ₀ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)) hc₀
        S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁) :=
  (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
    (barraudCorneaCocycle_id_comp_eq_comp_id hf₀ hc₀ hdense₀ hθ₀ hθφ)).comp
    (loopChain_isDGAlgebra Y y₀ R)
    (hX₀.morseContinuationCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθφ hθ₁ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) C)

/-- The entries of `morseContinuationCocycleId` are those of the continuation cocycle of `C`. -/
private theorem morseContinuationCocycleId_ν (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E) f₁) :
    (morseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C).ν x z =
      (hX₀.morseContinuationCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθφ hθ₁ (θ.comp (ContinuousMap.id M)) (fun _ ↦ rfl) C).ν x z := by
  rw [morseContinuationCocycleId, ContinuationCocycle.comp_ν_apply, ContinuationCocycle.ofEq_ν]
  simp [Matrix.one_apply]

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- The direct cocycle of `T` along the identity is joined to the continuation cocycle of `C` by a
parametrized cocycle, under the degree-zero conditions on the chains of `T` and `C`. -/
private theorem nonempty_parametrizedCocycle_morseDirectCocycle_id_morseContinuationCocycle
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0)) :
    Nonempty (ParametrizedCocycle
      (hX₀.morseDirectCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (morseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C)) := by
  obtain ⟨η⟩ := nonempty_rowFiniteParametrizedCocycle_of_cocycle_eq
    (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀)
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ₁ K Γ₁ hε₁) (morseBrownModel_cocycle ..)
    (morseBrownModel_cocycle ..)
    (hX₀.rowFiniteMorseDirectCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
    (rowFiniteMorseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm
      T K Γ₀ Γ₁ hε₀ hε₁ hnormT)
    (augmentation_morseBrownModel_comparison_eq_morseContinuationCocycle h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ₁ C K Γ₀ Γ₁ hε₀ hε₁ hnormC)
  exact ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ by simp) (fun x y ↦ by simp)
    (fun x y ↦ rowFiniteMorseDirectCocycle_ν ..)
    (fun x y ↦ (rowFiniteMorseContinuationCocycleId_ν ..).trans
      (morseContinuationCocycleId_ν ..).symm)⟩

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The Barraud–Cornea cochain cocycle of `S₀` for `θ ∘ id` is the image of the one for `θ` under
`C_*(Ω id)`: `map_loopChainMap_barraudCorneaCochainCocycle` at the identity of `Y`, stated for
`θ ∘ id` and `hθφ`, the form in which `ContinuationCocycle.ofEq_ν` rewrites
`morseContinuationCochainCocycleId`. -/
private theorem barraudCorneaCochainCocycle_comp_id_eq_map_id :
    hX₀.barraudCorneaCochainCocycle (θ := θ.comp (ContinuousMap.id M)) hf₀ hdense₀ hθφ hc₀ S₀ =
      (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
        (loopChainMap R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)) :=
  (hX₀.map_loopChainMap_barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ (ContinuousMap.id Y)
    (ContinuousMap.id_apply y₀) S₀).symm

/-- The cochain continuation cocycle of `C`, followed by the Kronecker cocycle into the image of the
Barraud–Cornea cochain cocycle of `S₀` under `C_*(Ω id)`: the target of the cochain continuation
cocycle of a direct map along the identity of `Y`. -/
private noncomputable def morseContinuationCochainCocycleId :
    ContinuationCocycle (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ₁ hc₁ S₁)
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
        (loopChainMap R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀))) :=
  (hX₀.morseContinuationCochainCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθφ hθ₁ C).comp (loopChain_isDGAlgebra Y y₀ R)
      (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (barraudCorneaCochainCocycle_comp_id_eq_map_id hf₀ hc₀ hdense₀ hθ₀ hθφ))

/-- The entries of `morseContinuationCochainCocycleId` are those of the cochain continuation
cocycle of `C`. -/
private theorem morseContinuationCochainCocycleId_ν (z : criticalPoints 𝓘(ℝ, E) f₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) :
    (morseContinuationCochainCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C).ν z x =
      (hX₀.morseContinuationCochainCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθφ hθ₁ C).ν z x := by
  rw [morseContinuationCochainCocycleId, ContinuationCocycle.comp_ν_apply,
    ContinuationCocycle.ofEq_ν]
  simp [Matrix.one_apply]

/-- A parametrized cocycle from the direct cocycle of `T` along the identity to the continuation
cocycle of `C`, transposed and carried back by the reversal of loops: a parametrized cocycle from
the cochain continuation cocycle of the direct map of `T` to that of `C`, read into the image of the
Barraud–Cornea cochain cocycle of `S₀` under `C_*(Ω id)`. -/
private noncomputable def morseDirectCochainParametrizedCocycleId
    (η : ParametrizedCocycle
      (hX₀.morseDirectCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (morseContinuationCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C)) :
    ParametrizedCocycle
      (hX₀.morseDirectCochainCocycle (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθ₀ hθφ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (morseContinuationCochainCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ₁ C) :=
  ((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
    (loopChainOpReversal Y y₀ R)).copy (barraudCorneaCochainCocycle_def ..).symm
    -- After the rewrites, the Barraud–Cornea cocycles for `id ∘ θ` and `θ` agree by definition.
    (by rw [loopChainMap_id, TwistingCocycle.map_id, barraudCorneaCochainCocycle_def]; rfl)
    (fun z x ↦ congr_fun₂ (morseDirectCochainCocycle_ν_eq_map_transpose ..).symm z x)
    (fun z x ↦ by
      rw [morseContinuationCochainCocycleId_ν, morseContinuationCochainCocycle_ν,
        ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, morseContinuationCocycleId_ν,
        map_zsmul_unit, loopChainOpReversal_op])

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback along the identity between two Morse functions is homotopic to
the cochain continuation map, over any ring.** Let the DG Morse complexes of `f₀` and `f₁` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` on the
Latour cells, and let `T` and `C` be continuation chain systems along the identity of `M` whose
chains from the critical points of index `0` satisfy the degree-zero condition
`ε(Γ₀(x)) = ∑ r, ε(T(x, r)) ε(Γ₁(r))`, and likewise for `C`. Then the cochain pullback
`id^* : C^*(f₁; 𝓕) → C^*(f₀; id^* 𝓕)` built from `T`, for any homotopy `H` of collapse maps and any
marked homotopy `Tm`, is chain homotopic to the cochain continuation map of `C` followed by the
identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseCochainPullbackHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθ₀ hθ₀ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕)
      (hX₀.dgMorseCochainContinuationHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ C 𝓕 ≫
        (hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackId R).inv.app 𝓕))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_id_morseContinuationCocycle h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₀ hθ₁ H Tm T C K Γ₀ Γ₁ hε₀ hε₁ hnormT hnormC
  refine ⟨(Homotopy.ofEq (dgMorseCochainPullbackHom_def ..)).trans
    ((((morseDirectCochainParametrizedCocycleId h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₀ hθ₁ H
      Tm T C η).homotopy 𝓕.isDGRightModule).compRight _).symm.trans (Homotopy.ofEq ?_))⟩
  rw [hX₀.dgMorseCochainContinuationHom_def (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ₁ C 𝓕, dgMorseCochainComplexFunctor_map,
    morseContinuationCochainCocycleId.eq_1 h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₀ hθ₁ C,
    ContinuationCocycle.continuationHom_comp]
  -- The objects of the composites are the twisted complexes behind the DG Morse cochain complexes,
  -- which `rw` does not unfold, so the last steps are chained as terms.
  exact (Category.assoc _ _ _).trans (whisker_eq _
    (ContinuationCocycle.continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv _
      (barraudCorneaCochainCocycle_comp_id_eq_map_id hf₀ hc₀ hdense₀ hθ₀ hθ₀) 𝓕))

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse cochain pullback along the identity between two Morse functions is the cochain
continuation map in cohomology, over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq`, in
every degree of DG Morse
cohomology, the cochain pullback along the identity built from `T` is the cochain continuation map
of `C` followed by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem homologyMap_dgMorseCochainPullbackHom_id_eq_dgMorseCochainContinuationHom_of_augment_eq
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ₀ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap (hX₀.dgMorseCochainContinuationHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθ₁ C 𝓕) n ≫
        homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n :=
  ((nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ H Tm T C K Γ₀ Γ₁ hε₀ hε₁ hnormT hnormC
      𝓕).some.homologyMap_eq n).trans (homologyMap_comp _ _ n)

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map along the identity between two Morse functions is the continuation
map, over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq`, in
every degree of DG Morse
homology, the Umkehr map `id_! = D_{f₀}⁻¹ ∘ id^* ∘ D_{f₁}` built from `T`, from the DG Morse complex
of `-f₁` to that of `-f₀`, is the continuation map from `-f₁` to `-f₀` of the backward reading of
`C` (`TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`), followed by the
identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId` and the identification of the
shift by `dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθ₀ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) k =
      homologyMap ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C) 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) k := by
  obtain ⟨hP⟩ :=
    nonempty_homotopy_dgMorseCochainPullbackHom_id_dgMorseCochainContinuationHom_of_augment_eq h₀ h₁
      hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ H Tm T C K Γ₀ Γ₁ hε₀ hε₁ hnormT hnormC 𝓕
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate (hθφ := hθ₀)]
  refine ((hP.shiftedConjugate _ _).homologyMap_eq k).trans ?_
  congr 1
  -- Conjugating by the Poincaré dualities, the identification of coefficients passes through the
  -- duality of `f₀` by its naturality, and the cochain continuation map becomes the continuation
  -- map of `-f` by the naturality of the duality under continuation.
  refine (Iso.shiftedConjugate_comp_shift_map _ _ _ _ _ _ ((Iso.eq_inv_comp _).2
    ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (hX₀.dgMorsePoincareDualityIso_hom_naturality hf₀ hdense₀ hθ₀ hc₀ S₀
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)).symm)))).symm.trans ?_
  refine (eq_whisker (Iso.shiftedConjugate_eq_comp_shiftFunctorZero'_inv_app _ _ _ _
    (dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityIso_hom hX₀ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁ C 𝓕)) _).trans ?_
  exact (Category.assoc _ _ _).trans (whisker_eq _
    ((shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
      ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.naturality _).symm)

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The DG Morse Umkehr map along the identity between two Morse functions is the continuation
map.** Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let `f₀` and `f₁` have
Morse–Smale pseudo-gradients forming a Morse–Smale pair, let the continuation chain systems `T` and
`C` along the identity of `M` represent fundamental classes of the continuation spaces, and let the
DG Morse complexes of `f₀` and `f₁` with coefficients in the loop chains be Brown models, through
cell chain systems `Γ₀` and `Γ₁` on the Latour cells representing classes fundamental at the
minima. Then, in every degree of DG Morse homology, the Umkehr map `id_!` from `-f₁` to `-f₀` built
from `T` is the continuation map of the backward reading of `C`, followed by the identification
`𝓕 ≅ id^* 𝓕` and the identification of the shift by `dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    (hp : hX₀.IsMorseSmalePair hX₁)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hC : C.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y) μC)
    (hμC : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E) f₁),
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μC x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθ₀ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) k =
      homologyMap ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C) 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) k :=
  have hφ : IsMorseSmaleMap hX₀ hX₁ (ContinuousMap.id M) := isMorseSmaleMap_id_iff.2 hp
  homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ H Tm T C K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁ hT
      hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ C Γ₀ Γ₁ hC
      hμC hμ₀ hΓ₀ hμ₁ hΓ₁) 𝓕 k

include K Γ₀ Γ₁ hε₀ hε₁ in
/-- **The integral DG Morse Umkehr map along the identity between two Morse functions is the
continuation map.** Over any commutative ring, `ℤ` included, let `f₀` and `f₁` have Morse–Smale
pseudo-gradients forming a Morse–Smale pair, with orientations `𝔬₀` and `𝔬₁` of their unstable
manifolds, let the `0`-chains of the continuation chain systems `T` and `C` along the identity of
`M` from the critical points of index `0` give every configuration the sign of its end
(`TauCeti.IsAdaptedPseudoGradient.pairSign`), and let the DG Morse complexes of `f₀` and `f₁` with
coefficients in the loop chains be Brown models, through cell chain systems `Γ₀` and `Γ₁` whose
chains at the minima have the augmentation signs of `𝔬₀` and `𝔬₁` as augmentations. Then, in every
degree of DG Morse homology, the Umkehr map `id_!` from `-f₁` to `-f₀` built from `T` is the
continuation map of the backward reading of `C`, followed by the identification `𝓕 ≅ id^* 𝓕` and
the identification of the shift by `dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_pairSign
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    (hp : hX₀.IsMorseSmalePair hX₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (hC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f₁)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ y)
        (v : hX₀.morseContinuationSpace (ContinuousMap.id M) hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (C.chain x y 0) v =
          (hX₀.pairSign hX₁ (𝔬₀.chart x) (𝔬₁.chart y) (𝔬₀.orientation x) (𝔬₁.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθ₀ hθ₁ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) k =
      homologyMap ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C) 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) k :=
  homologyMap_dgMorseComplexUmkehrHom_id_eq_dgMorseComplexContinuationHom_of_augment_eq h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ H Tm T C K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ (isMorseSmaleMap_id_iff.2 hp).augment_chain_eq_sum_augment_mul_of_augmentationSign h₀
      h₁ hf₀ T 𝔬₀ 𝔬₁ (fun _ hx y v ↦
        hp.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT hx y v)
      Γ₀ Γ₁ hΓ₀ hΓ₁)
    (fun _ ↦ (isMorseSmaleMap_id_iff.2 hp).augment_chain_eq_sum_augment_mul_of_augmentationSign h₀
      h₁ hf₀ C 𝔬₀ 𝔬₁ (fun _ hx y v ↦
        hp.zeroEquiv_chain_eq_augmentationSign_mul_of_pairSign h₀ h₁ hf₀ C 𝔬₀ 𝔬₁ hC hx y v)
      Γ₀ Γ₁ hΓ₀ hΓ₁) 𝓕 k

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
