/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftedConjugate
public import TauCeti.AlgebraicTopology.DGLocalSystem.TwistedPullback
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.Signed
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The DG Morse cochain pullback and Umkehr map along the identity

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `S` a twisting chain system on its trajectory spaces, and `θ : M → Y` a map
sending every critical point to `y₀`. A continuation chain system `T` along the identity of `M`
gives the cochain pullback `id^* : C^*(M; 𝓕) → C^*(M; id^* 𝓕)` of DG Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`) and the Umkehr map
`id_! = D_M⁻¹ ∘ id^* ∘ D_M` of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`). Both are quasi-isomorphisms over any
ring as soon as the diagonal chains of `T` have unit augmentation
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.quasiIso_dgMorseCochainPullbackHom_id`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.quasiIso_dgMorseComplexUmkehrHom_id`). This file
shows that they are the identity, read through the identification `𝓕 ≅ id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`: the identity law `id_! = id` of the Umkehr maps of Barraud,
Damian, Humilière and Oancea.

The hypotheses are those under which the DG Morse direct map of the identity is the identity in
homology over an arbitrary coefficient ring
(`homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`):
the DG Morse complex with coefficients in the loop chains is a Brown model
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), through a cell chain system `Γ` on the Latour
cells, and at every critical point `x` of index `0` the chain of the Latour cell of `x` has the
augmentation `∑ r, ε(T(x, r)) ε(Γ(r))`. Two sources of this condition give the two specialized
forms of the identity law:

* over a coefficient ring whose only unit is `1`, as `ZMod 2`, it holds when `T` represents
  fundamental classes of the continuation spaces and `Γ` classes fundamental at the minima
  (`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_id`,
  `IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id`);
* over any commutative ring, `ℤ` included, it holds for every `Γ` when the `0`-chains of `T` from
  the minima count every rigid continuation configuration with the sign of its end for an
  orientation `𝔬` of the unstable manifolds, at both ends
  (`IsMorseSmale.augment_chain_eq_sum_augment_mul_of_pairSign_self` in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).
  This is the integral identity law
  (`IsMorseSmale.homologyMap_dgMorseCochainPullbackHom_id_of_pairSign`,
  `IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id_of_pairSign`).

The argument is the dual of the one for direct maps. There, the direct map of the identity is a
direct map of Brown models lifting the identity, which is the identity in homology. Here a direct
map in homology does not suffice: the cochain pullback is the continuation map of the transpose of
the direct cocycle, and transposition acts on cocycles, not on maps. So the Brown model is used to
join the direct cocycle of the identity to the identity cocycle by a parametrized cocycle
(`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq`), which on the
finitely many critical points is a parametrized cocycle of finite cocycles
(`TauCeti.ParametrizedCocycle.ofRowFinite`;
`IsMorseSmale.nonempty_parametrizedCocycle_morseDirectCocycle_id_refl_of_augment_eq` in
`TauCeti.IsAdaptedPseudoGradient`). Its transpose, carried back by the reversal of loops
(`TauCeti.ParametrizedCocycle.transpose`), joins the cochain continuation cocycle of the identity
to the identity matrix, and its homotopy joins the cochain pullback to the identification of
coefficients (`IsMorseSmale.nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq`).
Conjugating by the chain-level Poincaré duality, whose naturality in the coefficients cancels the
two dualities, gives the Umkehr map
(`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `nonempty_parametrizedCocycle_morseDirectCocycle_id_refl_of_augment_eq`: the direct cocycle of
  the identity is joined to the identity cocycle by a parametrized cocycle.
* `nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq`,
  `homologyMap_dgMorseCochainPullbackHom_id_of_augment_eq`: the cochain pullback along the identity
  is the identity, up to chain homotopy and in cohomology.
* `homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq`: the Umkehr map along the identity is the
  identity in homology.

Over a coefficient ring whose only unit is `1`, for chains of fundamental classes:
`homologyMap_dgMorseCochainPullbackHom_id` and `homologyMap_dgMorseComplexUmkehrHom_id`. Over any
commutative ring, for signed continuation chain systems:
`homologyMap_dgMorseCochainPullbackHom_id_of_pairSign` and
`homologyMap_dgMorseComplexUmkehrHom_id_of_pairSign`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations) and
  Chapters 7, 9 and 10.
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

/-- A lift of the identity from a Brown model to itself which preserves augmentations is joined by
a parametrized cocycle to a continuation cocycle with the rows of the identity continuation
cocycle. The cocycle of the Brown model is given up to an equation `𝓜.cocycle = m`. -/
private theorem exists_rowFiniteParametrizedCocycle_refl_of_cocycle_eq {K P : Type}
    {ind : P → ℤ} (𝓜 : BrownModel Y y₀ K R P ind)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind}
    (hm : 𝓜.cocycle = m)
    (ν : RowFiniteContinuationCocycle
      (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) m,
      ν'.ν = (RowFiniteContinuationCocycle.refl m (loopChain_isDGAlgebra Y y₀ R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  subst hm
  exact 𝓜.exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq ν hε

variable (K : Type) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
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
/-- **The direct cocycle of the identity is joined to the identity cocycle, over any ring.** Let the
DG Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells, and suppose that at every critical point `x` of index `0` the chain
of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of the chains of the
continuation spaces from `x` along the identity of `M` followed by the chains of the Latour cells.
Then the continuation cocycle of the direct map along the identity of `M` and of `Y` is joined by
a parametrized cocycle to the identity continuation cocycle of the Barraud–Cornea cocycle. -/
theorem nonempty_parametrizedCocycle_morseDirectCocycle_id_refl_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0)) :
    Nonempty (ParametrizedCocycle
      (hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S))) := by
  obtain ⟨ν', hν', ⟨η⟩⟩ := exists_rowFiniteParametrizedCocycle_refl_of_cocycle_eq
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) (morseBrownModel_cocycle ..)
    (hX.rowFiniteMorseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
      (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
    (augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq h h hf hf
      hc hc hdense hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T K Γ Γ hε
      hε hnorm)
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)⟩
  · simp
  · simp
  · exact rowFiniteMorseDirectCocycle_ν ..
  · rw [hν', RowFiniteContinuationCocycle.refl_ν, ContinuationCocycle.refl_ν, Matrix.one_apply,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

/-- A parametrized cocycle from the direct cocycle of the identity to the identity cocycle,
transposed and carried back by the reversal of loops: a parametrized cocycle from the cochain
continuation cocycle of the identity to the identity matrix, from the Barraud–Cornea cochain cocycle
to its image under `C_*(Ω id)`, which is the same cocycle. -/
private noncomputable def morseDirectCochainParametrizedCocycleId
    (η : ParametrizedCocycle
      (hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S))) :
    ParametrizedCocycle
      (hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (by rw [loopChainMap_id, TwistingCocycle.map_id])) :=
  ((η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
    (loopChainOpReversal Y y₀ R)).copy (barraudCorneaCochainCocycle_def ..).symm
    -- After the rewrites, the Barraud–Cornea cocycles for `id ∘ θ` and `θ` agree by definition.
    (by rw [loopChainMap_id, TwistingCocycle.map_id, barraudCorneaCochainCocycle_def]; rfl)
    (fun z x ↦ by
      simp only [ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, map_zsmul_unit,
        loopChainOpReversal_op]
      exact (morseDirectCochainCocycle_ν ..).symm)
    (fun z x ↦ by
      -- The identity cocycle is read from the Barraud–Cornea cocycle for `θ`, which the one for
      -- `id ∘ θ` is by definition.
      change (((ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).transpose
          (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
            (loopChainOpReversal Y y₀ R)).ν z x = _
      rw [ContinuationCocycle.transpose_refl, ContinuationCocycle.map_refl,
        ContinuationCocycle.refl_ν, ContinuationCocycle.ofEq_ν])

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is homotopic to the identity, over any
ring.** Let the DG Morse complex of `f` with coefficients in the loop chains be a Brown model,
through a cell chain system `Γ` on the Latour cells, and suppose that at every critical point `x`
of index `0` the chain of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))` of
the chains of the continuation spaces from `x` along the identity of `M` followed by the chains of
the Latour cells. Then the cochain pullback `id^* : C^*(M; 𝓕) → C^*(M; id^* 𝓕)` along the identity
of `M` and of `Y`, for any homotopy `H` from `θ` to itself and any marked homotopy `Tm`, is chain
homotopic to the morphism induced by the identification `𝓕 ≅ id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕)
      ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_id_refl_of_augment_eq h hf hc
    hdense hθ H Tm T K Γ hε hnorm
  rw [hX.dgMorseCochainPullbackHom_def (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ
    hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕, dgMorseCochainComplexFunctor_map,
    ← ContinuationCocycle.continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv _
      (by rw [loopChainMap_id, TwistingCocycle.map_id])]
  exact ⟨(((morseDirectCochainParametrizedCocycleId h hf hc hdense hθ H Tm T η).homotopy
    𝓕.isDGRightModule).compRight _).symm⟩

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is the identity in cohomology, over any
ring.** Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq`, the
cochain pullback along the identity of `M` and of `Y` is, in every degree of DG Morse cohomology,
the map induced by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem homologyMap_dgMorseCochainPullbackHom_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n :=
  (nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    hnorm 𝓕).some.homologyMap_eq n

include K Γ hε in
/-- **The DG Morse Umkehr map along the identity is the identity in homology, over any ring.**
Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq`, the Umkehr
map `id_! = D_M⁻¹ ∘ id^* ∘ D_M` along the identity of `M` and of `Y` is, in every degree of DG
Morse homology, the map induced by the identification `𝓕 ≅ id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`, followed by the identification of the shift by
`dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n := by
  obtain ⟨hP⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_id_of_augment_eq h hf hc hdense hθ H
    Tm T K Γ hε hnorm 𝓕
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate (hθφ := hθ)]
  refine ((hP.shiftedConjugate _ _).homologyMap_eq n).trans ?_
  congr 1
  -- The naturality of the Poincaré duality moves the identification of coefficients past it,
  -- leaving the shifted conjugate of the identity.
  refine Eq.trans ?_ (whisker_eq _ (Iso.shiftedConjugate_id (hX.dgMorsePoincareDualityIso hf hdense
    hθ hc S ((DGLocalSystem.pullback R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)).obj 𝓕))))
  rw [Iso.shiftedConjugate_def, CategoryTheory.Functor.map_id, Category.id_comp]
  -- The objects of the naturality square are stated through the coefficient functors, those of
  -- the goal through the complexes they unfold to, so `rw` cannot rewrite across them.
  exact (Iso.shiftedConjugate_def _ _ _).trans ((Category.assoc _ _ _).symm.trans ((eq_whisker
    (hX.dgMorsePoincareDualityIso_hom_naturality hf hdense hθ hc S _).symm _).trans
      (Category.assoc _ _ _)))

/-! ### Chains of fundamental classes over a ring whose only unit is `1` -/

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is the identity in cohomology.** Over a
coefficient ring whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T`
along the identity of `M` represent fundamental classes of the continuation spaces, and let the DG
Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells which represents classes fundamental at the minima. Then the cochain
pullback along the identity of `M` and of `Y` is, in every degree of DG Morse cohomology, the map
induced by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. This is
`homologyMap_dgMorseCochainPullbackHom_id_of_augment_eq`, whose hypothesis on augmentations holds
for chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseCochainPullbackHom_id [Subsingleton Rˣ]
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
    homologyMap (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n :=
  have hφ : IsMorseSmaleMap hX hX (ContinuousMap.id M) :=
    isMorseSmaleMap_id_iff.2 ((isMorseSmalePair_self_iff hX).2 h)
  homologyMap_dgMorseCochainPullbackHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h h hf hf hc hc T Γ Γ hT hμT hμ
      hΓ hμ hΓ) 𝓕 n

include K Γ hε in
/-- **The DG Morse Umkehr map along the identity is the identity in homology.** Under the
hypotheses of `homologyMap_dgMorseCochainPullbackHom_id` (a coefficient ring whose only unit is
`1`, and chains of fundamental classes), the Umkehr map `id_! = D_M⁻¹ ∘ id^* ∘ D_M` along the
identity of `M` and of `Y` is, in every degree of DG Morse homology, the map induced by the
identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`, followed by the identification
of the shift by `dim M - dim M` with the identity. This is
`homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq`, whose hypothesis on augmentations holds for
chains of fundamental classes over such a ring. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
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
    homologyMap (hX.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n :=
  have hφ : IsMorseSmaleMap hX hX (ContinuousMap.id M) :=
    isMorseSmaleMap_id_iff.2 ((isMorseSmalePair_self_iff hX).2 h)
  homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ ↦ hφ.augment_chain_eq_sum_augment_mul_of_isRepresenting h h hf hf hc hc T Γ Γ hT hμT hμ
      hΓ hμ hΓ) 𝓕 n

/-! ### Signed continuation chain systems over any ring -/

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is the identity in cohomology, with signed
continuation chain systems, over any ring.** Let the DG Morse complex of `f` with coefficients in
the loop chains be a Brown model, through a cell chain system `Γ` on the Latour cells, and let `T`
be a continuation chain system along the identity of `M` from `X` to itself, with coefficients in
any commutative ring, whose `0`-chains from the critical points of index `0` give every
configuration the sign of its end for one orientation `𝔬`, at both ends. Then the cochain pullback
along the identity of `M` and of `Y`, for any homotopy `H` from `θ` to itself and any marked
homotopy `Tm`, is, in every degree of DG Morse cohomology, the map induced by the identification
`𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. Such `T` exist over `ℤ` under the hypotheses
of `IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_morseOrientation`. -/
theorem homologyMap_dgMorseCochainPullbackHom_id_of_pairSign (𝔬 : MorseOrientation f X)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y)
        (v : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX.pairSign hX (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n :=
  homologyMap_dgMorseCochainPullbackHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ hx ↦ augment_chain_eq_sum_augment_mul_of_pairSign_self h hf T 𝔬 hT Γ hx) 𝓕 n

include K Γ hε in
/-- **The integral identity law of DG Morse Umkehr maps.** Under the hypotheses of
`homologyMap_dgMorseCochainPullbackHom_id_of_pairSign` (a Morse Brown model and a continuation
chain system along the identity whose `0`-chains from the minima are signed by an orientation `𝔬`
of the unstable manifolds), over any commutative ring, `ℤ` included, the Umkehr map
`id_! = D_M⁻¹ ∘ id^* ∘ D_M` along the identity of `M` and of `Y` is, in every degree of DG Morse
homology, the map induced by the identification `𝓕 ≅ id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`, followed by the identification of the shift by
`dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexUmkehrHom_id_of_pairSign
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] (𝔬 : MorseOrientation f X)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y)
        (v : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX.pairSign hX (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense
      hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n :=
  homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε
    (fun _ hx ↦ augment_chain_eq_sum_augment_mul_of_pairSign_self h hf T 𝔬 hT Γ hx) 𝓕 n

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
