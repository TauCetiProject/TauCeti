/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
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
homology (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id`):
the coefficient ring has `1` as its only unit, as `ZMod 2` does; `T` represents fundamental classes
of the continuation spaces; and the DG Morse complex with coefficients in the loop chains is a
Brown model (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), through a cell chain system on the
Latour cells representing classes fundamental at the minima.

The argument is the dual of the one for direct maps. There, the direct map of the identity is a
direct map of Brown models lifting the identity, which is the identity in homology. Here a direct
map in homology does not suffice: the cochain pullback is the continuation map of the transpose of
the direct cocycle, and transposition acts on cocycles, not on maps. So the Brown model is used to
join the direct cocycle of the identity to the identity cocycle by a parametrized cocycle
(`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq`), which on the
finitely many critical points is a parametrized cocycle of finite cocycles
(`TauCeti.ParametrizedCocycle.ofRowFinite`;
`IsMorseSmale.nonempty_parametrizedCocycle_morseDirectCocycle_id_refl` in
`TauCeti.IsAdaptedPseudoGradient`). Its transpose, carried back by the reversal of loops
(`TauCeti.ParametrizedCocycle.transpose`), joins the cochain continuation cocycle of the identity
to the identity matrix, and its homotopy joins the cochain pullback to the identification of
coefficients (`IsMorseSmale.nonempty_homotopy_dgMorseCochainPullbackHom_id`). Conjugating by the
chain-level Poincaré duality, whose naturality in the coefficients cancels the two dualities, gives
the Umkehr map (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `nonempty_parametrizedCocycle_morseDirectCocycle_id_refl`: the direct cocycle of the identity is
  joined to the identity cocycle by a parametrized cocycle.
* `nonempty_homotopy_dgMorseCochainPullbackHom_id`, `homologyMap_dgMorseCochainPullbackHom_id`: the
  cochain pullback along the identity is the identity, up to chain homotopy and in cohomology.
* `homologyMap_dgMorseComplexUmkehrHom_id`: the Umkehr map along the identity is the identity in
  homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7, 9 and 10.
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
/-- **The direct cocycle of the identity is joined to the identity cocycle.** Over a coefficient
ring whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T` along the
identity of `M` represent fundamental classes of the continuation spaces, and let the DG Morse
complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain system
`Γ` on the Latour cells which represents classes fundamental at the minima. Then the continuation
cocycle of the direct map along the identity of `M` and of `Y` is joined by a parametrized cocycle
to the identity continuation cocycle of the Barraud–Cornea cocycle. -/
theorem nonempty_parametrizedCocycle_morseDirectCocycle_id_refl [Subsingleton Rˣ]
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
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ μ) :
    Nonempty (ParametrizedCocycle
      (hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S))) := by
  have hφ : IsMorseSmaleMap hX hX (ContinuousMap.id M) :=
    isMorseSmaleMap_id_iff.2 ((isMorseSmalePair_self_iff hX).2 h)
  obtain ⟨ν', hν', ⟨η⟩⟩ := exists_rowFiniteParametrizedCocycle_refl_of_cocycle_eq
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) (morseBrownModel_cocycle ..)
    (hX.rowFiniteMorseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
      (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
    (hφ.augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle h h hf hf hc hc
      hdense hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T K Γ Γ hε hε hT
      hμT hμ hΓ hμ hΓ)
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)⟩
  · simp
  · simp
  · exact rowFiniteMorseDirectCocycle_ν ..
  · rw [hν', RowFiniteContinuationCocycle.refl_ν, ContinuationCocycle.refl_ν, Matrix.one_apply,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl

variable (hX S) in
/-- The identity matrix, as a continuation cocycle from the Barraud–Cornea cochain cocycle to its
image under `C_*(Ω id)`, which is the same cocycle. -/
private noncomputable def reflCochainCocycle :
    ContinuationCocycle (hX.barraudCorneaCochainCocycle hf hdense hθ hc S)
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).map
        (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀))) where
  ν := (1 : Matrix _ _ _)
  mem_graded z x := by
    simpa only [ContinuationCocycle.refl_ν] using
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S)).mem_graded z x
  continuation z x := by
    rw [loopChainMap_id, TwistingCocycle.map_id]
    simpa only [ContinuationCocycle.refl_ν] using
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S)).continuation z x

omit [Countable ι] in
/-- The entries of `reflCochainCocycle` are those of the identity matrix. -/
private theorem reflCochainCocycle_ν :
    (reflCochainCocycle hX hf hc hdense hθ S).ν = (1 : Matrix _ _ _) :=
  rfl

/-- A parametrized cocycle from the direct cocycle of the identity to the identity cocycle,
transposed and carried back by the reversal of loops: a parametrized cocycle from the cochain
continuation cocycle of the identity to `reflCochainCocycle`. -/
private noncomputable def morseDirectCochainParametrizedCocycleId
    (η : ParametrizedCocycle
      (hX.morseDirectCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        (hX.barraudCorneaCocycle hf hdense hθ hc S))) :
    ParametrizedCocycle
      (hX.morseDirectCochainCocycle (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T)
      (reflCochainCocycle hX hf hc hdense hθ S) :=
  let η' := (η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
    (loopChainOpReversal Y y₀ R)
  { h := η'.h
    mem_graded := η'.mem_graded
    parametrized := fun z x ↦ by
      have h' := η'.parametrized z x
      simp only [ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, map_zsmul_unit,
        loopChainOpReversal_op] at h'
      rw [hX.morseDirectCochainCocycle_ν (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ
        hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T z x, reflCochainCocycle_ν]
      -- `h'` contains the direct cocycle of the identity, whose hypothesis `θ (id x) = y₀` is
      -- supplied by `hθ`; this is type-correct only after unfolding `ContinuousMap.id`, so `rw`
      -- does not find the Kronecker entry of `h'`, and `erw` is used.
      erw [ContinuationCocycle.transpose_ν] at h'
      -- The transposed Kronecker entry, read through the reversal of loops, is the Kronecker entry.
      have hκ : (InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) f z)).negOnePow •
          GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
            (loopChainReversal Y y₀ R ((1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) x z)) =
          (1 : Matrix _ _ (loopChainAlgebra Y y₀ R)) z x := by
        by_cases hxz : x = z
        · subst hxz
          simp
        · simp [Matrix.one_apply_ne hxz, Matrix.one_apply_ne (Ne.symm hxz)]
      rw [ContinuationCocycle.refl_ν, map_zsmul_unit, loopChainOpReversal_op, hκ] at h'
      rw [loopChainMap_id, TwistingCocycle.map_id, barraudCorneaCochainCocycle_def]
      exact h' }

omit [Countable ι] in
/-- The continuation map of `reflCochainCocycle`, followed by the identification of the
coefficients pulled back along the identity, is the morphism of DG Morse cochain complexes induced
by `𝓕 ≅ id^* 𝓕`. -/
private theorem reflCochainCocycle_continuationHom_comp (𝓕 : DGLocalSystem Y y₀ R) :
    (reflCochainCocycle hX hf hc hdense hθ S).continuationHom 𝓕.isDGRightModule ≫
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc
          S).twistedCochainComplexRestrictScalarsObjIso
            (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)) 𝓕).inv =
      (hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕) := by
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f,
    ContinuationCocycle.continuationHom_f_apply, reflCochainCocycle_ν, continuationMap_kronecker,
    LinearMap.id_apply, dgMorseCochainComplexFunctor_map,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  funext x
  rw [Function.comp_apply, LinearEquiv.symm_apply_eq,
    DGLocalSystem.restrictScalarsEquiv_pullbackId_inv_app_apply]

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is homotopic to the identity.** Over a
coefficient ring whose only unit is `1`, such as `ZMod 2`, let the continuation chain system `T`
along the identity of `M` represent fundamental classes of the continuation spaces, and let the DG
Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells which represents classes fundamental at the minima. Then the cochain
pullback `id^* : C^*(M; 𝓕) → C^*(M; id^* 𝓕)` along the identity of `M` and of `Y`, for any
homotopy `H` from `θ` to itself and any marked homotopy `Tm`, is chain homotopic to the morphism
induced by the identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_id [Subsingleton Rˣ]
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
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX.dgMorseCochainPullbackHom (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕)
      ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullbackId R).inv.app 𝓕))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_id_refl h hf hc hdense hθ H Tm T K
    Γ hε hT hμT hμ hΓ
  rw [hX.dgMorseCochainPullbackHom_def (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ
    hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T 𝓕,
    ← reflCochainCocycle_continuationHom_comp]
  exact ⟨(((morseDirectCochainParametrizedCocycleId h hf hc hdense hθ H Tm T η).homotopy
    𝓕.isDGRightModule).compRight _).symm⟩

include K Γ hε in
/-- **The DG Morse cochain pullback along the identity is the identity in cohomology.** Under the
hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_id`, the cochain pullback along the
identity of `M` and of `Y` is, in every degree of DG Morse cohomology, the map induced by the
identification `𝓕 ≅ id^* 𝓕` of `TauCeti.DGLocalSystem.pullbackId`. -/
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
  (nonempty_homotopy_dgMorseCochainPullbackHom_id h hf hc hdense hθ H Tm T K Γ hε hT hμT hμ hΓ
    𝓕).some.homologyMap_eq n

include K Γ hε in
/-- **The DG Morse Umkehr map along the identity is the identity in homology.** Under the
hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_id`, the Umkehr map
`id_! = D_M⁻¹ ∘ id^* ∘ D_M` along the identity of `M` and of `Y` is, in every degree of DG Morse
homology, the map induced by the identification `𝓕 ≅ id^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackId`, followed by the identification of the shift by
`dim M - dim M` with the identity. -/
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
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n := by
  obtain ⟨hP⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_id h hf hc hdense hθ H Tm T K Γ hε hT
    hμT hμ hΓ 𝓕
  rw [dgMorseComplexUmkehrHom_def (hθφ := hθ)]
  refine ((((hP.shift (Module.finrank ℝ E : ℤ)).compRight _).compLeft _).homologyMap_eq n).trans ?_
  congr 1
  -- For a shift `b` by zero, the composition isomorphism `X⟦d⟧ ≅ X⟦d⟧⟦b⟧` is the inverse of the
  -- shift by zero at `X⟦d⟧`.
  have hz : ∀ (b : ℤ) (hb : b = 0) (hd : (Module.finrank ℝ E : ℤ) + b = Module.finrank ℝ E)
      (B : CochainComplex (ModuleCat R) ℤ),
      (shiftFunctorAdd' _ (Module.finrank ℝ E : ℤ) b _ hd).hom.app B =
        (shiftFunctorZero' _ b hb).inv.app (B⟦(Module.finrank ℝ E : ℤ)⟧) := by
    rintro b rfl hd B
    rw [shiftFunctorAdd'_add_zero_hom_app, shiftFunctorZero'_eq_shiftFunctorZero]
  -- The objects of the naturality square of the Poincaré duality are stated through the
  -- coefficient functors, those of the goal through the complexes they unfold to, so `rw` cannot
  -- rewrite across them, and the equations are pasted as terms.
  have key : (hX.dgMorsePoincareDualityIso hf hdense hθ hc S
      ((DGLocalSystem.pullback R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)).obj 𝓕)).hom ≫
        (shiftFunctorAdd' _ (Module.finrank ℝ E : ℤ) ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E)
          _ (add_sub_cancel _ _)).hom.app _ ≫
        (hX.dgMorsePoincareDualityIso hf hdense hθ hc S
          ((DGLocalSystem.pullback R (ContinuousMap.id Y) (ContinuousMap.id_apply y₀)).obj
            𝓕)).inv⟦(Module.finrank ℝ E : ℤ) - Module.finrank ℝ E⟧' =
      (shiftFunctorZero' _ ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E)
        (sub_self _)).inv.app _ :=
    (whisker_eq _ ((eq_whisker (hz _ (sub_self _) _ _) _).trans
      ((shiftFunctorZero' _ _ (sub_self _)).inv.naturality _).symm)).trans
      (Iso.hom_inv_id_assoc _ _)
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker
    (hX.dgMorsePoincareDualityIso_hom_naturality hf hdense hθ hc S _).symm _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ key)))

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
