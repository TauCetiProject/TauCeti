/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Identity
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted

/-!
# The identity law of twisted Umkehr maps

Let `M` be a compact boundaryless manifold, not assumed orientable, with a collapse map to `(Y,
y₀)`, and let `L` be a rank-one local system on `(Y, y₀)`. Along the identities of `M` and of `Y`,
the Umkehr map twisted by `L` on both sides
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`) has target coefficients `id^* 𝓕 ⊗
N` for a trivial `N`. This file proves that in DG Morse homology it is the map induced by the
identification `𝓕 ≅ id^* 𝓕 ⊗ N` of `TauCeti.RankOneLocalSystem.pullbackIdTensorIso`, that is, `id_!
= id`.

The system `N` is a variable with the hypothesis `N = 1`, since it is trivial only up to a
propositional equality in the main example. For the orientation local system `L = o_M`, the
Umkehr map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexOrientationUmkehrHom` has
`N = o_M ⊗ id^* o_M`, which is trivial by
`TauCeti.RankOneLocalSystem.orientation_mul_pullback_id`.

The twisted Umkehr map is the untwisted one with coefficients in `𝓕 ⊗ L`, between isomorphisms which
move the twist from the chain system to the coefficients. The compatibility of these with
identities (`TauCeti.RankOneLocalSystem.pullbackId_inv_app_comp_tensorPullbackMulIso_hom_app`)
reduces the law to the untwisted one with coefficients in `𝓕 ⊗ L`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_homologyMap_eq`: the identity law for the
  untwisted Umkehr map with coefficients in `𝓕 ⊗ L` implies it for the twisted one.
* `IsMorseSmale.homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_augment_eq`: the identity law over
  any coefficient ring, under a hypothesis on the augmentations at the minima.
* `IsMorseSmale.homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_pairSign`: the identity law over
  any coefficient ring, for signed continuation chain systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9, 10 and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

section Category

/-- A conjugate by an isomorphism, followed by a shifted morphism, in any category with a shift. -/
private theorem inv_comp_shiftFunctorZero'_comp_shift_eq {C A : Type*} [Category C] [AddGroup A]
    [HasShift C A] {a : A} (h : a = 0) {X Y P Q Z : C} (i : Y ≅ X) (p : Y ⟶ P) (q : P ⟶ Q)
    (j : Q ⟶ Z) (k : X ⟶ Z) (w : p ≫ q ≫ j = i.hom ≫ k) :
    i.inv ≫ (p ≫ (shiftFunctorZero' C a h).inv.app P) ≫ (q ≫ j)⟦a⟧' =
      k ≫ (shiftFunctorZero' C a h).inv.app Z := by
  have := (shiftFunctorZero' C a h).inv.naturality (q ≫ j)
  dsimp at this
  rw [Category.assoc, ← this, Iso.inv_comp_eq, ← reassoc_of% w, Category.assoc]

/-- A triangle of coefficients under a functor, followed by a commutative square. -/
private theorem map_comp_map_comp_eq {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {P Q W : D} {Z Z' : C} {p : P ⟶ Q} {q : Q ⟶ W} {r : P ⟶ W} (j : F.obj W ⟶ Z)
    {i : F.obj P ⟶ Z'} {k : Z' ⟶ Z} (w : p ≫ q = r) (w' : F.map r ≫ j = i ≫ k) :
    F.map p ≫ F.map q ≫ j = i ≫ k := by
  rw [← F.map_comp_assoc, w, w']

end Category

namespace IsAdaptedPseudoGradient

section Transfer

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (H : ((ContinuousMap.id Y).comp θ).Homotopy (θ.comp (ContinuousMap.id M)))
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (Tm : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc x y z) S S)
  {L N : RankOneLocalSystem Y y₀ R} (hN : N = 1)

/-- **The identity law of twisted Umkehr maps, from the untwisted one.** Let `N` be trivial. If in
degree `n` of DG Morse homology the Umkehr map `id_!` with coefficients in `𝓕 ⊗ L` is the map
induced by `𝓕 ⊗ L ≅ id^*(𝓕 ⊗ L)`, then the Umkehr map `id_!` twisted by `L` on both sides and `N` is
the map induced by the identification `𝓕 ≅ id^* 𝓕 ⊗ N` of
`TauCeti.RankOneLocalSystem.pullbackIdTensorIso`. In both, the shift by `dim M - dim M` is
identified with the identity. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_homologyMap_eq
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (hU : homologyMap (hX.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense
        hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
        (L.tensor.obj 𝓕)) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map
          ((DGLocalSystem.pullbackId R).inv.app (L.tensor.obj 𝓕)) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n) :
    homologyMap (hX.dgMorseComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense
        hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
        (RankOneLocalSystem.mul_eq_pullback_id hN L) 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc L S)).map
          ((RankOneLocalSystem.pullbackIdTensorIso hN).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n := by
  rw [dgMorseComplexTwistedUmkehrHom_def (hθφ := hθ)]
  -- The middle objects of the composites agree only up to unfolding the coefficient functors, so
  -- the squares are pasted by lemmas applied as terms.
  refine (homologyMap_comp _ _ n).trans ((congrArg _ ((homologyMap_comp _ _ n).trans
    ((eq_whisker hU _).trans (homologyMap_comp _ _ n).symm))).trans
      ((homologyMap_comp _ _ n).symm.trans (congrArg (homologyMap · n) ?_)))
  refine inv_comp_shiftFunctorZero'_comp_shift_eq _ _ _ _ _ _ ?_
  exact map_comp_map_comp_eq _ _
    (RankOneLocalSystem.pullbackId_inv_app_comp_tensorPullbackMulIso_hom_app hN 𝓕)
    ((hX.neg hf).dgMorseComplexTensorIso_hom_naturality hf.neg _ _ _
      (hX.negMorseTwistingChainSystem hf hc S) L
        ((RankOneLocalSystem.pullbackIdTensorIso hN).inv.app 𝓕))

end Transfer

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
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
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
  {L N : RankOneLocalSystem Y y₀ R} (hN : N = 1)

include K Γ hε in
/-- **The identity law of twisted Umkehr maps, over any ring.** Let the DG Morse complex of `f` with
coefficients in the loop chains be a Brown model, through a cell chain system `Γ` on the Latour
cells, and suppose that at every critical point `x` of index `0` the chain of the Latour cell of `x`
has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))`. Then the Umkehr map along the identity of `M` and of
`Y`, twisted by `L` on both sides and by a trivial `N`, is, in every degree of DG Morse homology,
the map induced by the identification `𝓕 ≅ id^* 𝓕 ⊗ N`, followed by the identification of the shift
by `dim M - dim M` with the identity. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense
        hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
        (RankOneLocalSystem.mul_eq_pullback_id hN L) 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc L S)).map
          ((RankOneLocalSystem.pullbackIdTensorIso hN).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n :=
  hX.homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_homologyMap_eq h hf hc hdense hθ H Tm T hN 𝓕 n
    (homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε hnorm
      (L.tensor.obj 𝓕) n)

include K Γ hε in
/-- **The identity law of twisted Umkehr maps, with signed continuation chain systems, over any
ring.** Let the DG Morse complex of `f` with coefficients in the loop chains be a Brown model,
through a cell chain system `Γ` on the Latour cells, and let `T` be a continuation chain system
along the identity of `M` whose `0`-chains from the critical points of index `0` are signed by an
orientation `𝔬` of the unstable manifolds. Then the conclusion of
`homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_augment_eq` holds. The manifold is not assumed
orientable: for `L = o_M` this is the integral identity law of `dgMorseComplexOrientationUmkehrHom`,
with `hN` given by `TauCeti.RankOneLocalSystem.orientation_mul_pullback_id`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_pairSign (𝔬 : MorseOrientation f X)
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y)
        (v : hX.morseContinuationSpace (ContinuousMap.id M) hX hf c c x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (hX.pairSign hX (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (v.val.1.val.1 : M) : R))
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc hc hdense
        hdense hθ hθ hθ (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T
        (RankOneLocalSystem.mul_eq_pullback_id hN L) 𝓕) n =
      homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc L S)).map
          ((RankOneLocalSystem.pullbackIdTensorIso hN).inv.app 𝓕) ≫
          (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E : ℤ) - Module.finrank ℝ E) (sub_self _)).inv.app _) n :=
  hX.homologyMap_dgMorseComplexTwistedUmkehrHom_id_of_homologyMap_eq h hf hc hdense hθ H Tm T hN 𝓕 n
    (homologyMap_dgMorseComplexUmkehrHom_id_of_pairSign h hf hc hdense hθ H Tm T K Γ hε 𝔬 hT
      (L.tensor.obj 𝓕) n)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
