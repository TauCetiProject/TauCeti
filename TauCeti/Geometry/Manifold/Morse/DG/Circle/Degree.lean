/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.IntegralDegree
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.DoubleCover

/-!
# The direct map after the Umkehr map of the double cover of the circle

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `φ` be the double cover `x ↦ 2 • x + π / 2`
(`TauCeti.circleDoubleCover`), and let `X₀` and `X₁` be pseudo-gradients adapted to the height
function `circleCos`. This file proves that

`φ_* φ_! = 2 · Id`

on DG Morse homology, for every DG local system, by specializing the degree formula
`φ_* φ_! = deg(φ) · Id` of
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.IntegralDegree`
(Barraud, Damian, Humilière and Oancea, Proposition 10.6.1). The geometric hypotheses of that
formula hold here: the height function is Morse, `X₀` and `X₁` are Morse–Smale in dimension one,
`φ` is a Morse–Smale map for `(X₀, X₁)` and for `(-X₀, -X₁)`, it preserves orientations, and it
has mapping degree `2`.

The data of the chain level construction of `φ_!` and `φ_*` remain hypotheses: the levels
recording broken trajectories, the collapse maps of the coefficient spaces, the twisting and
continuation chain systems with their marked homotopies, the cell chain system `Γ` on the Latour
cells of `-circleCos`, the Brown model condition on `Γ`, and the signs of `T`, `T'` and `Γ` at the
extrema. The chain systems and their signs are kept because signed integral continuation chain
systems along a general map, such as the double cover, are not yet constructed; along the identity
they are constructed in
`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.IntegralRepresenting`.

## Main results

* `TauCeti.fintypeCriticalPointsNegCircleCos`: `-circleCos` has finitely many critical points.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_circleDoubleCover`:
  `φ_* φ_! = 2 · Id` on DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
-/

public section

open CategoryTheory Set HomologicalComplex Module Real
open scoped ContDiff Manifold

namespace TauCeti

local instance morseDGCircleDegreeTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The negated height function `-circleCos` of the circle has finitely many critical points. -/
noncomputable instance fintypeCriticalPointsNegCircleCos :
    Fintype (criticalPoints 𝓘(ℝ) (-circleCos)) :=
  Fintype.ofEquiv _ (Set.equivOfEq criticalPoints_neg).symm

/-- The double cover has mapping degree `2` for an orientation indexed by the dimension of the
model space of the circle. -/
private theorem continuousDegree_circleDoubleCover_finrank
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (c : AddCircle (2 * π)) : continuousDegree o o (circleDoubleCover c) = 2 := by
  have key : ∀ n : ℕ, n = 1 → ∀ o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin n),
      continuousDegree o o (circleDoubleCover c) = 2 := by
    rintro n rfl o
    exact continuousDegree_circleDoubleCover o c
  exact key _ (finrank_self ℝ) o

/-- The double cover preserves every orientation indexed by the dimension of the model space of
the circle. -/
private theorem orientationSign_circleDoubleCover_finrank
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (c x : AddCircle (2 * π)) :
    Manifold.Orientation.orientationSign o o (circleDoubleCover c) x = 1 := by
  have key : ∀ n : ℕ, n = 1 → ∀ o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin n),
      Manifold.Orientation.orientationSign o o (circleDoubleCover c) x = 1 := by
    rintro n rfl o
    exact orientationSign_circleDoubleCover o c x
  exact key _ (finrank_self ℝ) o

namespace IsAdaptedPseudoGradient

variable {X₀ X₁ : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX₀ : IsAdaptedPseudoGradient circleCos X₀) (hX₁ : IsAdaptedPseudoGradient circleCos X₁)
  {ι : Type} [Countable ι] {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c₀ i ≠ circleCos x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c₁ i ≠ circleCos x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(AddCircle (2 * π), Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(AddCircle (2 * π), Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ) circleCos,
    θ (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π)) x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π)))))
  {R : Type} [CommRing R] [DecidableEq (criticalPoints 𝓘(ℝ) circleCos)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
    (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
    (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp isMorse_circleCos
      hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ) circleCos) (z : criticalPoints 𝓘(ℝ) circleCos) ↦
      hX₀.morseContinuationSpaceSourceComp
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) hX₁ isMorse_circleCos hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ) circleCos) (y z : criticalPoints 𝓘(ℝ) circleCos) ↦
      hX₀.morseContinuationSpaceTargetComp
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) hX₁ isMorse_circleCos hc₁ x y z)
    S₀ S₁)
  [DecidableEq (criticalPoints 𝓘(ℝ) (-circleCos))]
  (Tm' : (hX₀.negMorseTwistingChainSystem isMorse_circleCos hc₀ S₀).MarkedHomotopy
    ((hX₀.neg isMorse_circleCos).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp
      isMorse_circleCos.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ) (-circleCos)) (z : criticalPoints 𝓘(ℝ) (-circleCos)) ↦
      (hX₀.neg isMorse_circleCos).morseContinuationSpaceSourceComp
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) (hX₁.neg isMorse_circleCos)
        isMorse_circleCos.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ) (-circleCos)) (y z : criticalPoints 𝓘(ℝ) (-circleCos)) ↦
      (hX₀.neg isMorse_circleCos).morseContinuationSpaceTargetComp
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) (hX₁.neg isMorse_circleCos)
        isMorse_circleCos.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem isMorse_circleCos hc₀ S₀)
    (hX₁.negMorseTwistingChainSystem isMorse_circleCos hc₁ S₁))
  (K : Type)
  (Γ : CellChainSystem ((hX₁.neg isMorse_circleCos).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁))
    (hX₁.negMorseTwistingChainSystem isMorse_circleCos hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg isMorse_circleCos).barraudCorneaCocycle isMorse_circleCos.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem isMorse_circleCos hc₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain ((hX₁.neg isMorse_circleCos).morseCellEvaluation
              ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos
                (finrank_self ℝ)).neg isMorse_circleCos) isMorse_circleCos.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          ((hX₁.neg isMorse_circleCos).barraudCorneaCocycle isMorse_circleCos.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem isMorse_circleCos hc₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain ((hX₁.neg isMorse_circleCos).morseCellEvaluation
                ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos
                  (finrank_self ℝ)).neg isMorse_circleCos) isMorse_circleCos.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (𝔬₀ : MorseOrientation circleCos X₀) (𝔬₁ : MorseOrientation circleCos X₁)
  (o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
  (hT : ∀ r : criticalPoints 𝓘(ℝ) circleCos, manifoldMorseIndex 𝓘(ℝ) circleCos r = 1 →
    ∀ (p : criticalPoints 𝓘(ℝ) circleCos)
      (v : hX₀.morseContinuationSpace (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) hX₁
        isMorse_circleCos c₀ c₁ p r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) v =
        (hX₀.fundamentalSign 𝔬₀ o p * hX₁.fundamentalSign 𝔬₁ o r : ℤ))
  (hT' : ∀ x : criticalPoints 𝓘(ℝ) (-circleCos),
    manifoldMorseIndex 𝓘(ℝ) (-circleCos) x = 0 →
    ∀ (w : criticalPoints 𝓘(ℝ) (-circleCos))
      (v : (hX₀.neg isMorse_circleCos).morseContinuationSpace
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) (hX₁.neg isMorse_circleCos)
        isMorse_circleCos.neg (-c₀) (-c₁) x w),
      NormalizedCubicalChain.zeroEquiv _ R (T'.chain x w 0) v =
        ((𝔬₀.dual hX₀ isMorse_circleCos o).augmentationSign x *
          (𝔬₁.dual hX₁ isMorse_circleCos o).augmentationSign w : ℤ))
  (hΓ : ∀ w : criticalPoints 𝓘(ℝ) (-circleCos),
    manifoldMorseIndex 𝓘(ℝ) (-circleCos) w = 0 →
    NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
      ((𝔬₁.dual hX₁ isMorse_circleCos o).augmentationSign w : R))

include hT hT' hΓ hε in
/-- **The double cover of the circle satisfies `φ_* φ_! = 2 · Id`.** Let `φ` be the double cover
`x ↦ 2 • x + π / 2` of the circle and `X₀`, `X₁` pseudo-gradients adapted to the height function
`circleCos`. Let the DG Morse complex of `-circleCos` with coefficients in the loop chains be a
Brown model, through a cell chain system `Γ` on its Latour cells, and let the chain systems be
signed at the extrema by orientation data `𝔬₀`, `𝔬₁` and an orientation `o` of the circle: `T` at
the maxima by the fundamental signs, and `T'` and `Γ` at the minima of `-circleCos` by the
augmentation signs of the dual orientation data. Then, for every DG local system `𝓕` and in every
degree of DG Morse homology, the Umkehr map `φ_!` built from `T`, followed by the direct map `φ_*`
built from `T'`, is multiplication by `2`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_circleDoubleCover
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) hX₁
        (hX₀.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ))
        (hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ))
        isMorse_circleCos isMorse_circleCos hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((finrank ℝ ℝ : ℤ) - finrank ℝ ℝ) (sub_self _)).hom.app _ ≫
      (hX₀.neg isMorse_circleCos).dgMorseComplexDirectHom
        (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π))) (hX₁.neg isMorse_circleCos)
        ((hX₀.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ)).neg
          isMorse_circleCos)
        ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ)).neg
          isMorse_circleCos)
        isMorse_circleCos.neg isMorse_circleCos.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-circleCos) y) ((-circleCos) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) :
          θ (circleDoubleCover ((π / 2 : ℝ) : AddCircle (2 * π)) x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕) k =
      (2 : ℤ) • 𝟙 _ := by
  -- The rotation `π / 2` is neither `0` nor `π`, so the double cover is Morse–Smale on both sides.
  have h0 : ((π / 2 : ℝ) : AddCircle (2 * π)) ≠ 0 := Real.Angle.pi_div_two_ne_zero
  have hπ : ((π / 2 : ℝ) : AddCircle (2 * π)) ≠ ((π : ℝ) : AddCircle (2 * π)) := fun h ↦ by
    have h2 : cos (π / 2) = cos π := congrArg Real.Angle.cos h
    rw [cos_pi_div_two, cos_pi] at h2
    norm_num at h2
  refine ((hX₀.isMorseSmaleMap_circleDoubleCover hX₁ h0)
    |>.homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul
    (hX₀.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ))
    (hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (finrank_self ℝ))
    isMorse_circleCos isMorse_circleCos (hX₀.isMorseSmaleMap_neg_circleDoubleCover hX₁ hπ)
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε 𝔬₀ 𝔬₁ o o rfl
    (fun r hr p v ↦ ?_) hT' hΓ 𝓕 k).trans ?_
  · rw [finCongr_refl, Manifold.Orientation.reindex_refl,
      orientationSign_circleDoubleCover_finrank, mul_one]
    exact hT r (hr.trans (finrank_self ℝ)) p v
  · rw [finCongr_refl, Manifold.Orientation.reindex_refl,
      continuousDegree_circleDoubleCover_finrank, Int.cast_smul_eq_zsmul]

end IsAdaptedPseudoGradient

end TauCeti
