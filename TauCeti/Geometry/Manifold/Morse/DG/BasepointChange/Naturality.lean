/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.CompositeChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Pullback
public import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange
public import TauCeti.Geometry.Manifold.Morse.DG.Pullback
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BasepointChange.Augmentation
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.MarkedEvaluation.Entries
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation

/-!
# Naturality and composition of the change of basepoint of DG Morse homology

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient. A homotopy `H` between maps `θ₀, θ₁ : M → Y` sending the critical points to `y₀`
and to `y₁` gives a morphism from the DG Morse complex for `θ₀` with coefficients in a DG local
system `𝓕` at `y₀` to the one for `θ₁` with coefficients in the change of basepoint
`𝓕 ⊗ C_*(P_{y₀→y₁} Y)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`). This file proves how these
morphisms behave.

* **Target.** For a map `g : Y → Y'` and a DG local system `𝓖` on `Y'` at `g y₀`, the change of
  basepoint along `g ∘ H` with coefficients in `𝓖` is the change of basepoint along `H` with
  coefficients in `g^* 𝓖`, followed by the comparison
  `g^* 𝓖 ⊗ C_*(P_{y₀→y₁} Y) → g^* (𝓖 ⊗ C_*(P_{g y₀→g y₁} Y'))`
  (`TauCeti.DGLocalSystem.changeBasepointPullbackHom`). This is an equality of chain maps.
* **Independence.** In homology, the change of basepoint does not depend on the homotopy `H`, nor on
  the marked homotopy of the twisting chain system.
* **Composition.** In homology, the change of basepoint from `y₀` to `y₁` followed by the one from
  `y₁` to `y₂` is the one from `y₀` to `y₂`, through the concatenation of paths
  `(𝓕 ⊗ C_*(P_{y₀→y₁} Y)) ⊗ C_*(P_{y₁→y₂} Y) → 𝓕 ⊗ C_*(P_{y₀→y₂} Y)`
  (`TauCeti.tensorPathChainConcat`).

The last two hold over any commutative ring, under the Morse–Smale condition and when the
Barraud–Cornea cocycle at the final basepoint is the cocycle of a Brown model
(`TauCeti.BrownModel`), such as `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. Continuation
cocycles through path chains into the cocycle of a Brown model are determined, up to homotopy, by
the augmentations of their entries, and the Morse–Smale condition makes the augmentations of the
continuation cocycle of `H` the identity matrix, whatever `H` is.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `augmentation_barraudCorneaBasepointCocycle_ν`: the augmentations of the continuation cocycle of
  a homotopy form the identity matrix.
* `cubicalChainModuleLinearMap_barraudCorneaBasepointCocycle_ν`: the continuation cocycle is natural
  in the target.
* `dgMorseComplexPullbackIso_hom_comp_dgMorseComplexBasepointHom`: so is the change of basepoint.
* `homologyMap_dgMorseComplexBasepointHom_eq`: independence of the homotopies in homology.
* `homologyMap_dgMorseComplexBasepointHom_comp`: composition in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3, Chapter 6 and §7.1.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

universe u v uP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uP} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

section Coefficients

open BalancedTensorProduct DGRightModuleCat

variable {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {R : Type u} [CommRing R]
  {Q : Type*} [Fintype Q]

/-- The comparison `g^* 𝓖 ⊗ C_*(P_{a→b} Y) → g^* (𝓖 ⊗ C_*(P_{g a→g b} Y'))` on a finite sum of pure
tensors. -/
private theorem restrictScalarsEquiv_changeBasepointPullbackHom_sum (g : C(Y, Y')) {a b : Y}
    (𝓖 : DGLocalSystem.{v} Y' (g a) R) (m : Q → (DGLocalSystem.pullback R g rfl).obj 𝓖)
    (σ : Q → cubicalChainModule (MoorePathBetween Y a b) (MooreLoopSpace Y b) R) :
    restrictScalarsEquiv (loopChainMap R g (rfl : g b = g b))
        (tensorBimoduleObj 𝓖 (pathChainBimodule Y' (g a) (g b) R))
        (DGLocalSystem.changeBasepointPullbackHom g 𝓖
          (∑ x, tmul R (loopChainAlgebra Y a R) (m x) (σ x) :
            tensorBimoduleObj ((DGLocalSystem.pullback R g rfl).obj 𝓖)
              (pathChainBimodule Y a b R))) =
      ∑ x, tmul R (loopChainAlgebra Y' (g a) R)
        (restrictScalarsEquiv (loopChainMap R g rfl) 𝓖 (m x))
        (cubicalChainModuleLinearMap (G' := MooreLoopSpace Y' (g b)) R (MoorePathBetween.map g)
          (σ x)) := by
  -- Additivity of the morphism is read through the underlying modules, whose instances are found.
  refine (congrArg _ (map_sum
    (forgetToModuleCat.map (DGLocalSystem.changeBasepointPullbackHom g 𝓖)).hom _ _)).trans ?_
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ ↦
    DGLocalSystem.restrictScalarsEquiv_changeBasepointPullbackHom_tmul _ _)

/-- The augmentation of the concatenation of path chains, on a finite sum of pure tensors, is the
sum of the products of the augmentations. -/
private theorem augmentation_pathChainConcat_sum {a b c : Y}
    (σ : Q → cubicalChainModule (MoorePathBetween Y a b) (MooreLoopSpace Y b) R)
    (τ : Q → cubicalChainModule (MoorePathBetween Y b c) (MooreLoopSpace Y c) R) :
    cubicalChainModuleAugmentation (MoorePathBetween Y a c) (MooreLoopSpace Y c) R
        (pathChainConcat Y a b c R (∑ z, tmul R (loopChainAlgebra Y b R) (σ z) (τ z) :
          DGBimoduleCat.tensorObj (pathChainBimodule Y a b R) (pathChainBimodule Y b c R))) =
      ∑ z, cubicalChainModuleAugmentation (MoorePathBetween Y a b) (MooreLoopSpace Y b) R (σ z) *
        cubicalChainModuleAugmentation (MoorePathBetween Y b c) (MooreLoopSpace Y c) R (τ z) := by
  rw [DGBimoduleCat.map_sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pathChainConcat_tmul, cubicalChainModuleAugmentation_cubicalChainPairing]

end Coefficients

/-- If `a ≫ b ≫ c = d`, and `d` and `e` agree in homology, then the composite of the maps induced by
`a`, `b` and `c` in homology is the map induced by `e`. -/
private theorem homologyMap_comp_comp_eq_of_comp_eq {S : Type u} [Ring S]
    {A B C D : CochainComplex (ModuleCat.{v} S) ℤ} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d e : A ⟶ D}
    (h : a ≫ b ≫ c = d) {n : ℤ} (hde : homologyMap d n = homologyMap e n) :
    homologyMap a n ≫ homologyMap b n ≫ homologyMap c n = homologyMap e n := by
  rw [← homologyMap_comp, ← homologyMap_comp, h, hde]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ θ₂ : C(M, Y)} {y₀ y₁ y₂ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₂ x = y₂)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (H : θ₀.Homotopy θ₁)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))

/-- **The augmentation of the continuation cocycle of a homotopy of collapse maps onto different
points is the identity matrix**, under the Morse–Smale condition. -/
theorem augmentation_barraudCorneaBasepointCocycle_ν (hMS : hX.IsMorseSmale)
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    cubicalChainModuleAugmentation (MoorePathBetween Y y₀ y₁) (MooreLoopSpace Y y₁) R
        ((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).ν x y) =
      (1 : Matrix (criticalPoints 𝓘(ℝ, E) f) (criticalPoints 𝓘(ℝ, E) f) R) x y := by
  rw [barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν]
  exact TwistingChainSystem.MarkedHomotopy.augmentation_moorePathHomotopyCocycle_ν _ _ _ hθ₀ hθ₁ H
    (fun _ _ hxy ↦ hMS.isEmpty_morseBrokenTrajectorySpace_of_le hf (by exact_mod_cast hxy.le)) T x y

/-! ### Naturality in the target -/

section Target

variable {Y' : Type u} [TopologicalSpace Y'] (g : C(Y, Y')) {H' : (g.comp θ₀).Homotopy (g.comp θ₁)}

/-- **The continuation cocycle of a homotopy of collapse maps onto different points is natural in
the target**: if the homotopy `H'` from `g ∘ θ₀` to `g ∘ θ₁` is `H` followed by `g`, its entries
are the push-forwards along `g` of the entries for `H`. -/
theorem cubicalChainModuleLinearMap_barraudCorneaBasepointCocycle_ν (hH : ∀ p, H' p = g (H p))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    cubicalChainModuleLinearMap (G' := MooreLoopSpace Y' (g y₁)) R (MoorePathBetween.map g)
        ((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).ν x y) =
      (hX.barraudCorneaBasepointCocycle hf hdense (comp_apply_criticalPoints_eq hθ₀ g rfl)
        (comp_apply_criticalPoints_eq hθ₁ g rfl) hc H' T).ν x y := by
  rw [barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν,
    barraudCorneaBasepointCocycle_ν_eq_moorePathHomotopyCocycle_ν]
  exact TwistingChainSystem.MarkedHomotopy.cubicalChainModuleLinearMap_moorePathHomotopyCocycle_ν
    _ _ _ hθ₀ hθ₁ H g _ _ hH T x y

/-- **Changing the basepoint is natural in the target**: let `g : Y → Y'` and let the homotopy `H'`
from `g ∘ θ₀` to `g ∘ θ₁` be `H` followed by `g`. For a DG local system `𝓖` on `Y'` at `g y₀`, the
change of basepoint along `H` with coefficients in `g^* 𝓖`, followed by the comparison
`g^* 𝓖 ⊗ C_*(P_{y₀→y₁} Y) → g^* (𝓖 ⊗ C_*(P_{g y₀→g y₁} Y'))` of the coefficients, is the change of
basepoint along `H'` with coefficients in `𝓖`, through the isomorphisms with pulled-back
coefficients. -/
@[reassoc]
theorem dgMorseComplexPullbackIso_hom_comp_dgMorseComplexBasepointHom
    (hH : ∀ p, H' p = g (H p)) (𝓖 : DGLocalSystem.{max u v} Y' (g y₀) R) :
    (hX.dgMorseComplexPullbackIso hf hdense hθ₀ g rfl hc S 𝓖).hom ≫
        hX.dgMorseComplexBasepointHom hf hdense (comp_apply_criticalPoints_eq hθ₀ g rfl)
          (comp_apply_criticalPoints_eq hθ₁ g rfl) hc H' T 𝓖 =
      hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T
          ((DGLocalSystem.pullback R g rfl).obj 𝓖) ≫
        (hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map
          (DGLocalSystem.changeBasepointPullbackHom g 𝓖) ≫
        (hX.dgMorseComplexPullbackIso hf hdense hθ₁ g rfl hc S
          ((DGLocalSystem.basepointChange R (g y₀) (g y₁)).obj 𝓖)).hom := by
  rw [dgMorseComplexBasepointHom_def, dgMorseComplexBasepointHom_def]
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ ?_
  have h₁ := BimoduleContinuationCocycle.continuationHom_f_apply 𝓖
    (hX.barraudCorneaBasepointCocycle hf hdense (comp_apply_criticalPoints_eq hθ₀ g rfl)
      (comp_apply_criticalPoints_eq hθ₁ g rfl) hc H' T) n
    (((hX.dgMorseComplexPullbackIso hf hdense hθ₀ g rfl hc S 𝓖).hom.f n).hom a)
  have h₂ := hX.twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_hom_f hf hdense hθ₀ g rfl hc
    S 𝓖 n a
  have h₃ := BimoduleContinuationCocycle.continuationHom_f_apply
    ((DGLocalSystem.pullback R g rfl).obj 𝓖)
    (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T) n a
  have h₄ := TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
    (hX.barraudCorneaCocycle hf hdense hθ₁ hc S) (DGLocalSystem.changeBasepointPullbackHom g 𝓖) n
    ((((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).continuationHom
      ((DGLocalSystem.pullback R g rfl).obj 𝓖)).f n).hom a)
  have h₅ := hX.twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_hom_f hf hdense hθ₁ g rfl hc
    S ((DGLocalSystem.basepointChange R (g y₀) (g y₁)).obj 𝓖) n
    ((((hX.dgMorseComplexFunctor hf hdense hθ₁ hc S).map
      (DGLocalSystem.changeBasepointPullbackHom g 𝓖)).f n).hom
        ((((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H T).continuationHom
          ((DGLocalSystem.pullback R g rfl).obj 𝓖)).f n).hom a))
  -- Each side applies a composite `(_ ≫ _).f n` to `a`. By definition
  -- (`HomologicalComplex.comp_f`, `ModuleCat.comp_apply`), that is the factors applied in turn,
  -- which is the form the single-factor statements `h₁` to `h₅` are chained in.
  refine h₁.trans ((congrArg (bimoduleContinuationMap 𝓖 _ _) h₂).trans (Eq.trans ?_ h₅.symm))
  funext y
  refine Eq.trans ?_ (congrArg (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g rfl) _)
    ((congrFun h₄ y).trans (congrArg (DGLocalSystem.changeBasepointPullbackHom g 𝓖)
      (congrFun h₃ y)))).symm
  rw [bimoduleContinuationMap_apply, bimoduleContinuationMap_apply]
  refine Eq.trans ?_ (restrictScalarsEquiv_changeBasepointPullbackHom_sum g 𝓖 _ _).symm
  simp only [hX.cubicalChainModuleLinearMap_barraudCorneaBasepointCocycle_ν hf hdense hθ₀ hθ₁ hc H T
    g hH]

end Target

/-! ### Independence of the homotopies, and composition -/

section Homology

omit H

/-- **Changing the basepoint does not depend on the homotopies in homology.** Under the Morse–Smale
condition, and when the Barraud–Cornea cocycle for `θ₁` is the cocycle of a Brown model at `y₁`, two
homotopies `H` and `H'` from `θ₀` to `θ₁`, with any marked homotopies `T` and `T'` of the twisting
chain system, induce the same map in homology for every DG local system at `y₀`. -/
theorem homologyMap_dgMorseComplexBasepointHom_eq (hMS : hX.IsMorseSmale) {K : Type*}
    (𝓜 : BrownModel Y y₁ K R (criticalPoints 𝓘(ℝ, E) f)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX.barraudCorneaCocycle hf hdense hθ₁ hc S).toRowFinite)
    (H H' : θ₀.Homotopy θ₁)
    (T T' : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H T 𝓕) n =
      homologyMap (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H' T' 𝓕) n := by
  rw [dgMorseComplexBasepointHom_def, dgMorseComplexBasepointHom_def]
  exact 𝓜.homologyMap_continuationHom_eq_of_forall_augmentation_eq h𝓜 _ _ (fun x y _ _ ↦ by
    rw [augmentation_barraudCorneaBasepointCocycle_ν _ _ _ _ _ _ _ _ hMS,
      augmentation_barraudCorneaBasepointCocycle_ν _ _ _ _ _ _ _ _ hMS]) 𝓕 n

/-- **Changes of basepoint compose in homology.** Under the Morse–Smale condition, and when the
Barraud–Cornea cocycle for `θ₂` is the cocycle of a Brown model at `y₂`, the change of basepoint
from `y₀` to `y₁`, followed by the one from `y₁` to `y₂` and by the concatenation of paths on the
coefficients, is the change of basepoint from `y₀` to `y₂`. The three homotopies, and the three
marked homotopies of the twisting chain system, are arbitrary. -/
theorem homologyMap_dgMorseComplexBasepointHom_comp (hMS : hX.IsMorseSmale) {K : Type*}
    (𝓜 : BrownModel Y y₂ K R (criticalPoints 𝓘(ℝ, E) f)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX.barraudCorneaCocycle hf hdense hθ₂ hc S).toRowFinite)
    (H₀₁ : θ₀.Homotopy θ₁) (H₁₂ : θ₁.Homotopy θ₂) (H₀₂ : θ₀.Homotopy θ₂)
    (T₀₁ T₁₂ T₀₂ : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) (n : ℤ) :
    homologyMap (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H₀₁ T₀₁ 𝓕) n ≫
        homologyMap (hX.dgMorseComplexBasepointHom hf hdense hθ₁ hθ₂ hc H₁₂ T₁₂
          ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)) n ≫
        homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ₂ hc S).map
          (tensorPathChainConcat 𝓕 y₁ y₂)) n =
      homologyMap (hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₂ hc H₀₂ T₀₂ 𝓕) n := by
  -- The composite of the three chain maps. The composition rule is stated through the twisted
  -- complexes that `dgMorseComplex` unfolds to, so it is applied as a term rather than by `rw`.
  have hcomp : hX.dgMorseComplexBasepointHom hf hdense hθ₀ hθ₁ hc H₀₁ T₀₁ 𝓕 ≫
      hX.dgMorseComplexBasepointHom hf hdense hθ₁ hθ₂ hc H₁₂ T₁₂
          ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕) ≫
        (hX.dgMorseComplexFunctor hf hdense hθ₂ hc S).map (tensorPathChainConcat 𝓕 y₁ y₂) =
      (((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H₀₁ T₀₁).comp
        (hX.barraudCorneaBasepointCocycle hf hdense hθ₁ hθ₂ hc H₁₂ T₁₂)).map
          (pathChainConcat Y y₀ y₁ y₂ R)).continuationHom 𝓕 := by
    rw [dgMorseComplexBasepointHom_def, dgMorseComplexBasepointHom_def]
    exact (BimoduleContinuationCocycle.continuationHom_map_pathChainConcat_comp _ _ 𝓕).symm
  have huniq := 𝓜.homologyMap_continuationHom_eq_of_forall_augmentation_eq h𝓜
    (((hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₁ hc H₀₁ T₀₁).comp
      (hX.barraudCorneaBasepointCocycle hf hdense hθ₁ hθ₂ hc H₁₂ T₁₂)).map
        (pathChainConcat Y y₀ y₁ y₂ R))
    (hX.barraudCorneaBasepointCocycle hf hdense hθ₀ hθ₂ hc H₀₂ T₀₂) (fun x y _ _ ↦ by
      rw [BimoduleContinuationCocycle.map_ν, BimoduleContinuationCocycle.comp_ν]
      -- The entries lie in `pathChainBimodule`, whose carrier is the module of chains in which the
      -- lemma is stated, so it is applied as a term.
      refine (augmentation_pathChainConcat_sum _ _).trans ?_
      simp only [hX.augmentation_barraudCorneaBasepointCocycle_ν hf hdense _ _ hc _ _ hMS]
      rw [← Matrix.mul_apply, one_mul]) 𝓕 n
  rw [dgMorseComplexBasepointHom_def _ _ _ hθ₀ hθ₂]
  -- The second and third maps meet at `(DGLocalSystem.basepointChange R _ _).obj _` and at the
  -- tensor product it unfolds to, which blocks `rw [← homologyMap_comp]`, so the functoriality of
  -- homology is applied through a lemma on arbitrary composable maps.
  exact homologyMap_comp_comp_eq_of_comp_eq hcomp huniq

end Homology

end IsAdaptedPseudoGradient

end TauCeti
