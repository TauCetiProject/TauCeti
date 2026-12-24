/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.MarkedEvaluation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# Naturality and augmentation of the continuation cocycle through path chains

Let `S` be a twisting chain system on spaces `M x y` evaluated into Moore paths of a space `B`, let
`θ₀, θ₁ : B → X` be maps sending the endpoints `c x` of these paths to `x₀` and to `x₁`, and let
`H` be a homotopy from `θ₀` to `θ₁`. A marked homotopy `T` of `S` gives a continuation cocycle
through the chains on the Moore paths from `x₀` to `x₁`
(`TauCeti.TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle`). This file records two
properties of its entries.

* They are natural in the target: for a map `g : X → X'`, the entries for the homotopy `g ∘ H` are
  the push-forwards along `g` of the entries for `H`.
* When the spaces `M x y` are empty between elements of equal index, as the trajectory spaces of a
  Morse–Smale pair are, their augmentations form the identity matrix.

## Main results

* `TauCeti.markedPathEvaluation_comp`: the evaluation of the marked spaces into Moore paths is
  natural in the target.
* `TauCeti.TwistingChainSystem.MarkedHomotopy.linearMap_moorePathHomotopyCocycle_ν`: the entries of
  the continuation cocycle through the path chains are natural in the target.
* `TauCeti.TwistingChainSystem.MarkedHomotopy.augmentation_moorePathHomotopyCocycle_ν`: their
  augmentations form the identity matrix.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 and §7.1.
-/

public section

noncomputable section

namespace TauCeti

/-- The augmentation of the `0`-chain of a Moore path is `1`. -/
@[simp]
theorem cubicalChainModuleAugmentation_pathChainPoint {B : Type*} [TopologicalSpace B]
    {R : Type*} [CommRing R] {a b : B} (δ : MoorePathBetween B a b) :
    cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
      (pathChainPoint R δ) = 1 := by
  rw [pathChainPoint_def, ← cubicalChainModulePoint_def,
    cubicalChainModuleAugmentation_cubicalChainModulePoint]

variable {P : Type*} {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)] {B : Type*}
  [TopologicalSpace B] {e : ∀ x y, C(M x y, MoorePath B)} {ι : ∀ x y z, C(M x y × M y z, M x z)}
  {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} {c : P → B}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c y)
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
  {θ₀ θ₁ : C(B, X)} (hθ₀ : ∀ x, θ₀ (c x) = x₀) (hθ₁ : ∀ x, θ₁ (c x) = x₁) (H : θ₀.Homotopy θ₁)

section Target

variable {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
  (hθ₀' : ∀ x, θ₀' (c x) = g x₀) (hθ₁' : ∀ x, θ₁' (c x) = g x₁) {H' : θ₀'.Homotopy θ₁'}
  (hH : ∀ p, H' p = g (H p))

include hH

/-- **The evaluation of the marked spaces into Moore paths is natural in the target**: if the
homotopy `H'` is `H` followed by `g`, evaluating the marked spaces through `H'` is evaluating them
through `H` and then applying `g`. -/
theorem markedPathEvaluation_comp (x y : P) :
    markedPathEvaluation he₀ he₁ hθ₀' hθ₁' H' x y =
      (MoorePathBetween.map g).comp (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y) :=
  ContinuousMap.ext fun _ ↦ MoorePathBetween.ext <| by simp [MoorePath.map_mapSplit H g hH]

/-- **The continuation cocycle through the path chains is natural in the target**: if the homotopy
`H'` is `H` followed by `g`, its entries for `H'` are the push-forwards along `g` of those
for `H`. -/
theorem TwistingChainSystem.MarkedHomotopy.linearMap_moorePathHomotopyCocycle_ν [Fintype P]
    [DecidableEq P] {ind : P → ℤ} {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R}
    (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) (x y : P) :
    cubicalChainModuleLinearMap (G' := MooreLoopSpace X' (g x₁)) R (MoorePathBetween.map g)
        ((T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x y) =
      (T.moorePathHomotopyCocycle he₀ he₁ he hθ₀' hθ₁' H').ν x y := by
  rw [moorePathHomotopyCocycle_ν, moorePathHomotopyCocycle_ν, map_add]
  congr 1
  · rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with hxy
    · subst hxy
      rw [cubicalChainModuleLinearMap_pathChainPoint]
      exact congrArg _ (MoorePathBetween.ext (by simpa using H.map_mooreTrack (c x) g hH))
    · exact map_zero _
  · refine (cubicalChainModuleEquiv _ _ R).injective ?_
    rw [cubicalChainModuleEquiv_linearMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, markedPathEvaluation_comp he₀ he₁ hθ₀ hθ₁ H g hθ₀' hθ₁' hH,
      cubicalChainSumMap_comp, LinearMap.comp_apply]

end Target

/-- **The augmentation of the continuation cocycle through the path chains is the identity
matrix**, when the spaces `M x y` of the twisting chain system are empty between elements of equal
index, as the trajectory spaces of a Morse–Smale pair are. -/
theorem TwistingChainSystem.MarkedHomotopy.augmentation_moorePathHomotopyCocycle_ν [Fintype P]
    [DecidableEq P] {ind : P → ℤ} {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R}
    (hM : ∀ x y, ind x = ind y → IsEmpty (M x y))
    (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) (x y : P) :
    cubicalChainModuleAugmentation (MoorePathBetween X x₀ x₁) (MooreLoopSpace X x₁) R
        ((T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x y) = (1 : Matrix P P R) x y := by
  by_cases hxy : ind x = ind y
  · obtain rfl | hne := eq_or_ne x y
    · rw [moorePathHomotopyCocycle_ν_self he₀ he₁ he hθ₀ hθ₁ H T (hM x x rfl),
        cubicalChainModuleAugmentation_pathChainPoint, Matrix.one_apply_eq]
    · rw [moorePathHomotopyCocycle_ν_eq_zero_of_ne he₀ he₁ he hθ₀ hθ₁ H T (hM x y hxy) hne,
        map_zero, Matrix.one_apply_ne hne]
  · rw [Matrix.one_apply_ne fun h ↦ hxy (congrArg ind h)]
    exact cubicalChainModuleAugmentation_eq_zero_of_mem (by omega)
      ((T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).mem_graded x y)

end TauCeti
