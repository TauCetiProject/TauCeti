/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Twist
public import TauCeti.Geometry.Manifold.Morse.DG.Pullback

/-!
# Twisting the DG Morse complex by a local system of rank one

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
`θ : M → Y` a map sending every critical point to `y₀`, and `S` a twisting chain system on the
spaces of broken trajectories with coefficients in a commutative ring `R`. A rank-one local system
`L` on `(Y, y₀)` (`TauCeti.RankOneLocalSystem`) has a holonomy along every broken trajectory `w`,
the unit by which it acts on the loop `θ ∘ w`. It is locally constant in `w` and multiplicative
under concatenation of trajectories, so scaling the cubes of the chains of `S` by the holonomy of
`L` at their origins gives another twisting chain system
(`TauCeti.IsAdaptedPseudoGradient.rankOneTwist`).

Its Barraud–Cornea cocycle is the twist by `L` of the Barraud–Cornea cocycle of `S`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_rankOneTwist`). Hence the DG Morse complex
of `S` with coefficients in `𝓕 ⊗ L` is the DG Morse complex of the twisted chain system with
coefficients in `𝓕`, by the identity of the underlying families of coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`): a twist of the coefficients by a local
system of rank one may be moved into the orientations of the trajectory spaces, and back.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `rankOneTwist`: the twist of a chain system on the trajectory spaces by a rank-one local system.
* `dgMorseComplexTensorIso`: the isomorphism from the DG Morse complex of `S` with coefficients in
  `𝓕 ⊗ L` to that of the twist of `S` by `L` with coefficients in `𝓕`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `zeroEquiv_rankOneTwist_chain`: the `0`-chains of the twist, the counts of rigid trajectories
  weighted by their holonomy.
* `rankOneTwist_one`, `rankOneTwist_rankOneTwist`: the twists by the trivial local system and by a
  product.
* `barraudCorneaCocycle_rankOneTwist`: the Barraud–Cornea cocycle of the twist.
* `rankOneTwist_pullback`, `barraudCorneaCocycle_comp_rankOneTwist_pullback`: twisting by a
  pulled-back local system.
* `dgMorseComplexTensorIso_hom_naturality`, `dgMorseComplexTensorIso_inv_naturality`: the
  isomorphism is natural in the DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 4.6 and Chapter 5.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-! ### The twisted chain system -/

section ChainSystem

variable {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} (L L' : RankOneLocalSystem Y y₀ R)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The twist of a chain system on the trajectory spaces by a rank-one local system** `L` on
`(Y, y₀)`: every cube of trajectories is scaled by the holonomy of `L` along the trajectory at its
origin, the unit by which `L` acts on the loop of that trajectory
(`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation`). -/
noncomputable def rankOneTwist :
    TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R :=
  S.twist
    (fun x y ↦ L.character ∘ (hX.morseLoopEvaluation hf hdense hθ x y).comp
      (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))
    (fun _ _ _ _ h ↦ L.character_eq_of_joined (h.map (ContinuousMap.continuous _)))
    (fun x z y u v ↦ by
      simp only [Function.comp_apply,
        hX.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hθ hc x z y,
        map_mul])

/-- The chains of the twist of `S` by `L` are the twists of the chains of `S` by the holonomy of
`L`. -/
@[simp]
theorem rankOneTwist_chain (x y : criticalPoints 𝓘(ℝ, E) f) :
    (hX.rankOneTwist hf hdense hθ hc L S).chain x y =
      cubicalChainSumTwist (L.character ∘ (hX.morseLoopEvaluation hf hdense hθ x y).comp
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) (S.chain x y) :=
  TwistingChainSystem.twist_chain ..

/-- **The `0`-chains of the twist of a chain system by `L`**: the coefficient of a trajectory `w` is
multiplied by the holonomy of `L` along `w`. -/
theorem zeroEquiv_rankOneTwist_chain (x y : criticalPoints 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    NormalizedCubicalChain.zeroEquiv _ R ((hX.rankOneTwist hf hdense hθ hc L S).chain x y 0) w =
      (L.ρ (hX.morseLoopEvaluation hf hdense hθ x y
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)) : R) *
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w :=
  (S.zeroEquiv_twist_chain _ _ _ x y w).trans (by
    rw [Function.comp_apply, RankOneLocalSystem.character_apply, ContinuousMap.comp_apply])

/-- The twist of a chain system by the trivial local system is the chain system. -/
@[simp]
theorem rankOneTwist_one : hX.rankOneTwist hf hdense hθ hc 1 S = S :=
  TwistingChainSystem.ext fun x y ↦ by
    rw [rankOneTwist_chain]
    refine (congrArg (cubicalChainSumTwist · (S.chain x y)) ?_).trans
      (LinearMap.congr_fun cubicalChainSumTwist_one _)
    ext w
    simp

/-- **Twists of chain systems compose**: twisting by `L` and then by `L'` is twisting by their
product. -/
theorem rankOneTwist_rankOneTwist :
    hX.rankOneTwist hf hdense hθ hc L' (hX.rankOneTwist hf hdense hθ hc L S) =
      hX.rankOneTwist hf hdense hθ hc (L' * L) S :=
  TwistingChainSystem.ext fun x y ↦ by
    rw [rankOneTwist_chain, rankOneTwist_chain, rankOneTwist_chain, ← LinearMap.comp_apply,
      cubicalChainSumTwist_comp]
    congr 2
    ext w
    simp

/-- **The Barraud–Cornea cocycle of the twist of a chain system by `L`** is the twist by `L` of the
Barraud–Cornea cocycle: its entries are pushed forward along the automorphism `Φ^L` of the chains on
the Moore loops. -/
theorem barraudCorneaCocycle_rankOneTwist :
    hX.barraudCorneaCocycle hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) =
      L.twistCocycle (hX.barraudCorneaCocycle hf hdense hθ hc S) := by
  rw [barraudCorneaCocycle_eq_twistingCocycle, barraudCorneaCocycle_eq_twistingCocycle,
    RankOneLocalSystem.twistCocycle, RankOneLocalSystem.twist_def]
  exact S.twistingCocycle_twist L.character L.character_eq_of_joined _

/-- **Twisting by a pulled-back local system is twisting after changing the target of the
evaluation**: for a based map `g : (Y, y₀) → (Y', y₁)`, the twist by `g^* L` for `θ` is the twist by
`L` for `g ∘ θ`. -/
theorem rankOneTwist_pullback {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'} (g : C(Y, Y'))
    (hg : g y₀ = y₁) (L : RankOneLocalSystem Y' y₁ R) :
    hX.rankOneTwist hf hdense hθ hc (RankOneLocalSystem.pullback g hg L) S =
      hX.rankOneTwist hf hdense (θ := g.comp θ) (comp_apply_criticalPoints_eq hθ g hg) hc L S :=
  TwistingChainSystem.ext fun x y ↦ by
    rw [rankOneTwist_chain, rankOneTwist_chain, hX.morseLoopEvaluation_comp hf hdense hθ g hg]
    refine congrArg (cubicalChainSumTwist · (S.chain x y)) (funext fun w ↦ ?_)
    simp

/-- **The Barraud–Cornea cocycle for `g ∘ θ` of the twist of a chain system by `g^* L`** is the
twist by `L` of the Barraud–Cornea cocycle for `g ∘ θ`. -/
theorem barraudCorneaCocycle_comp_rankOneTwist_pullback {Y' : Type*} [TopologicalSpace Y']
    {y₁ : Y'} (g : C(Y, Y')) (hg : g y₀ = y₁) (L : RankOneLocalSystem Y' y₁ R) :
    hX.barraudCorneaCocycle hf hdense (θ := g.comp θ) (comp_apply_criticalPoints_eq hθ g hg) hc
        (hX.rankOneTwist hf hdense hθ hc (RankOneLocalSystem.pullback g hg L) S) =
      L.twistCocycle (hX.barraudCorneaCocycle hf hdense (θ := g.comp θ)
        (comp_apply_criticalPoints_eq hθ g hg) hc S) := by
  rw [rankOneTwist_pullback, barraudCorneaCocycle_rankOneTwist]

end ChainSystem

/-! ### The DG Morse complex with coefficients in `𝓕 ⊗ L` -/

section Complex

variable (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (L : RankOneLocalSystem Y y₀ R)

/-- **The DG Morse complex with coefficients in `𝓕 ⊗ L`** is isomorphic to the DG Morse complex
with coefficients in `𝓕` of the twist of the chain system by `L`, by the identity of the underlying
families of coefficients. -/
noncomputable def dgMorseComplexTensorIso (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseComplex hf hdense hθ hc S (L.tensor.obj 𝓕) ≅
      hX.dgMorseComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 :=
  TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
    (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm 𝓕

/-- The isomorphism `dgMorseComplexTensorIso` is the identification of the twisted complex with
coefficients restricted along `Φ^L` with that of the image of the Barraud–Cornea cocycle under
`Φ^L`, which is the Barraud–Cornea cocycle of the twist (`barraudCorneaCocycle_rankOneTwist`). -/
theorem dgMorseComplexTensorIso_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕 =
      TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
        (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm 𝓕 :=
  (rfl)

/-- The isomorphism `dgMorseComplexTensorIso` is the identity of the underlying families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTensorIso_hom_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseComplex hf hdense hθ hc S (L.tensor.obj 𝓕)).X n) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n
        (((hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).hom.f n).hom a) :
          criticalPoints 𝓘(ℝ, E) f → 𝓕) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
        ((twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n a).val x) := by
  rw [dgMorseComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f L.twist
    (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm 𝓕 n a

/-- The inverse of `dgMorseComplexTensorIso` is the identity of the underlying families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTensorIso_inv_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕).X n) :
    (twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n
        (((hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv.f n).hom a) :
          criticalPoints 𝓘(ℝ, E) f → L.tensor.obj 𝓕) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕).symm
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n a).val x) := by
  have h := hX.twistedCochainComplexXEquiv_dgMorseComplexTensorIso_hom_f_apply hf hdense hθ hc S L
    𝓕 n (((hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv.f n).hom a)
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at h
  funext x
  rw [h]
  exact ((DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕).symm_apply_apply _).symm

/-- **The isomorphism `dgMorseComplexTensorIso` is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems, it commutes with the morphisms of DG Morse complexes induced by
`ψ ⊗ L` and by `ψ`. -/
@[reassoc]
theorem dgMorseComplexTensorIso_hom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (L.tensor.map ψ) ≫
        (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓖).hom =
      (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).hom ≫
        (hX.dgMorseComplexFunctor hf hdense hθ hc
          (hX.rankOneTwist hf hdense hθ hc L S)).map ψ := by
  rw [dgMorseComplexFunctor_map, dgMorseComplexFunctor_map, dgMorseComplexTensorIso,
    dgMorseComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality L.twist
    (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm ψ

/-- The form of `dgMorseComplexTensorIso_hom_naturality` for the inverses. -/
@[reassoc]
theorem dgMorseComplexTensorIso_inv_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseComplexFunctor hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S)).map ψ ≫
        (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓖).inv =
      (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv ≫
        (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (L.tensor.map ψ) :=
  -- The objects of `dgMorseComplexFunctor` agree with `dgMorseComplex` only after unfolding the
  -- functor (`dgMorseComplexFunctor_obj`), so `rw [Iso.comp_inv_eq]` does not match, and the square
  -- of the `hom` version is inverted as a commutative square.
  (CommSq.mk
    (hX.dgMorseComplexTensorIso_hom_naturality hf hdense hθ hc S L ψ).symm).horiz_inv.w.symm

end Complex

end IsAdaptedPseudoGradient

end TauCeti
