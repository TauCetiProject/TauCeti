/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.OrientationTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The Umkehr map of DG Morse complexes twisted by the orientation local systems

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, not assumed orientable. The integral Umkehr map of Barraud, Damian, Humilière and Oancea is

`φ_! : H_k(M'; 𝓕) → H_{k + n - n'}(M; φ^* 𝓕 ⊗ o_M ⊗ φ^* o_{M'})`,

with `o_M` and `o_{M'}` the orientation local systems. This file constructs it on DG Morse
complexes, for a Morse function `f₀` on `M` and a Morse function `f₁` on `M'`. As everywhere in the
DG Morse complexes, the local systems are read on `M` and `M'` through collapse maps `θ₀` and `θ`
sending the critical points to base points `x₀` and `y₀`, so the twists are by the pullbacks
`θ₀^* o_M` and `θ^* o_{M'}`; these are `o_M` and `o_{M'}`, and the map `g` of the target
coefficients is homotopic to `φ`, when `θ₀` and `θ` are homotopic to the identity.

The Umkehr map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom` is defined on the DG Morse
complexes of `-f₀` and `-f₁` for the chain systems of `f₀` and `f₁` read backwards
(`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`). On a nonorientable manifold these
do not give the trajectories of `-f` their signs: the sign also records whether the trajectory
preserves the orientation of the manifold. The backward chain system twisted by the orientation
local system (`TauCeti.IsAdaptedPseudoGradient.negMorseRankOneTwist`) corrects this, in the
following sense. Let the collapse map be homotopic to the identity, and the `0`-chains of the
chain system of `f` count the trajectories of the pseudo-gradient with their signs. Then, up to a
gauge transformation by signs depending only on the index, the `0`-chains of the twisted backward
chain system in index difference one count the trajectories for `-f` with their signs, for
suitably chosen orientations of the unstable manifolds of `-f`
(`TauCeti.IsAdaptedPseudoGradient.zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`), and
the gauge transformation gives an isomorphism of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`). Moving the twist from the chain
system to the coefficients (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`) reduces the
twisted Umkehr map to the untwisted one with coefficients in `𝓕 ⊗ o_{M'}`:

`C(-f₁, S₁⁻ ⊗ o_{M'}; 𝓕) ≅ C(-f₁, S₁⁻; 𝓕 ⊗ o_{M'}) ⟶ C(-f₀, S₀⁻; g^*(𝓕 ⊗ o_{M'}))⟦n' - n⟧`
`  ≅ C(-f₀, S₀⁻ ⊗ o_M; g^* 𝓕 ⊗ o_M ⊗ g^* o_{M'})⟦n' - n⟧`,

where the last isomorphism uses `o_M ⊗ o_M ≅ R`.

Only this last identity is used of the orientation local systems. So the construction
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`) is carried out for any rank-one
local systems `L₀` on the source and `L₁` on the target, and any `N` with `N ⊗ L₀ = g^* L₁`, and the
target has coefficients in `g^* 𝓕 ⊗ N`. The orientation local systems are the case `L₀ = o_M`,
`L₁ = o_{M'}` and `N = o_M ⊗ g^* o_{M'}`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexOrientationUmkehrHom`). When `g^* o_{M'} = o_M`, one
may take `N = 1` instead.

On the underlying families the twisted Umkehr map is the untwisted one, with the entries of the
cochain continuation cocycle twisted by `L₁`
(`twistedCochainComplexXEquiv_dgMorseComplexTwistedUmkehrHom_f_apply`). When `L₁` is trivial it is
the untwisted Umkehr map (`dgMorseComplexTwistedUmkehrHom_f_apply_of_eq_one`). For `L₁ = o_{M'}`
this is the case when `M'` is oriented
(`TauCeti.HomologicalOrientation.rankOneLocalSystem_orientation_eq_one`) and when `2 = 0` in the
coefficient ring, as in `𝔽₂`
(`TauCeti.RankOneLocalSystem.orientation_eq_one_of_two_eq_zero`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexTwistedUmkehrHom`: the Umkehr map twisted by local systems of rank one.
* `dgMorseComplexOrientationUmkehrHom`: the Umkehr map twisted by the orientation local systems.
* `dgMorseComplexTwistedUmkehrHomHomotopy`: the chain homotopy between the twisted Umkehr maps of
  two continuation chain systems joined by a parametrized chain system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `shiftMap_dgMorseComplexTwistedUmkehrHom`: on homology the twisted Umkehr map is the untwisted
  one with coefficients in `𝓕 ⊗ L₁`, between isomorphisms.
* `shiftMap_dgMorseComplexTwistedUmkehrHom_eq_zero_iff_shiftMap_dgMorseComplexUmkehrHom`,
  `bijective_shiftMap_dgMorseComplexTwistedUmkehrHom_iff_shiftMap_dgMorseComplexUmkehrHom`: so its
  vanishing and bijectivity are those of the untwisted map with coefficients in `𝓕 ⊗ L₁`.
* `twistedCochainComplexXEquiv_dgMorseComplexTwistedUmkehrHom_f_apply`: the twisted Umkehr map on
  the underlying families.
* `dgMorseComplexTwistedUmkehrHom_naturality`: it is natural in the coefficients.
* `dgMorseComplexTwistedUmkehrHom_f_apply_of_eq_one`: for a trivial twist it is the untwisted map.
* `homologyMap_dgMorseComplexTwistedUmkehrHom_eq`: on DG Morse homology it does not depend on the
  continuation chain system.
* `IsMorseSmale.quasiIso_dgMorseComplexTwistedUmkehrHom_id`: along the identity it is a
  quasi-isomorphism when the diagonal continuation chains have unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9, 10 and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v w

section Umkehr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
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
  {L₀ N : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)

/-- **The Umkehr map twisted by local systems of rank one.** Let `L₀` and `L₁` be rank-one local
systems on the source and the target, and `N` one with `N ⊗ L₀ = g^* L₁`. The twisted Umkehr map
runs from the DG Morse complex of `-f₁` with coefficients in `𝓕`, for the backward chain system of
`S₁` twisted by `L₁`, to the DG Morse complex of `-f₀` with coefficients in `g^* 𝓕 ⊗ N`, for the
backward chain system of `S₀` twisted by `L₀`, shifted by `n' - n`. It is the Umkehr map with
coefficients in
`𝓕 ⊗ L₁`, with the twists moved between the chain systems and the coefficients
(`dgMorseComplexTensorIso`). -/
noncomputable def dgMorseComplexTwistedUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
        (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧ :=
  ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg _ _ _ (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
      L₁ 𝓕).inv ≫
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (L₁.tensor.obj 𝓕) ≫
    (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
          ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
      ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
        (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧'

/-- The twisted Umkehr map is the composite of the inverse of `dgMorseComplexTensorIso` for `L₁`,
the Umkehr map with coefficients in `𝓕 ⊗ L₁`, the isomorphism
`g^*(𝓕 ⊗ L₁) ≅ (g^* 𝓕 ⊗ N) ⊗ L₀` of coefficients, and `dgMorseComplexTensorIso` for `L₀`. -/
theorem dgMorseComplexTwistedUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T hN 𝓕 =
      ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg _ _ _
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕).inv ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T (L₁.tensor.obj 𝓕) ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
              ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
          ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦
              (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧' :=
  (rfl)

/-! ### Reduction to the untwisted Umkehr map on homology -/

section Factorization

open HomologicalComplex Module

variable (𝓕 : DGLocalSystem Y y₀ R)

/-- **The twisted Umkehr map on homology is the untwisted one between isomorphisms.** It is the
Umkehr map with coefficients in `𝓕 ⊗ L₁`, preceded by the isomorphism moving the twist by `L₁` from
the chain system to the coefficients, and followed by the identification of `g^* (𝓕 ⊗ L₁)` with
`(N ⊗ g^* 𝓕) ⊗ L₀` and the isomorphism moving the twist by `L₀` back to the chain system. -/
theorem shiftMap_dgMorseComplexTwistedUmkehrHom {k k' : ℤ}
    (hk : (finrank ℝ E' : ℤ) - finrank ℝ E + k = k') :
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hN 𝓕) k k' hk =
      homologyMap ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕).inv k ≫
        (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
            Tm T (L₁.tensor.obj 𝓕)) k k' hk ≫
        homologyMap (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
              ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕)) k' ≫
        homologyMap ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom k' := by
  rw [dgMorseComplexTwistedUmkehrHom_def, Functor.shiftMap_comp', Functor.shiftMap_comp,
    CochainComplex.homologyFunctor_shift_map, CochainComplex.homologyFunctor_shift_map]
  -- The density hypotheses of the DG Morse complexes of `-f₀` and `-f₁` have their stated types
  -- only after unfolding the identification of the critical points of `-fᵢ` with those of `fᵢ`,
  -- so the motive of a rewrite with `homologyMap_comp` is not type-correct: it is applied as a
  -- term.
  exact congrArg _ (congrArg _ (homologyMap_comp _ _ _))

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The factor of the twisted Umkehr map after the untwisted one is an isomorphism on homology. -/
private theorem isIso_homologyMap_comp_homologyMap (k' : ℤ) :
    IsIso (homologyMap (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
              ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕)) k' ≫
        homologyMap ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom k') :=
  IsIso.comp_isIso' (Functor.map_isIso (homologyFunctor _ _ k') _)
    (Functor.map_isIso (homologyFunctor _ _ k') _)

/-- The twisted Umkehr map kills a class exactly when the untwisted Umkehr map with coefficients in
`𝓕 ⊗ L₁` kills the corresponding class. -/
theorem shiftMap_dgMorseComplexTwistedUmkehrHom_eq_zero_iff_shiftMap_dgMorseComplexUmkehrHom {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hN 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α = 0 ↔
      ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T (L₁.tensor.obj 𝓕)) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom
        ((homologyMap ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕).inv k).hom α) = 0 := by
  rw [shiftMap_dgMorseComplexTwistedUmkehrHom, ModuleCat.comp_apply, ModuleCat.comp_apply]
  have := hX₀.isIso_homologyMap_comp_homologyMap hf₀ hc₀ hdense₀ hθ₀ g hg (S₀ := S₀) hN 𝓕
    (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
  exact map_eq_zero_iff _ ((ConcreteCategory.isIso_iff_bijective _).1 this).injective

/-- The twisted Umkehr map is bijective in a degree exactly when the untwisted Umkehr map with
coefficients in `𝓕 ⊗ L₁` is. -/
theorem bijective_shiftMap_dgMorseComplexTwistedUmkehrHom_iff_shiftMap_dgMorseComplexUmkehrHom
    (k : ℤ) :
    Function.Bijective ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hN 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom ↔
      Function.Bijective ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T (L₁.tensor.obj 𝓕))
        k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom := by
  rw [shiftMap_dgMorseComplexTwistedUmkehrHom, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.coe_comp, LinearMap.coe_comp]
  have := hX₀.isIso_homologyMap_comp_homologyMap hf₀ hc₀ hdense₀ hθ₀ g hg (S₀ := S₀) hN 𝓕
    (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
  exact (((ConcreteCategory.isIso_iff_bijective _).1 this).of_comp_iff' _).trans
    (((ConcreteCategory.isIso_iff_bijective _).1 (Functor.map_isIso (homologyFunctor _ _ k)
      ((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕).inv)).of_comp_iff _)

end Factorization

/-- **The twisted Umkehr map on the underlying families.** Up to the identifications of the
underlying modules of `g^* 𝓕 ⊗ N`, `g^* 𝓕` and `𝓕`, in degree `k` it sends a family `a` on the
critical points of `-f₁` to `x ↦ ± Σ_z a z · Φ^{L₁}(νᵀ z x)`, with the sign of the untwisted Umkehr
map (`twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply`) and the entries of the cochain
continuation cocycle `νᵀ` (`morseDirectCochainCocycle`) twisted by `L₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexTwistedUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (a : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕).X k)
    (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕
        (DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
          ((twistedCochainComplexXEquiv _ _
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
              (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
              (((hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
                hθφ hθ g hg H Tm T hN 𝓕).f k).hom a)).val x)) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        ∑ z, MulOpposite.op (L₁.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x))) •
          (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a :
            criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕) ((Set.equivOfEq criticalPoints_neg).symm z) := by
  -- The images of `a` under the first factor, the first two and the first three.
  set a₁ := ((((hX₁.neg hf₁).dgMorseComplexTensorIso hf₁.neg _ _ _
    (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕).inv.f k).hom a)
  set a₂ := ((hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
    hg H Tm T (L₁.tensor.obj 𝓕)).f k).hom a₁
  set a₃ := ((((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
      ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕)).f
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))).hom a₂
  have h₁' := (hX₁.neg hf₁).twistedCochainComplexXEquiv_dgMorseComplexTensorIso_inv_f_apply hf₁.neg
    _ _ _ (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ 𝓕 k a
  have h₂' := hX₀.twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T (L₁.tensor.obj 𝓕) k a₁
  have h₃' := ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg _ _ _
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀
      S₀)).twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
        ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕)
          (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) a₂
  have h₄' := (hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseComplexTensorIso_hom_f_apply hf₀.neg
    _ _ _ (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
      (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) a₃
  rw [dgMorseComplexTwistedUmkehrHom_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f']
  -- The remaining steps are terms. The density hypotheses of the last two factors are stated
  -- through `Set.equivOfEq criticalPoints_neg`, and their middle object is a value of
  -- `dgMorseComplexFunctor` for one and a `dgMorseComplex` for the other, so
  -- `HomologicalComplex.comp_f` no longer matches. The terms unfold the composites
  -- (`HomologicalComplex.comp_f`, `ModuleCat.comp_apply`), and `h₃'` unfolds the functor in `a₃` to
  -- the morphism of twisted complexes (`dgMorseComplexFunctor_map`).
  refine (congrArg _ (congrArg _ (congrFun h₄' x))).trans ?_
  refine (congrArg _ (congrArg _ (congrArg _ (congrFun h₃' x)))).trans ?_
  refine (RankOneLocalSystem.restrictScalarsEquiv_tensorPullbackMulIso_hom_app_apply g hg hN 𝓕
    _).trans ?_
  refine (congrArg _ (congrArg _ (congrFun h₂' x))).trans ?_
  rw [Pi.smul_apply, map_zsmul_unit, map_zsmul_unit, LinearEquiv.apply_symm_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [DGRightModuleCat.restrictScalarsEquiv_smul, MulOpposite.unop_op]
  refine congrArg _ ((congrArg _ (congrFun h₁' _)).trans ?_)
  exact LinearEquiv.apply_symm_apply _ _

/-- **The twisted Umkehr map is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of DG
local systems on `(Y, y₀)`, it commutes with the morphisms of DG Morse complexes induced by `ψ` on
the source and by `g^* ψ ⊗ N` on the target. -/
@[reassoc]
theorem dgMorseComplexTwistedUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁)).map ψ ≫
      hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T hN 𝓖 =
    hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T hN 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
          (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseComplexTwistedUmkehrHom, dgMorseComplexTwistedUmkehrHom]
  -- The goal pastes four naturality squares. The middle objects of the composites agree only up to
  -- unfolding the coefficient functors, so the squares are pasted with `CommSq.horiz_comp`.
  exact (CommSq.horiz_comp
    (CommSq.mk ((hX₁.neg hf₁).dgMorseComplexTensorIso_inv_naturality hf₁.neg _ _ _
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ ψ).symm)
    (CommSq.horiz_comp
      (CommSq.mk (hX₀.dgMorseComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T (L₁.tensor.map ψ)).symm)
      ((shiftFunctor _ ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)).map_commSq
        (CommSq.horiz_comp
          ((((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map_commSq
              (CommSq.mk ((RankOneLocalSystem.tensorPullbackMulIso g hg
                hN).hom.naturality ψ).symm)))
          (CommSq.mk ((hX₀.neg hf₀).dgMorseComplexTensorIso_hom_naturality hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
            (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ))).symm))))).w.symm

/-- **For a trivial twist the twisted Umkehr map is the Umkehr map.** If `L₁` is trivial, families
of the source of the twisted Umkehr map and of the Umkehr map (`dgMorseComplexUmkehrHom`) which
agree have the same image, up to the identification of the underlying modules of `g^* 𝓕 ⊗ N` and
`g^* 𝓕`. -/
theorem dgMorseComplexTwistedUmkehrHom_f_apply_of_eq_one (hL₁ : L₁ = 1) (𝓕 : DGLocalSystem Y y₀ R)
    (k : ℤ)
    (a : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕).X k)
    (a' : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕).X k)
    (haa' : (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a :
        criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕) =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a' :
        criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕))
    (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
        ((twistedCochainComplexXEquiv _ _
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
            (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
            (((hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
              hθφ hθ g hg H Tm T hN 𝓕).f k).hom a)).val x) =
      (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕).f k).hom a')).val x := by
  apply (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).injective
  have h' := congrFun (hX₀.twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 k a') x
  refine (hX₀.twistedCochainComplexXEquiv_dgMorseComplexTwistedUmkehrHom_f_apply φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN 𝓕 k a x).trans (Eq.trans ?_
      (congrArg _ h').symm)
  have hL (b) : L₁.twist b = b := by rw [hL₁, RankOneLocalSystem.twist_one, DGAlgHom.id_apply]
  rw [Pi.smul_apply, map_zsmul_unit, LinearEquiv.apply_symm_apply, ← haa']
  simp only [hL]

/-! ### Independence of the continuation chain system -/

section Homotopy

variable {T} {T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')

/-- **The twisted Umkehr map does not depend on the continuation chain system, up to chain
homotopy**: two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized chain
system `η` on the constant homotopy at `φ`, give chain homotopic twisted Umkehr maps. -/
noncomputable def dgMorseComplexTwistedUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T' hN 𝓕)
      (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hN 𝓕) :=
  ((hX₀.dgMorseComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
    H Tm η (L₁.tensor.obj 𝓕)).compRight _).compLeft _

include η in
/-- **The twisted Umkehr map on DG Morse homology does not depend on the continuation chain
system**: two continuation chain systems along `φ`, joined by a parametrized chain system on the
constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T' hN 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T hN 𝓕) k :=
  (hX₀.dgMorseComplexTwistedUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
    g hg H Tm hN η 𝓕).homologyMap_eq k

end Homotopy

end Umkehr

/-! ### The twisted Umkehr map along the identity -/

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c₀ c₁ : ι → ℝ} (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₀ i ≠ f x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc₀ x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc₁ x y z) S₀ S₁)
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))
  {L₀ N : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)

/-- **The twisted Umkehr map along the identity is a quasi-isomorphism**, for a continuation chain
system `T` on the continuation spaces along the identity of `M` whose diagonal chains have unit
augmentation. -/
theorem quasiIso_dgMorseComplexTwistedUmkehrHom_id
    (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ hθ g hg H Tm T hN 𝓕) := by
  have := h.quasiIso_dgMorseComplexUmkehrHom_id hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm hT
    (L₁.tensor.obj 𝓕)
  rw [dgMorseComplexTwistedUmkehrHom_def (hθφ := hθ)]
  -- The other factors are isomorphisms. The middle objects agree only up to unfolding the
  -- coefficient functors, so the instances are composed explicitly.
  refine quasiIso_comp _ _ (hφ := inferInstance)
    (hφ' := quasiIso_comp _ _ (hφ := this) (hφ' := ?_))
  refine @quasiIso_of_isIso _ _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_) _ _
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_hom _)

end IsMorseSmale

/-! ### The Umkehr map twisted by the orientation local systems -/

section Orientation

variable {E M E' M' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M'] [CompactSpace M']
  [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {θ₀ : C(M, M)} {x₀ : M} (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {θ : C(M', M')} {y₀ : M'}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(M, M')) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type w} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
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
  {d d' : ℕ} (hd : Module.finrank ℝ E = d) (hd' : Module.finrank ℝ E' = d')

/-- **The Umkehr map twisted by the orientation local systems** `o_M` and `o_{M'}`:
`φ_! : C(-f₁; 𝓕) ⟶ C(-f₀; g^* 𝓕 ⊗ (o_M ⊗ g^* o_{M'}))⟦n' - n⟧`, on the DG Morse complexes of the
backward chain systems twisted by `o_{M'}` and `o_M`. Neither manifold is assumed orientable. This
is `dgMorseComplexTwistedUmkehrHom` for `L₀ = o_M`, `L₁ = o_{M'}` and `N = o_M ⊗ g^* o_{M'}`, so
the results about that map apply to it.

The local systems are read through the collapse maps `θ₀` and `θ`, which send the critical points
to the base points `x₀` and `y₀`: the twists act by the holonomies of `o_M` and `o_{M'}` along
`θ₀ ∘ γ` and `θ ∘ γ`, so they are the twists by the pullbacks `θ₀^* o_M` and `θ^* o_{M'}`. These are
the orientation local systems when `θ₀` and `θ` are homotopic to the identity. Under this
hypothesis, and when the `0`-chains of `S₀` and `S₁` count the trajectories of `X₀` and `X₁` with
their signs, the twisted backward chain systems give the trajectories of `-f₀` and `-f₁` their
signs in index difference one, up to a gauge transformation by signs depending only on the index
and for suitably chosen orientations of the unstable manifolds
(`zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`). For other collapse maps, for instance
constant ones, the twists may be trivial. -/
noncomputable abbrev dgMorseComplexOrientationUmkehrHom (𝓕 : DGLocalSystem M' y₀ R) :=
  hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
    Tm T (L₀ := RankOneLocalSystem.orientation R hd x₀)
    (N := RankOneLocalSystem.orientation R hd x₀ *
      RankOneLocalSystem.pullback g hg (RankOneLocalSystem.orientation R hd' y₀))
    (L₁ := RankOneLocalSystem.orientation R hd' y₀)
    (by rw [mul_right_comm, RankOneLocalSystem.orientation_mul_self, one_mul]) 𝓕

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
