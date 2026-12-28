/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative.Naturality
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted

/-!
# The Umkehr maps of sublevel pairs twisted by the orientation local systems

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, not assumed orientable, which maps the sublevel `W = {f₀ ≤ a}` of a Morse function on `M` into
the sublevel `W' = {f₁ ≤ b}` of a Morse function on `M'`. The integral Umkehr maps of the pairs have
their target twisted by the orientation local systems:

* `φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; φ^* 𝓕 ⊗ o_M ⊗ φ^* o_{M'})`, the relative Umkehr map
  of the sublevels;
* `φ_! : H_k({f₁ ≥ b}; 𝓕) → H_{k + n - n'}({f₀ ≥ a}; φ^* 𝓕 ⊗ o_M ⊗ φ^* o_{M'})`, the Umkehr map of
  the superlevels.

This file constructs them on DG Morse complexes. As for closed manifolds
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`), the local systems are read on
`M` and `M'` through collapse maps `θ₀` and `θ` sending the critical points to base points, so the
twists are by the pullbacks `θ₀^* o_M` and `θ^* o_{M'}`. These are `o_M` and `o_{M'}`, and the map
`g` of the target coefficients is homotopic to `φ`, when `θ₀` and `θ` are homotopic to the identity;
for other collapse maps, for instance constant ones, the twists may be trivial. The construction is
carried out for any rank-one local systems `L₀` on the source and `L₁` on the target, and any `N`
with `N ⊗ L₀ = g^* L₁`. The twisted map is the untwisted one with coefficients in `𝓕 ⊗ L₁`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexUmkehrHom`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexUmkehrHom`), between isomorphisms which
move the twist from the chain system to the coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexTensorIso`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexTensorIso`). The orientation local
systems are the case `L₀ = o_M`, `L₁ = o_{M'}` and `N = o_M ⊗ g^* o_{M'}`. When `L₁` is trivial, as
is `o_{M'}` for an oriented `M'`, the twisted maps are the untwisted ones.

These isomorphisms are compatible with the short exact sequences of the pairs. So the twisted
Umkehr map of the superlevels, the twisted Umkehr map of `φ` and the twisted relative Umkehr map of
the sublevels form a morphism of short exact sequences, and on homology they commute with the
connecting maps up to the sign `(-1)^(n' - n)`.

As in `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative`, every statement is about the specified
DG Morse complexes. The readings in terms of the homology of `(W, ∂W)` are the intended
interpretation, for regular values, for collapse maps homotopic to the identity and for chain
systems representing the trajectory and continuation spaces.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexTwistedUmkehrHom`, `dgMorseSuperlevelComplexTwistedUmkehrHom`: the
  Umkehr map of the superlevels and the relative Umkehr map of the sublevels, twisted by local
  systems of rank one.
* `dgMorseStrictSublevelShortComplexTwistedUmkehrHom`: the morphism of the short exact sequences of
  the two pairs formed by these maps and the twisted Umkehr map.
* `dgMorseStrictSublevelComplexTwistedUmkehrHomHomotopy`,
  `dgMorseSuperlevelComplexTwistedUmkehrHomHomotopy`: the chain homotopies between the twisted
  Umkehr maps of two continuation chain systems joined by a parametrized chain system.
* `dgMorseStrictSublevelComplexOrientationUmkehrHom`,
  `dgMorseSuperlevelComplexOrientationUmkehrHom`: the maps twisted by the orientation local systems,
  read through the collapse maps.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTwistedUmkehrHom_f_apply`,
  `twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTwistedUmkehrHom_f_apply`: the two maps on
  the underlying families.
* `dgMorseStrictSublevelComplexTwistedUmkehrHom_naturality`,
  `dgMorseSuperlevelComplexTwistedUmkehrHom_naturality`: they are natural in the coefficients.
* `dgMorseStrictSublevelComplexTwistedUmkehrHom_f_apply_of_eq_one`,
  `dgMorseSuperlevelComplexTwistedUmkehrHom_f_apply_of_eq_one`: for a trivial twist they are the
  untwisted maps.
* `δ_comp_shiftMap_dgMorseStrictSublevelComplexTwistedUmkehrHom`: they commute with the connecting
  maps up to the sign `(-1)^(n' - n)`.
* `homologyMap_dgMorseStrictSublevelComplexTwistedUmkehrHom_eq`,
  `homologyMap_dgMorseSuperlevelComplexTwistedUmkehrHom_eq`: on homology they do not depend on the
  continuation chain system.
* `IsMorseSmale.quasiIso_dgMorseStrictSublevelComplexTwistedUmkehrHom_id`,
  `IsMorseSmale.quasiIso_dgMorseSuperlevelComplexTwistedUmkehrHom_id`: along the identity, with
  equal levels, they are quasi-isomorphisms when the diagonal continuation chains at the relevant
  critical points have unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 9, 10 and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

noncomputable section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v w

section Relative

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-! ### The two twisted Umkehr maps -/

/-- **The Umkehr map of the superlevels twisted by local systems of rank one**, for `φ : M → M'`
mapping `{f₀ ≤ a}` into `{f₁ ≤ b}` and rank-one local systems with `N ⊗ L₀ = g^* L₁`. It runs from
the strict sublevel DG Morse complex of `-f₁` at `-b` with coefficients in `𝓕`, for the backward
chain system of `S₁` twisted by `L₁`, to that of `-f₀` at `-a` with coefficients in `g^* 𝓕 ⊗ N`, for
the backward chain system of `S₀` twisted by `L₀`, shifted by `n' - n`. It is the Umkehr map
`dgMorseStrictSublevelComplexUmkehrHom` with coefficients in `𝓕 ⊗ L₁`, with the twists moved between
the chain systems and the coefficients (`dgMorseStrictSublevelComplexTensorIso`). For regular
values, `L₀` and `L₁` the orientation local systems and `θ₀` and `θ` homotopic to the identity, this
is the chain-level form of `φ_! : H_k({f₁ ≥ b}; 𝓕) → H_{k + n - n'}({f₀ ≥ a}; g^* 𝓕 ⊗ N)`. -/
def dgMorseStrictSublevelComplexTwistedUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseStrictSublevelComplex hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧ :=
  ((hX₁.neg hf₁).dgMorseStrictSublevelComplexTensorIso hf₁.neg _ _ _
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕).inv ≫
    hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) ≫
    (((hX₀.neg hf₀).dgMorseStrictSublevelComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map
          ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
      ((hX₀.neg hf₀).dgMorseStrictSublevelComplexTensorIso hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
        (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧'

/-- The twisted Umkehr map of the superlevels is the composite of the inverse of
`dgMorseStrictSublevelComplexTensorIso` for `L₁`, the Umkehr map with coefficients in `𝓕 ⊗ L₁`,
the isomorphism `g^*(𝓕 ⊗ L₁) ≅ (g^* 𝓕 ⊗ N) ⊗ L₀` of coefficients, and
`dgMorseStrictSublevelComplexTensorIso` for `L₀`. -/
theorem dgMorseStrictSublevelComplexTwistedUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 =
      ((hX₁.neg hf₁).dgMorseStrictSublevelComplexTensorIso hf₁.neg _ _ _
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕).inv ≫
        hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) ≫
        (((hX₀.neg hf₀).dgMorseStrictSublevelComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map
              ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
          ((hX₀.neg hf₀).dgMorseStrictSublevelComplexTensorIso hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦(Module.finrank ℝ E' : ℤ) -
              Module.finrank ℝ E⟧' :=
  (rfl)

/-- **The relative Umkehr map of the sublevels twisted by local systems of rank one**, for
`φ : M → M'` mapping `W = {f₀ ≤ a}` into `W' = {f₁ ≤ b}` and rank-one local systems with
`N ⊗ L₀ = g^* L₁`. It runs from the superlevel DG Morse complex of `-f₁` at `-b` with coefficients
in `𝓕`, for the backward chain system of `S₁` twisted by `L₁`, to that of `-f₀` at `-a` with
coefficients in `g^* 𝓕 ⊗ N`, for the backward chain system of `S₀` twisted by `L₀`, shifted by
`n' - n`. It is the Umkehr map `dgMorseSuperlevelComplexUmkehrHom` with coefficients in `𝓕 ⊗ L₁`,
with the twists moved between the chain systems and the coefficients
(`dgMorseSuperlevelComplexTensorIso`). For regular values, `L₀` and `L₁` the orientation local
systems and `θ₀` and `θ` homotopic to the identity, this is the chain-level form of
`φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕 ⊗ N)`. -/
def dgMorseSuperlevelComplexTwistedUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseSuperlevelComplex hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧ :=
  ((hX₁.neg hf₁).dgMorseSuperlevelComplexTensorIso hf₁.neg _ _ _
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕).inv ≫
    hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) ≫
    (((hX₀.neg hf₀).dgMorseSuperlevelComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map
          ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
      ((hX₀.neg hf₀).dgMorseSuperlevelComplexTensorIso hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
        (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧'

/-- The twisted relative Umkehr map of the sublevels is the composite of the inverse of
`dgMorseSuperlevelComplexTensorIso` for `L₁`, the Umkehr map with coefficients in `𝓕 ⊗ L₁`,
the isomorphism `g^*(𝓕 ⊗ L₁) ≅ (g^* 𝓕 ⊗ N) ⊗ L₀` of coefficients, and
`dgMorseSuperlevelComplexTensorIso` for `L₀`. -/
theorem dgMorseSuperlevelComplexTwistedUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 =
      ((hX₁.neg hf₁).dgMorseSuperlevelComplexTensorIso hf₁.neg _ _ _
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕).inv ≫
        hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) ≫
        (((hX₀.neg hf₀).dgMorseSuperlevelComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map
              ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
          ((hX₀.neg hf₀).dgMorseSuperlevelComplexTensorIso hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)⟦(Module.finrank ℝ E' : ℤ) -
              Module.finrank ℝ E⟧' :=
  (rfl)

/-! ### The twisted Umkehr maps on the underlying families -/

/-- **The twisted Umkehr map of the superlevels on the underlying families.** Up to the
identifications of the underlying modules of `g^* 𝓕 ⊗ N`, `g^* 𝓕` and `𝓕`, in degree `k` it sends a
family `u` on the critical points of `f₁` above `b` to the family on those of `f₀` above
`a` with value `± Σ_z u z · Φ^{L₁}(νᵀ z x)` at `x`, the sum over the critical points `z`
above `b`, with the sign of the untwisted map
(`twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply`) and the entries
of the cochain continuation cocycle `νᵀ` (`morseDirectCochainCocycle`) twisted by `L₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTwistedUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).X k)
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | (-f₀) x < -a}) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕
        (DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
          ((twistedCochainComplexXEquiv _ _
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
              (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
              (((hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
                hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).f k).hom u)).val x)) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        ∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z},
          MulOpposite.op (L₁.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
              hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z
                (Set.equivOfEq criticalPoints_neg x))) •
            (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
              {x : criticalPoints 𝓘(ℝ, E') (-f₁) | (-f₁) x < -b} → 𝓕)
              (((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff).symm
                z) := by
  rw [dgMorseStrictSublevelComplexTwistedUmkehrHom_def]
  -- The complexes and the functor of the coefficients unfold to twisted complexes and to
  -- `twistedCochainComplexMap` only at default transparency.
  exact TwistingCocycle.twistedCochainComplexXEquiv_restrictScalars_comp_shift_f_apply
    L₁.twist L₀.twist _ _ _ ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) _ _
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) (L₁.tensor.obj 𝓕)).symm.toLinearMap
    ((DGRightModuleCat.restrictScalarsEquiv N.twist
      ((DGLocalSystem.pullback R g hg).obj 𝓕)).trans
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕)).toLinearMap k _
    ((hX₁.neg hf₁).twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTensorIso_inv_f_apply
      hf₁.neg _ _ _ (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕 k)
    ((hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTensorIso_hom_f_apply
      hf₀.neg _ _ _ (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a) _ _)
    (hX₀.twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) k)
    (fun y ↦ (RankOneLocalSystem.restrictScalarsEquiv_tensorPullbackMulIso_hom_app_apply g hg hN 𝓕
      _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ y))) u x

/-- **The twisted relative Umkehr map of the sublevels on the underlying families.** Up to the
identifications of the underlying modules of `g^* 𝓕 ⊗ N`, `g^* 𝓕` and `𝓕`, in degree `k` it sends a
family `u` on the critical points of `f₁` at or below `b` to the family on those of `f₀`
at or below `a` with value `± Σ_z u z · Φ^{L₁}(νᵀ z x)` at `x`, the sum over the critical points `z`
at or below `b`, with the sign of the untwisted map
(`twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply`) and the entries
of the cochain continuation cocycle `νᵀ` (`morseDirectCochainCocycle`) twisted by `L₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTwistedUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).X k)
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x}) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕
        (DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
          ((twistedCochainComplexXEquiv _ _
            (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
              (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
              (((hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
                hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).f k).hom u)).val x)) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        ∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b},
          MulOpposite.op (L₁.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
              hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z
                (Set.equivOfEq criticalPoints_neg x))) •
            (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
              {x : criticalPoints 𝓘(ℝ, E') (-f₁) | -b ≤ (-f₁) x} → 𝓕)
              (((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm
                z) := by
  rw [dgMorseSuperlevelComplexTwistedUmkehrHom_def]
  -- The complexes and the functor of the coefficients unfold to twisted complexes and to
  -- `twistedCochainComplexMap` only at default transparency.
  exact TwistingCocycle.twistedCochainComplexXEquiv_restrictScalars_comp_shift_f_apply
    L₁.twist L₀.twist _ _ _ ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) _ _
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) (L₁.tensor.obj 𝓕)).symm.toLinearMap
    ((DGRightModuleCat.restrictScalarsEquiv N.twist
      ((DGLocalSystem.pullback R g hg).obj 𝓕)).trans
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕)).toLinearMap k _
    ((hX₁.neg hf₁).twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTensorIso_inv_f_apply
      hf₁.neg _ _ _ (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕 k)
    ((hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTensorIso_hom_f_apply
      hf₀.neg _ _ _ (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a) _ _)
    (hX₀.twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) k)
    (fun y ↦ (RankOneLocalSystem.restrictScalarsEquiv_tensorPullbackMulIso_hom_app_apply g hg hN 𝓕
      _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ y))) u x

/-! ### Naturality in the coefficients -/

/-- **The twisted Umkehr map of the superlevels is natural in the coefficients**: for a
morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of
strict sublevel DG Morse complexes induced by `ψ` on the source and by `g^* ψ ⊗ N` on the target. -/
@[reassoc]
theorem dgMorseStrictSublevelComplexTwistedUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseStrictSublevelComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b)).map ψ ≫
      hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓖 =
    hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseStrictSublevelComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)).map
          (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseStrictSublevelComplexTwistedUmkehrHom_def,
    dgMorseStrictSublevelComplexTwistedUmkehrHom_def]
  -- The goal pastes four naturality squares. The middle objects of the composites agree only up to
  -- unfolding the coefficient functors, so the squares are pasted with `CommSq.horiz_comp`.
  exact (CommSq.horiz_comp (CommSq.horiz_inv (CommSq.mk
      ((hX₁.neg hf₁).dgMorseStrictSublevelComplexTensorIso_hom_naturality hf₁.neg _ _ _
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) ψ).symm))
    (CommSq.horiz_comp (CommSq.mk
      (hX₀.dgMorseStrictSublevelComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.map ψ)).symm)
      (Functor.map_commSq _ (CommSq.horiz_comp ⟨Eq.symm
        ((((hX₀.neg hf₀).dgMorseStrictSublevelComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map_comp _ _).symm.trans
          ((Functor.congr_map _ ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.naturality
            ψ)).trans (Functor.map_comp _ _ _)))⟩
        ⟨Eq.symm
        ((hX₀.neg hf₀).dgMorseStrictSublevelComplexTensorIso_hom_naturality hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
          (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ)))⟩)))).w.symm

/-- **The twisted relative Umkehr map of the sublevels is natural in the coefficients**: for a
morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of
superlevel DG Morse complexes induced by `ψ` on the source and by `g^* ψ ⊗ N` on the target. -/
@[reassoc]
theorem dgMorseSuperlevelComplexTwistedUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseSuperlevelComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b)).map ψ ≫
      hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓖 =
    hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseSuperlevelComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)).map
          (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseSuperlevelComplexTwistedUmkehrHom_def,
    dgMorseSuperlevelComplexTwistedUmkehrHom_def]
  -- The goal pastes four naturality squares. The middle objects of the composites agree only up to
  -- unfolding the coefficient functors, so the squares are pasted with `CommSq.horiz_comp`.
  exact (CommSq.horiz_comp (CommSq.horiz_inv (CommSq.mk
      ((hX₁.neg hf₁).dgMorseSuperlevelComplexTensorIso_hom_naturality hf₁.neg _ _ _
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) ψ).symm))
    (CommSq.horiz_comp (CommSq.mk
      (hX₀.dgMorseSuperlevelComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.map ψ)).symm)
      (Functor.map_commSq _ (CommSq.horiz_comp ⟨Eq.symm
        ((((hX₀.neg hf₀).dgMorseSuperlevelComplexFunctor hf₀.neg _ _ _
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map_comp _ _).symm.trans
          ((Functor.congr_map _ ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.naturality
            ψ)).trans (Functor.map_comp _ _ _)))⟩
        ⟨Eq.symm
        ((hX₀.neg hf₀).dgMorseSuperlevelComplexTensorIso_hom_naturality hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
          (N.tensor.map ((DGLocalSystem.pullback R g hg).map ψ)))⟩)))).w.symm

/-! ### Trivial twists -/

/-- **For a trivial twist the twisted Umkehr map of the superlevels is the untwisted one.** If `L₁`
is trivial, families of the sources of the two maps which agree have the same image, up to the
identification of the underlying modules of `g^* 𝓕 ⊗ N` and `g^* 𝓕`. -/
theorem dgMorseStrictSublevelComplexTwistedUmkehrHom_f_apply_of_eq_one (hL₁ : L₁ = 1)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).X k)
    (u' : ((hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).X k)
    (huu' : (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
        {x : criticalPoints 𝓘(ℝ, E') (-f₁) | (-f₁) x < -b} → 𝓕) =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u' :
        {x : criticalPoints 𝓘(ℝ, E') (-f₁) | (-f₁) x < -b} → 𝓕))
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | (-f₀) x < -a}) :
    DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
        ((twistedCochainComplexXEquiv _ _
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
            (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
            (((hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
              hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).f k).hom u)).val x) =
      (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).f k).hom u')).val x := by
  exact DGAlgHom.eq_of_eq_id_of_apply_eq_smul_sum L₁.twist
    (hL₁ ▸ RankOneLocalSystem.twist_one)
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕) _ _
    (hX₀.twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTwistedUmkehrHom_f_apply φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 k u x)
    (congrFun (hX₀.twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 k u') x)
    (fun _ ↦ congrFun huu' _)

/-- **For a trivial twist the twisted relative Umkehr map of the sublevels is the untwisted one.**
If `L₁` is trivial, families of the sources of the two maps which agree have the same image, up to
the identification of the underlying modules of `g^* 𝓕 ⊗ N` and `g^* 𝓕`. -/
theorem dgMorseSuperlevelComplexTwistedUmkehrHom_f_apply_of_eq_one (hL₁ : L₁ = 1)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).X k)
    (u' : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).X k)
    (huu' : (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
        {x : criticalPoints 𝓘(ℝ, E') (-f₁) | -b ≤ (-f₁) x} → 𝓕) =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u' :
        {x : criticalPoints 𝓘(ℝ, E') (-f₁) | -b ≤ (-f₁) x} → 𝓕))
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x}) :
    DGRightModuleCat.restrictScalarsEquiv N.twist ((DGLocalSystem.pullback R g hg).obj 𝓕)
        ((twistedCochainComplexXEquiv _ _
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)).isDGRightModule
            (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
            (((hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
              hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).f k).hom u)).val x) =
      (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).f k).hom u')).val x := by
  exact DGAlgHom.eq_of_eq_id_of_apply_eq_smul_sum L₁.twist
    (hL₁ ▸ RankOneLocalSystem.twist_one)
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕) _ _
    (hX₀.twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTwistedUmkehrHom_f_apply φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 k u x)
    (congrFun (hX₀.twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 k u') x)
    (fun _ ↦ congrFun huu' _)

/-! ### The morphism of the pair sequences -/

section Pair

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]

/-- **The twisted Umkehr map of a map of sublevel pairs** as a morphism from the short exact
sequence of the strict sublevel of `-f₁` at `-b`, for the backward chain system twisted by `L₁` and
with coefficients in `𝓕`, to that of `-f₀` at `-a`, for the backward chain system twisted by `L₀`
and with coefficients in `g^* 𝓕 ⊗ N`, shifted by `n' - n`. Its components are the twisted Umkehr
map of the superlevels, the twisted Umkehr map (`dgMorseComplexTwistedUmkehrHom`) and the twisted
relative Umkehr map of the sublevels. -/
def dgMorseStrictSublevelShortComplexTwistedUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).map
        (shiftFunctor (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) :=
  ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplexTensorIso hf₁.neg _ _ _
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) L₁ (-b) 𝓕).inv ≫
    hX₀.dgMorseStrictSublevelShortComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ (L₁.tensor.obj 𝓕) ≫
    (shiftFunctor (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)).mapShortComplex.map
      (((hX₀.neg hf₀).dgMorseStrictSublevelShortComplexFunctor hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)).map
            ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕) ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplexTensorIso hf₀.neg _ _ _
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ (-a)
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).hom)

@[simp]
theorem dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).τ₁ =
      hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 := by
  rw [dgMorseStrictSublevelShortComplexTwistedUmkehrHom,
    dgMorseStrictSublevelComplexTwistedUmkehrHom_def]
  -- The goal matches the factors one by one. The components of a composite of morphisms of
  -- short complexes, and of the image of a morphism under `Functor.mapShortComplex`, are the
  -- composite and the image of the components by definition (`ShortComplex.comp_τ₁` and
  -- `Functor.mapShortComplex_map_τ₁`). `rw` with these and with the component lemmas of the factors
  -- does not match, since the implicit arguments of the factors agree with those of the twisted map
  -- only up to unfolding, so the components are matched by `congrArg₂`.
  exact congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexTensorIso_inv_τ₁ ..)
    (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexUmkehrHom_τ₁ ..)
      (congrArg (fun h ↦ h⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧')
        (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexFunctor_map_τ₁ ..)
          (dgMorseStrictSublevelShortComplexTensorIso_hom_τ₁ ..))))

@[simp]
theorem dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).τ₂ =
      hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        hθ₀ hθφ hθ g hg H Tm T hN 𝓕 := by
  rw [dgMorseStrictSublevelShortComplexTwistedUmkehrHom,
    dgMorseComplexTwistedUmkehrHom_def]
  -- The goal matches the factors one by one. The components of a composite of morphisms of
  -- short complexes, and of the image of a morphism under `Functor.mapShortComplex`, are the
  -- composite and the image of the components by definition (`ShortComplex.comp_τ₂` and
  -- `Functor.mapShortComplex_map_τ₂`). `rw` with these and with the component lemmas of the factors
  -- does not match, since the implicit arguments of the factors agree with those of the twisted map
  -- only up to unfolding, so the components are matched by `congrArg₂`.
  exact congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexTensorIso_inv_τ₂ ..)
    (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexUmkehrHom_τ₂ ..)
      (congrArg (fun h ↦ h⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧')
        (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexFunctor_map_τ₂ ..)
          (dgMorseStrictSublevelShortComplexTensorIso_hom_τ₂ ..))))

@[simp]
theorem dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).τ₃ =
      hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 := by
  rw [dgMorseStrictSublevelShortComplexTwistedUmkehrHom,
    dgMorseSuperlevelComplexTwistedUmkehrHom_def]
  -- The goal matches the factors one by one. The components of a composite of morphisms of
  -- short complexes, and of the image of a morphism under `Functor.mapShortComplex`, are the
  -- composite and the image of the components by definition (`ShortComplex.comp_τ₃` and
  -- `Functor.mapShortComplex_map_τ₃`). `rw` with these and with the component lemmas of the factors
  -- does not match, since the implicit arguments of the factors agree with those of the twisted map
  -- only up to unfolding, so the components are matched by `congrArg₂`.
  exact congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexTensorIso_inv_τ₃ ..)
    (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexUmkehrHom_τ₃ ..)
      (congrArg (fun h ↦ h⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧')
        (congrArg₂ CategoryStruct.comp (dgMorseStrictSublevelShortComplexFunctor_map_τ₃ ..)
          (dgMorseStrictSublevelShortComplexTensorIso_hom_τ₃ ..))))

/-- **The twisted Umkehr map of the superlevels is the restriction of the twisted Umkehr map**: the
inclusions of the strict sublevel DG Morse complexes of `-f₁` at `-b` and of `-f₀` at `-a`
intertwine the two maps. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexTwistedUmkehrHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).f ≫
        hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hN 𝓕 =
      hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
              (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
              (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
              (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).f⟦(Module.finrank ℝ E' : ℤ) -
                Module.finrank ℝ E⟧' := by
  rw [← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₁,
    ← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₂ (hφ := hφ)]
  exact (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).comm₁₂.symm

/-- **The twisted relative Umkehr map of the sublevels is induced by the twisted Umkehr map**: the
projections of the DG Morse complexes of `-f₁` and `-f₀` onto their superlevel complexes at `-b` and
`-a` intertwine the two maps. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexTwistedUmkehrHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).g ≫
        hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕 =
      hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hN 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
              (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
              (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
              (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).g⟦(Module.finrank ℝ E' : ℤ) -
                Module.finrank ℝ E⟧' := by
  rw [← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₃,
    ← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₂ (hφ := hφ)]
  exact (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕).comm₂₃.symm

/-- **The twisted Umkehr maps commute with the connecting maps up to the sign `(-1)^(n' - n)`.** On
DG Morse homology, the connecting map of the strict sublevel of `-f₁` at `-b` followed by the
twisted Umkehr map of the superlevels is `(-1)^(n' - n)` times the twisted relative Umkehr map of
the sublevels followed by the connecting map of the strict sublevel of `-f₀` at `-a`. The sign is
that of the differential of a complex shifted by `n' - n`, as for the untwisted maps
(`δ_comp_shiftMap_dgMorseStrictSublevelComplexUmkehrHom`). -/
@[reassoc]
theorem δ_comp_shiftMap_dgMorseStrictSublevelComplexTwistedUmkehrHom (𝓕 : DGLocalSystem Y y₀ R)
    (i j i' j' : ℤ) (hij : i + 1 = j) (hi : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + i = i')
    (hj : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + j = j') :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex_shortExact hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) (-b) 𝓕).δ i j hij ≫
        (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) j j' hj =
      ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E).negOnePow •
        ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
            (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
              hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) i i' hi ≫
          ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex_shortExact hf₀.neg
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
                (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
                (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
                (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) (-a)
                (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕))).δ i' j'
            (by simp; lia)) := by
  rw [← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₁,
    ← dgMorseStrictSublevelShortComplexTwistedUmkehrHom_τ₃]
  exact ShortComplex.ShortExact.δ_comp_shiftMap_τ₁ _ _ _
    (hX₀.dgMorseStrictSublevelShortComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) i j i' j' hij hi hj

end Pair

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

/-- **The twisted Umkehr map of the superlevels does not depend on the continuation chain
system, up to chain homotopy**: two continuation chain systems `T` and `T'` along `φ`, joined by a
parametrized chain system `η` on the constant homotopy at `φ`, give chain homotopic maps. -/
def dgMorseStrictSublevelComplexTwistedUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T' hN hφ 𝓕)
      (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) :=
  -- The twisted maps unfold to their defining composites
  -- (`dgMorseStrictSublevelComplexTwistedUmkehrHom_def`, proved by `rfl`), so the homotopy
  -- between the untwisted maps composed on both sides is a homotopy between them.
  ((hX₀.dgMorseStrictSublevelComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm hφ η (L₁.tensor.obj 𝓕)).compRight _).compLeft _

include η in
/-- **The twisted Umkehr map of the superlevels on homology does not depend on the
continuation chain system**: two continuation chain systems along `φ`, joined by a parametrized
chain system on the constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseStrictSublevelComplexTwistedUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R)
    (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T' hN hφ 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) k :=
  (hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm hN hφ η 𝓕).homologyMap_eq k

/-- **The twisted relative Umkehr map of the sublevels does not depend on the continuation chain
system, up to chain homotopy**: two continuation chain systems `T` and `T'` along `φ`, joined by a
parametrized chain system `η` on the constant homotopy at `φ`, give chain homotopic maps. -/
def dgMorseSuperlevelComplexTwistedUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T' hN hφ 𝓕)
      (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) :=
  -- The twisted maps unfold to their defining composites
  -- (`dgMorseSuperlevelComplexTwistedUmkehrHom_def`, proved by `rfl`), so the homotopy
  -- between the untwisted maps composed on both sides is a homotopy between them.
  ((hX₀.dgMorseSuperlevelComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm hφ η (L₁.tensor.obj 𝓕)).compRight _).compLeft _

include η in
/-- **The twisted relative Umkehr map of the sublevels on homology does not depend on the
continuation chain system**: two continuation chain systems along `φ`, joined by a parametrized
chain system on the constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseSuperlevelComplexTwistedUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R)
    (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T' hN hφ 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθφ hθ g hg H Tm T hN hφ 𝓕) k :=
  (hX₀.dgMorseSuperlevelComplexTwistedUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm hN hφ η 𝓕).homologyMap_eq k

end Homotopy

end Relative

/-! ### The twisted Umkehr maps of pairs along the identity -/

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
  (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁) {a : ℝ}

/-- **The twisted Umkehr map of the superlevels along the identity is a
quasi-isomorphism**, for a continuation chain system `T` on the continuation spaces along the
identity of `M` whose diagonal chains at the critical points above `a` have unit
augmentation. -/
theorem quasiIso_dgMorseStrictSublevelComplexTwistedUmkehrHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, a < f p →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseStrictSublevelComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T hN (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have := h.quasiIso_dgMorseStrictSublevelComplexUmkehrHom_id hf hc₀ hc₁ hdense₀
    hdense₁ hθ T hθ₀ g hg H Tm hT (L₁.tensor.obj 𝓕)
  rw [dgMorseStrictSublevelComplexTwistedUmkehrHom_def (hθφ := hθ) (hφ := mapsTo_id _)]
  -- The other factors are isomorphisms. The middle objects agree only up to unfolding the
  -- coefficient functors, so the factors are matched by `exact`, and instance search finds neither
  -- the quasi-isomorphism nor that the image of the isomorphism of coefficients is an isomorphism.
  -- So the instance argument of `Functor.map_isIso` for the shift is supplied with `@`, and the
  -- tensor isomorphism is shown invertible by `Iso.isIso_hom`.
  exact HomologicalComplex.quasiIso_comp_comp_of_isIso _ inferInstance _ this _
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      (IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_hom _)))

/-- **The twisted relative Umkehr map of the sublevels along the identity is a
quasi-isomorphism**, for a continuation chain system `T` on the continuation spaces along the
identity of `M` whose diagonal chains at the critical points at or below `a` have unit
augmentation. -/
theorem quasiIso_dgMorseSuperlevelComplexTwistedUmkehrHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, f p ≤ a →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseSuperlevelComplexTwistedUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T hN (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have := h.quasiIso_dgMorseSuperlevelComplexUmkehrHom_id hf hc₀ hc₁ hdense₀
    hdense₁ hθ T hθ₀ g hg H Tm hT (L₁.tensor.obj 𝓕)
  rw [dgMorseSuperlevelComplexTwistedUmkehrHom_def (hθφ := hθ) (hφ := mapsTo_id _)]
  -- The other factors are isomorphisms. The middle objects agree only up to unfolding the
  -- coefficient functors, so the factors are matched by `exact`, and instance search finds neither
  -- the quasi-isomorphism nor that the image of the isomorphism of coefficients is an isomorphism.
  -- So the instance argument of `Functor.map_isIso` for the shift is supplied with `@`, and the
  -- tensor isomorphism is shown invertible by `Iso.isIso_hom`.
  exact HomologicalComplex.quasiIso_comp_comp_of_isIso _ inferInstance _ this _
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      (IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_hom _)))

end IsMorseSmale

/-! ### The Umkehr maps of pairs twisted by the orientation local systems -/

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-- **The Umkehr map of the superlevels twisted by the orientation local systems** `o_M` and
`o_{M'}`. Neither manifold is assumed orientable. This is
`dgMorseStrictSublevelComplexTwistedUmkehrHom` for `L₀ = o_M`, `L₁ = o_{M'}` and
`N = o_M ⊗ g^* o_{M'}`, so the results about that map apply to it.

The local systems are read through the collapse maps `θ₀` and `θ`, as in
`dgMorseComplexOrientationUmkehrHom`: the twists are by the pullbacks `θ₀^* o_M` and `θ^* o_{M'}`.
These are the orientation local systems `o_M` and `o_{M'}` when `θ₀` and `θ` are homotopic to the
identity, and then, for regular values, this map is the chain-level form of
`φ_! : H_k({f₁ ≥ b}; 𝓕) → H_{k + n - n'}({f₀ ≥ a}; g^* 𝓕 ⊗ o_M ⊗ g^* o_{M'})`. For other collapse
maps, for instance constant ones, the twists may be trivial. -/
abbrev dgMorseStrictSublevelComplexOrientationUmkehrHom (𝓕 : DGLocalSystem M' y₀ R) :=
  hX₀.dgMorseStrictSublevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T (L₀ := RankOneLocalSystem.orientation R hd x₀)
    (N := RankOneLocalSystem.orientation R hd x₀ *
      RankOneLocalSystem.pullback g hg (RankOneLocalSystem.orientation R hd' y₀))
    (L₁ := RankOneLocalSystem.orientation R hd' y₀)
    (by rw [mul_right_comm, RankOneLocalSystem.orientation_mul_self, one_mul]) hφ 𝓕

/-- **The relative Umkehr map of the sublevels twisted by the orientation local systems** `o_M` and
`o_{M'}`, for `W = {f₀ ≤ a}` and `W' = {f₁ ≤ b}`. Neither manifold is assumed orientable. This is
`dgMorseSuperlevelComplexTwistedUmkehrHom` for `L₀ = o_M`, `L₁ = o_{M'}` and
`N = o_M ⊗ g^* o_{M'}`, so the results about that map apply to it.

The local systems are read through the collapse maps `θ₀` and `θ`, as in
`dgMorseComplexOrientationUmkehrHom`: the twists are by the pullbacks `θ₀^* o_M` and `θ^* o_{M'}`.
These are the orientation local systems `o_M` and `o_{M'}` when `θ₀` and `θ` are homotopic to the
identity, and then, for regular values, this map is the chain-level form of
`φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕 ⊗ o_M ⊗ g^* o_{M'})`. For other collapse
maps, for instance constant ones, the twists may be trivial. -/
abbrev dgMorseSuperlevelComplexOrientationUmkehrHom (𝓕 : DGLocalSystem M' y₀ R) :=
  hX₀.dgMorseSuperlevelComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T (L₀ := RankOneLocalSystem.orientation R hd x₀)
    (N := RankOneLocalSystem.orientation R hd x₀ *
      RankOneLocalSystem.pullback g hg (RankOneLocalSystem.orientation R hd' y₀))
    (L₁ := RankOneLocalSystem.orientation R hd' y₀)
    (by rw [mul_right_comm, RankOneLocalSystem.orientation_mul_self, one_mul]) hφ 𝓕

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
