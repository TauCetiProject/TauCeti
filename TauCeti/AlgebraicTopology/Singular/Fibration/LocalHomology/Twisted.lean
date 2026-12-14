/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients

/-!
# Local homology of a Serre fibration along a fibre, with local coefficients

Let `p : E → B` be a Serre fibration over a `T₁` space `B`, and `b` a point of `B` in the source
of an open partial homeomorphism `e : B → V` to a real normed space of finite dimension `r`, such
as a chart of a topological manifold modelled on `V`. Let `L` be a local coefficient system on the
base. This file computes the local homology `Hₖ(E, E ∖ F; p*L)` of `E` along the fibre
`F = p⁻¹(b)`, with coefficients in the pulled-back system `p*L`:

* it is the local homology with constant coefficients in the fibre `L_b` of `L` over `b`,
  `Hₖ(E, E ∖ F; p*L) ≅ Hₖ(E, E ∖ F; L_b)`
  (`TauCeti.TopCat.twistedHomologyComplFiberConstantIso`);
* hence `Hₙ₊ᵣ(E, E ∖ F; p*L) ≅ Hₙ(F; L_b)` (`TauCeti.TopCat.twistedHomologyComplFiberIso`), and
  `Hₘ(E, E ∖ F; p*L) = 0` for `m < r` (`TauCeti.TopCat.isZero_twistedHomology_complFiber`);
* for the identity of `B`, the twisted local homology of `B` at `b` in the top degree is the fibre
  of `L`, `H_r(B, B ∖ {b}; L) ≅ L_b` (`TauCeti.TopCat.twistedHomologyComplSingletonIso`).

Composing with the map of pairs `(E, ∅) → (E, E ∖ F)` gives a map
`Hₙ₊ᵣ(E; p*L) → Hₙ(F; L_b)`; this file does not define the composite. For `L` the orientation
local system `or_B` of a manifold base, it is the twisted form of the shriek map of the inclusion
of the point `b`. This form is needed when `B` is not orientable, since `B` then has a fundamental
class only in `H_r(B; or_B)`.

These identifications are natural in maps of fibrations. For a second map `p' : E' ⟶ B` and a map
`f : E ⟶ E'` over `B`, the map `Hₘ(E, E ∖ F; p*L) → Hₘ(E', E' ∖ F'; p'*L)` induced by `f`
(`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap`) becomes the map induced by `f` with
constant coefficients `L_b` (`TauCeti.TopCat.twistedHomologyComplFiberConstantIso_hom_naturality`),
and, for Serre fibrations, the map induced on the homology of the fibres by the restriction
`F ⟶ F'` of `f` (`TauCeti.TopCat.twistedHomologyComplFiberIso_hom_naturality`). So the twisted
shriek maps commute with `f` (the source's Proposition 2.12 with local coefficients), and `f_* α`
lives over the fundamental class exactly when `f` does not kill the twisted shriek image of `α`
(the step of the source's Corollary 2.13 that passes from the fibre to the total space).

## The computation

Choose a ball of positive radius `ε` about `e b` inside the target of `e`, and let `U` be its
preimage in the source of `e` (`OpenPartialHomeomorph.chartBall`). Excision with local coefficients
(`TopPair.isIso_twistedHomologyMap_excisionMap_of_isClosed_subset`) identifies `Hₖ(E, E ∖ F; p*L)`
with the local homology of the open set `p⁻¹(U)` along `F`, with coefficients in the restriction of
`p*L`. That restriction is the pullback of `L` along the restriction of `p` to `p⁻¹(U)`, a map into
`U`, and straight lines to `e b` in the chart contract every map into `U` onto the constant map at
`b` (`OpenPartialHomeomorph.chartBallHomotopy`). So the restricted system is constant, with fibre
`L_b` (`TauCeti.TopCat.chartBallPullbackIsoConstant`, an instance of
`TauCeti.LocalCoefficientSystem.pullbackIsoConstantOfHomotopy`): at a point `z` the
identification is transport by `L` along the path from `p z` to `b` traced by that homotopy.
Twisted homology with constant coefficients is ordinary homology
(`TopPair.twistedHomologyConstantIso`), and excision for ordinary homology returns to
`Hₖ(E, E ∖ F; L_b)`. The untwisted local homology along the fibre is
then `TauCeti.TopCat.singularHomologyComplFiberIso`.

## Main definitions

* `TauCeti.TopCat.chartBallPullbackIsoConstant`: over the part of `E` above a chart ball about
  `b`, the pullback of `L` is the constant system with fibre `L_b`.
* `TauCeti.TopCat.twistedHomologyComplFiberConstantIso`:
  `Hₖ(E, E ∖ p⁻¹(b); p*L) ≅ Hₖ(E, E ∖ p⁻¹(b); L_b)`.
* `TauCeti.TopCat.twistedHomologyComplFiberIso`: `Hₙ₊ᵣ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)`.
* `TauCeti.TopCat.twistedHomologyComplSingletonIso`: `H_r(B, B ∖ {b}; L) ≅ L_b`.

## Main results

* `TauCeti.TopCat.isZero_twistedHomology_complFiber`: `Hₘ(E, E ∖ p⁻¹(b); p*L) = 0` for `m < r`.
* `TauCeti.TopCat.twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom`:
  the defining square of the comparison after excision.
* `TauCeti.TopCat.twistedHomologyπ_comp_twistedHomologyComplFiberIso_hom_ne_zero_iff`: a class of
  `Hₙ₊ᵣ(E; p*L)` is detected by the twisted shriek map exactly when its localization along the
  fibre is nonzero, independently of the chart.
* `TauCeti.TopCat.twistedHomologyComplFiberIso_hom_constant`: for a constant system the
  isomorphism is the untwisted `TauCeti.TopCat.singularHomologyComplFiberIso`.
* `LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyComplFiberIso_hom_ne_zero`:
  a class of `Hₙ₊ᵣ(E; p*L)` lives over the fundamental class at `b`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly when its image under the
  twisted shriek map is nonzero.
* `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass.finrank_le`: such a class has degree at
  least the dimension of the base.
* `TauCeti.TopCat.twistedHomologyComplFiberConstantIso_hom_naturality`,
  `TauCeti.TopCat.twistedHomologyComplFiberIso_hom_naturality`: the two identifications are natural
  in maps over `B`.
* `homologyMap_comp_fiberLocalization_comp_twistedHomologyComplFiberIso_hom`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the twisted shriek map of the inclusion of `b` commutes with
  maps of fibrations over `B`.
* `livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the image of a class under a map of fibrations lives over the
  fundamental class exactly when the restriction of the map to the fibres does not kill its
  twisted shriek image.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and the orientation local system of a manifold).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.6, Lemma 2.9,
  Proposition 2.12 and Corollary 2.13.
-/

public section

noncomputable section

open CategoryTheory Metric Module Set TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti.TopCat

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {E B : _root_.TopCat.{u}}
  {p : E ⟶ B} {R : Type*} [Ring R] (L : LocalCoefficientSystem.{_, u, u} R B)
  (e : OpenPartialHomeomorph B V) {b : B} (hb : b ∈ e.source) {ε : ℝ}
  (hε : ball (e b) ε ⊆ e.target)

omit [NormedSpace ℝ V] in
/-- The part of `E` over the chart ball `OpenPartialHomeomorph.chartBall e b ε` is sent by `p` into
that chart ball. -/
lemma comp_excisionMap_fst_mem_chartBall
    (z : (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ).fst) :
    p.hom.comp (TopPair.Hom.fst
      (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)).hom z ∈
        e.chartBall b ε := by
  -- The codomain of the excision inclusion is only definitionally `E`, so the composite is
  -- evaluated by `change` before rewriting with the evaluation lemma of the inclusion.
  change p (TopPair.Hom.fst
    (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ) z) ∈ _
  rw [TopPair.excisionMap_fst_apply]
  exact z.property

/-- **The pullback of a local coefficient system over a chart ball is constant.** Over the part
`p⁻¹(U)` of `E` above the chart ball `U = OpenPartialHomeomorph.chartBall e b ε`, the restriction
of the pulled-back system `p*L` is the constant system with fibre `L_b`. At a point `z` the
comparison is transport by `L` along the path from `p z` to `b` traced by the straight-line
contraction `OpenPartialHomeomorph.chartBallHomotopy` of the chart ball. -/
def chartBallPullbackIsoConstant :
    (pullback (TopPair.Hom.fst
        (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)).hom).obj
        ((pullback p.hom).obj L) ≅
      (constantFunctor (R := R)
        (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ).fst).obj
        (L.obj (FundamentalGroupoid.mk b)) :=
  ((pullbackCompIso _ p.hom).app L).symm ≪≫
    pullbackIsoConstantOfHomotopy (e.chartBallHomotopy hb hε
      (g := p.hom.comp (TopPair.Hom.fst
        (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)).hom)
      (comp_excisionMap_fst_mem_chartBall e)) L

/-- At a point `z` over the chart ball, `TauCeti.TopCat.chartBallPullbackIsoConstant` is transport
by `L` along the path from `p z` to `b` traced by the straight-line contraction of the chart
ball. -/
@[simp]
lemma chartBallPullbackIsoConstant_hom_app
    (z : FundamentalGroupoid
      (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ).fst) :
    (chartBallPullbackIsoConstant L e hb hε).hom.app z =
      L.map ⟦(e.chartBallHomotopy hb hε
        (g := p.hom.comp (TopPair.Hom.fst
          (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)).hom)
        (comp_excisionMap_fst_mem_chartBall e)).evalAt z.as⟧ := by
  -- The component of `pullbackCompIso` is an identity between objects which are only
  -- definitionally equal, so the composite is split by `rfl` rather than by rewriting
  -- `Iso.trans_hom`, and the unit law is applied by `exact`.
  calc _ = ((pullbackCompIso _ p.hom).inv.app L).app z ≫
        (pullbackIsoConstantOfHomotopy (e.chartBallHomotopy hb hε
          (comp_excisionMap_fst_mem_chartBall e)) L).hom.app z := rfl
    _ = _ := by
      refine (congrArg (· ≫ _) (pullbackCompIso_inv_app_app _ _ L z)).trans ?_
      exact (Category.id_comp _).trans (pullbackIsoConstantOfHomotopy_hom_app _ L z)

variable [T1Space B]

omit [NormedSpace ℝ V] in
include hb in
/-- Excision with local coefficients onto the part of `E` over `e.chartBall b ε` is an
isomorphism on homology, for every local coefficient system `K` on `E`: the twisted analogue of
`TauCeti.TopCat.isIso_singularHomologyMap_excisionMap_preimage` for the chart ball. -/
lemma isIso_twistedHomologyMap_excisionMap_chartBall (hε₀ : 0 < ε)
    (K : LocalCoefficientSystem.{_, u, u} R E) (m : ℕ) :
    IsIso (TopPair.twistedHomologyMap
      (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ) K m) :=
  TopPair.isIso_twistedHomologyMap_excisionMap_of_isClosed_subset K
    ((e.isOpen_chartBall b ε).preimage p.hom.continuous)
    (isClosed_singleton.preimage p.hom.continuous)
    (preimage_mono (singleton_subset_iff.2 (e.mem_chartBall_self hb hε₀))) m

/-- **Local homology along a fibre with pulled-back coefficients is local homology with constant
coefficients.** Let `p : E ⟶ B` be a continuous map to a `T₁` space, `L` a local coefficient
system on `B`, and `b` a point in the source of an open partial homeomorphism `e : B → V` to a
real normed space. Then `Hₘ(E, E ∖ p⁻¹(b); p*L) ≅ Hₘ(E, E ∖ p⁻¹(b); L_b)`, where `L_b` is the
fibre of `L` over `b`.

The isomorphism is constructed from a ball about `e b` inside the target of `e`: it is excision
onto the part of `E` over `OpenPartialHomeomorph.chartBall e b ε`, followed by the identification
`TauCeti.TopCat.chartBallPullbackIsoConstant` of the coefficients there with the constant system
at `L_b`, the comparison of twisted homology with constant coefficients with ordinary homology, and
excision back to `E`
(`TauCeti.TopCat.twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom`).
No fibration hypothesis is needed. -/
def twistedHomologyComplFiberConstantIso (hε₀ : 0 < ε) (m : ℕ) :
    -- The universe of the coefficient modules is given explicitly: elaborating the twisted side
    -- first leaves it as `max u ?w`, for which instance search on `ModuleCat` does not terminate.
    (TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomology.{_, _, u} ((pullback p.hom).obj L) m ≅
      (TopPair.ofSubset (p ⁻¹' {b})ᶜ).singularHomology (L.obj (FundamentalGroupoid.mk b)) m :=
  haveI := isIso_twistedHomologyMap_excisionMap_chartBall (p := p) e hb hε₀
    ((pullback p.hom).obj L) m
  haveI := isIso_singularHomologyMap_excisionMap_preimage (p := p)
    (L.obj (FundamentalGroupoid.mk b)) (e.isOpen_chartBall b ε) isClosed_singleton
    (singleton_subset_iff.2 (e.mem_chartBall_self hb hε₀)) m
  (asIso (TopPair.twistedHomologyMap
      (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
      ((pullback p.hom).obj L) m)).symm ≪≫
    asIso (TopPair.twistedHomologyCoefficientMap
      (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
      (chartBallPullbackIsoConstant L e hb hε).hom m) ≪≫
    (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ).twistedHomologyConstantIso
      _ m ≪≫
    asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ) _ m)

/-- The defining square of `TauCeti.TopCat.twistedHomologyComplFiberConstantIso`: after excision
onto the part of `E` over `OpenPartialHomeomorph.chartBall e b ε`, it is the change of
coefficients along `TauCeti.TopCat.chartBallPullbackIsoConstant`, followed by the comparison of
twisted homology with constant coefficients with ordinary homology and by excision for ordinary
homology. -/
@[reassoc]
lemma twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom
    (hε₀ : 0 < ε) (m : ℕ) :
    TopPair.twistedHomologyMap
        (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
        ((pullback p.hom).obj L) m ≫
        (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m).hom =
      TopPair.twistedHomologyCoefficientMap
          (TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
          (chartBallPullbackIsoConstant L e hb hε).hom m ≫
        ((TopPair.interPair (X := E) (p ⁻¹' e.chartBall b ε)
          (p ⁻¹' {b})ᶜ).twistedHomologyConstantIso _ m).hom ≫
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
          (L.obj (FundamentalGroupoid.mk b)) m := by
  simp [twistedHomologyComplFiberConstantIso]

/-- For a constant system `M` on `B`, the comparison
`TauCeti.TopCat.twistedHomologyComplFiberConstantIso` is the change of coefficients along
`p*M ≅ M` followed by the comparison of twisted homology with constant coefficients with ordinary
homology. -/
lemma twistedHomologyComplFiberConstantIso_hom_constant (M : ModuleCat.{u} R) (hε₀ : 0 < ε)
    (m : ℕ) :
    (twistedHomologyComplFiberConstantIso ((constantFunctor B).obj M) e hb hε hε₀ m).hom =
      (TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyCoefficientMap
          (pullbackConstantIso p.hom M).hom m ≫
        ((TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyConstantIso M m).hom := by
  have := isIso_twistedHomologyMap_excisionMap_chartBall (p := p) e hb hε₀
    ((pullback p.hom).obj ((constantFunctor B).obj M)) m
  refine (cancel_epi (TopPair.twistedHomologyMap
      (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ)
      ((pullback p.hom).obj ((constantFunctor B).obj M)) m)).1 ?_
  -- The ambient space of `(E, E ∖ p⁻¹(b))` is `E` only up to unfolding `TopPair.ofSubset`, so the
  -- naturality squares along the excision inclusion are applied with `erw`.
  rw [twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom]
  erw [TopPair.twistedHomologyMap_naturality_assoc]
  erw [TopPair.twistedHomologyConstantIso_hom_pair_naturality M
    (TopPair.excisionMap (X := E) (p ⁻¹' e.chartBall b ε) (p ⁻¹' {b})ᶜ) m]
  erw [← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  congr 2
  -- Both coefficient maps are the identity of `M` at every point: transport in a constant system
  -- is trivial, and pulling back a constant system is the identity.
  refine NatTrans.ext (funext fun z ↦ ?_)
  rw [chartBallPullbackIsoConstant_hom_app]
  erw [NatTrans.comp_app, pullback_map_app, pullbackConstantIso_hom_app,
    pullbackConstantIso_hom_app]
  exact (constantFunctor_obj_map B M _).trans (Category.comp_id _).symm

/-! ### Naturality in maps over the base -/

section Naturality

variable {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'}

omit [T1Space B] in
/-- For a map `f : E ⟶ E'` over `B`, the excision onto the part of `E` over a set `U` followed by
the map of pairs `(E, E ∖ p⁻¹(b)) ⟶ (E', E' ∖ p'⁻¹(b))` is the restriction of `f` to the parts
over `U`, followed by the excision onto the part of `E'` over `U`. -/
private lemma excisionMap_comp_fiberComplPairMap {U : Set B}
    (hU : MapsTo f ((f ≫ p') ⁻¹' U) (p' ⁻¹' U))
    (hb : MapsTo f ((f ≫ p') ⁻¹' {b})ᶜ (p' ⁻¹' {b})ᶜ) :
    TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' U) ((f ≫ p') ⁻¹' {b})ᶜ ≫
        fiberComplPairMap (p := ⇑(f ≫ p')) (p' := ⇑p') f rfl b =
      TopPair.interPairMap f hU hb ≫ TopPair.excisionMap (X := E') (p' ⁻¹' U) (p' ⁻¹' {b})ᶜ := by
  rw [fiberComplPairMap_eq_ofSubsetMap f _ b hb, TopPair.interPairMap_comp_excisionMap]

omit [T1Space B] in
/-- The square of `excisionMap_comp_fiberComplPairMap` on ordinary homology, with the map of pairs
written as `TopPair.ofSubsetMap`. -/
private lemma singularHomologyMap_excisionMap_comp_ofSubsetMap (M : ModuleCat.{u} R) {U : Set B}
    (hU : MapsTo f ((f ≫ p') ⁻¹' U) (p' ⁻¹' U))
    (hb : MapsTo f ((f ≫ p') ⁻¹' {b})ᶜ (p' ⁻¹' {b})ᶜ) (m : ℕ) :
    TopPair.singularHomologyMap
          (TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' U) ((f ≫ p') ⁻¹' {b})ᶜ) M m ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap f hb) M m =
      TopPair.singularHomologyMap (TopPair.interPairMap f hU hb) M m ≫
        TopPair.singularHomologyMap (TopPair.excisionMap (X := E') (p' ⁻¹' U) (p' ⁻¹' {b})ᶜ) M
          m := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.interPairMap_comp_excisionMap,
    TopPair.singularHomologyMap_comp]

omit [T1Space B] in
/-- On the part of `E` over the chart ball, the coefficient comparison for `f ≫ p'` is the change
of coefficients along `f` followed by the coefficient comparison for `p'` pulled back along the
restriction `TopPair.interPairMap f hU hB` of `f`: both are transport by `L` along the
straight-line contraction to `b`, which for `f ≫ p'` traces the same path from `p' (f z)`. -/
private lemma pullbackMap_comp_chartBallPullbackIsoConstant_interPairMap
    (hU : MapsTo f ((f ≫ p') ⁻¹' e.chartBall b ε) (p' ⁻¹' e.chartBall b ε))
    (hB : MapsTo f ((f ≫ p') ⁻¹' {b})ᶜ (p' ⁻¹' {b})ᶜ) :
    (pullback (TopPair.Hom.fst
        (TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' e.chartBall b ε) ((f ≫ p') ⁻¹' {b})ᶜ)).hom).map
        (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) (rfl : f ≫ p' = f ≫ p')) ≪≫
          (pullbackCompIso (TopPair.Hom.fst
            (fiberComplPairMap (p := ⇑(f ≫ p')) (p' := ⇑p') f rfl b)).hom p'.hom).app L).hom ≫
      ((TopPair.fstPullbackCompIso
          (TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' e.chartBall b ε) ((f ≫ p') ⁻¹' {b})ᶜ)
          (fiberComplPairMap (p := ⇑(f ≫ p')) (p' := ⇑p') f rfl b) ((pullback p'.hom).obj L)).inv ≫
        eqToHom (congrArg (fun h ↦ (pullback (TopPair.Hom.fst h).hom).obj ((pullback p'.hom).obj L))
          (excisionMap_comp_fiberComplPairMap hU hB))) ≫
      (TopPair.fstPullbackCompIso (TopPair.interPairMap f hU hB)
          (TopPair.excisionMap (X := E') (p' ⁻¹' e.chartBall b ε) (p' ⁻¹' {b})ᶜ)
          ((pullback p'.hom).obj L)).hom ≫
      (pullback (TopPair.Hom.fst (TopPair.interPairMap f hU hB)).hom).map
          (chartBallPullbackIsoConstant (p := p') L e hb hε).hom ≫
      (pullbackConstantIso (TopPair.Hom.fst (TopPair.interPairMap f hU hB)).hom
          (L.obj (FundamentalGroupoid.mk b))).hom =
    (chartBallPullbackIsoConstant (p := f ≫ p') L e hb hε).hom := by
  refine NatTrans.ext (funext fun z ↦ ?_)
  -- The components are stated on the ambient space of the excised pair, which is the fibre of the
  -- composite natural transformations only after unfolding `TopPair.interPair`, so `erw` is needed.
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app]
  simp only [eqToIso.hom, eqToHom_app, Iso.app_hom, pullback_map_app,
    chartBallPullbackIsoConstant_hom_app, pullbackConstantIso_hom_app, Category.assoc]
  -- The comparisons of iterated pullbacks are stated for the ambient maps `TopPair.Hom.fst` of
  -- composite pair maps, which match the goal only after unfolding `TopPair.Hom.fst_comp`.
  erw [pullbackCompIso_hom_app_app, TopPair.fstPullbackCompIso_inv_app,
    TopPair.fstPullbackCompIso_hom_app, Category.comp_id, Category.id_comp, Category.id_comp,
    Category.comp_id]
  -- The remaining transport `eqToHom` is between definitionally equal fibres of `L`, and the two
  -- paths agree since `p' ∘ f = p`.
  erw [Category.id_comp]
  have hx := (congrArg p' (TopPair.interPairMap_fst_apply f hU hB z.as)).symm
  refine (congrArg (· ≫ _) (eqToHom_map L (congrArg FundamentalGroupoid.mk hx)).symm).trans
    ((L.map_comp _ _).symm.trans (congrArg L.map ?_))
  refine Path.Homotopic.Quotient.eqToHom_comp_mk_eq_mk_of_forall_apply_eq hx _ _ fun t ↦ ?_
  -- Both paths are the straight line in the chart from `p' (f x) = p x` to `e b`; the evaluation
  -- lemmas are stated for homotopies of bundled maps, which the trace unfolds to.
  erw [ContinuousMap.Homotopy.evalAt_apply, ContinuousMap.Homotopy.evalAt_apply,
    OpenPartialHomeomorph.chartBallHomotopy_apply, OpenPartialHomeomorph.chartBallHomotopy_apply]
  exact congrArg (fun y ↦ e.symm (e b + (1 - (t : ℝ)) • (e y - e b))) hx.symm

/-- **Local homology along a fibre with pulled-back coefficients is natural in maps over the
base.** Let `p : E ⟶ B` and `p' : E' ⟶ B` be continuous maps to a `T₁` space, `L` a local
coefficient system on `B`, `e` a chart at `b`, and `f : E ⟶ E'` a map over `B`. Under the
isomorphisms `Hₘ(E, E ∖ p⁻¹(b); p*L) ≅ Hₘ(E, E ∖ p⁻¹(b); L_b)` of
`TauCeti.TopCat.twistedHomologyComplFiberConstantIso`, built from the same ball about `e b`, the
map `TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` induced by `f` is the map
induced by `f` on homology with coefficients in `L_b`. -/
theorem twistedHomologyComplFiberConstantIso_hom_naturality (hε₀ : 0 < ε) (hf : f ≫ p' = p)
    (m : ℕ) :
    fiberComplTwistedHomologyMap L hf b m ≫
        (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m).hom =
      (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap f (f.mapsTo_preimage_of_comp_eq hf {b}ᶜ))
          (L.obj (FundamentalGroupoid.mk b)) m := by
  subst hf
  have hU : MapsTo f ((f ≫ p') ⁻¹' e.chartBall b ε) (p' ⁻¹' e.chartBall b ε) := fun _ hx ↦ hx
  have hB : MapsTo f ((f ≫ p') ⁻¹' {b})ᶜ (p' ⁻¹' {b})ᶜ := fun _ hx ↦ hx
  -- After excision onto the parts of `E` and `E'` over the chart ball, `f` restricts to a map
  -- `g` of the excised pairs. The coefficient systems here are typed on the ambient spaces of the
  -- pairs only up to unfolding: `rw` with these squares does not find their left-hand sides, and
  -- `simp only` makes no progress since the goal is type-correct only after that unfolding. The
  -- squares are instead composed as terms, `whisker_eq` placing each one in the composite.
  have := isIso_twistedHomologyMap_excisionMap_chartBall (p := f ≫ p') e hb hε₀
    ((pullback (f ≫ p').hom).obj L) m
  refine (cancel_epi (TopPair.twistedHomologyMap
      (TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' e.chartBall b ε) ((f ≫ p') ⁻¹' {b})ᶜ)
      ((pullback (f ≫ p').hom).obj L) m)).1 ?_
  rw [twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom_assoc,
    fiberComplTwistedHomologyMap_def_assoc]
  -- The naturality square is stated for the pullback along `TopPair.Hom.fst` of the excision,
  -- which the coefficient change of `fiberComplTwistedHomologyMap` matches only after unfolding
  -- `TopPair.interPair`, so `erw` is needed.
  erw [TopPair.twistedHomologyMap_naturality_assoc]
  dsimp only [Functor.comp_obj]
  have h₁ := TopPair.twistedHomologyMap_comp_of_comp_eq_assoc
    (TopPair.excisionMap (X := E) ((f ≫ p') ⁻¹' e.chartBall b ε) ((f ≫ p') ⁻¹' {b})ᶜ)
    (fiberComplPairMap (p := ⇑(f ≫ p')) (p' := ⇑p') f rfl b) ((pullback p'.hom).obj L)
    (excisionMap_comp_fiberComplPairMap hU hB) m
    (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m).hom
  dsimp only [Functor.comp_obj] at h₁
  -- Pass `f` through the excision of `E`, then through the defining square of the comparison for
  -- `p'`: the coefficient comparison on the part of `E'` over the ball, and the comparison of
  -- constant coefficients with ordinary homology.
  refine (whisker_eq _ h₁).trans ?_
  refine (whisker_eq _ (whisker_eq _ (TopPair.twistedHomologyMap_comp_assoc
    (TopPair.interPairMap f hU hB)
    (TopPair.excisionMap (X := E') (p' ⁻¹' e.chartBall b ε) (p' ⁻¹' {b})ᶜ)
    ((pullback p'.hom).obj L) m _))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (twistedHomologyMap_excisionMap_comp_twistedHomologyComplFiberConstantIso_hom (p := p') L e hb
      hε hε₀ m))))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _
    (TopPair.twistedHomologyMap_naturality_assoc (TopPair.interPairMap f hU hB) _
      (chartBallPullbackIsoConstant (p := p') L e hb hε).hom m _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (TopPair.twistedHomologyConstantIso_hom_pair_naturality_assoc (L.obj (FundamentalGroupoid.mk b))
      (TopPair.interPairMap f hU hB) m _))))).trans ?_
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _
    (singularHomologyMap_excisionMap_comp_ofSubsetMap _ hU hB m))).symm
  -- What remains compares two changes of coefficients on the part of `E` over the ball. Both are
  -- transport along the straight-line contraction to `b`, since `p' ∘ f = p`.
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _
    (TopPair.twistedHomologyCoefficientMap_comp_assoc _ _ _ _ _ _).symm))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (TopPair.twistedHomologyCoefficientMap_comp_assoc _ _ _ _ _ _).symm)).trans ?_
  refine (whisker_eq _
    (TopPair.twistedHomologyCoefficientMap_comp_assoc _ _ _ _ _ _).symm).trans ?_
  refine (TopPair.twistedHomologyCoefficientMap_comp_assoc _ _ _ _ _ _).symm.trans ?_
  congr 2
  exact pullbackMap_comp_chartBallPullbackIsoConstant_interPairMap L e hb hε hU hB

end Naturality

variable [FiniteDimensional ℝ V]

/-- **The homology of a Serre fibration with pulled-back coefficients, modulo the complement of a
fibre, is the shifted homology of the fibre.** Let `p : E ⟶ B` be a Serre fibration over a `T₁`
space, `L` a local coefficient system on `B`, and `b` a point in the source of an open partial
homeomorphism `e : B → V` to a real normed space of finite dimension `r`, such as the chart
`chartAt V b` of a topological manifold modelled on `V`. Then
`Hₘ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)` for `m = n + r`, where `L_b` is the fibre of `L` over
`b`.

It is `TauCeti.TopCat.twistedHomologyComplFiberConstantIso` followed by
`TauCeti.TopCat.singularHomologyComplFiberIso` with coefficients in `L_b`, both built from the same
ball about `e b`. -/
def twistedHomologyComplFiberIso (hε₀ : 0 < ε) (hp : serreFibrations p) (n m : ℕ)
    (h : n + finrank ℝ V = m) :
    -- The universe of the coefficient modules is explicit, as for
    -- `TauCeti.TopCat.twistedHomologyComplFiberConstantIso`.
    (TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomology.{_, _, u} ((pullback p.hom).obj L) m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :=
  twistedHomologyComplFiberConstantIso L e hb hε hε₀ m ≪≫
    singularHomologyComplFiberIso _ e hb hε hε₀ hp n m h

/-- `TauCeti.TopCat.twistedHomologyComplFiberIso` is the comparison with constant coefficients
`TauCeti.TopCat.twistedHomologyComplFiberConstantIso`, followed by the untwisted
`TauCeti.TopCat.singularHomologyComplFiberIso`. -/
lemma twistedHomologyComplFiberIso_hom (hε₀ : 0 < ε) (hp : serreFibrations p) (n m : ℕ)
    (h : n + finrank ℝ V = m) :
    (twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom =
      (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m).hom ≫
        (singularHomologyComplFiberIso _ e hb hε hε₀ hp n m h).hom :=
  (rfl)

include hb in
/-- **The homology of a Serre fibration with pulled-back coefficients, modulo the complement of a
fibre, vanishes below the dimension.** Let `p : E ⟶ B` be a Serre fibration over a `T₁` space, `L`
a local coefficient system on `B`, and `b` a point in the source of an open partial homeomorphism
`e : B → V` to a finite-dimensional real normed space. Then `Hₘ(E, E ∖ p⁻¹(b); p*L) = 0` for every
`m < dim V`. -/
theorem isZero_twistedHomology_complFiber (hp : serreFibrations p) {m : ℕ}
    (hm : m < finrank ℝ V) :
    Limits.IsZero
      ((TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomology.{_, _, u} ((pullback p.hom).obj L) m) := by
  obtain ⟨ε, hε₀, hε⟩ := Metric.isOpen_iff.1 e.open_target (e b) (e.map_source hb)
  exact (isZero_singularHomology_complFiber _ e hb hp hm).of_iso
    (twistedHomologyComplFiberConstantIso L e hb hε hε₀ m)

/-- A class `α ∈ Hₘ(E; p*L)` is detected by the shriek map
`Hₘ(E; p*L) → Hₘ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)` of the inclusion of `b`, for
`m = n + dim V`, exactly when its localization along the fibre is nonzero. In particular whether
it is detected does not depend on the chart. -/
theorem twistedHomologyπ_comp_twistedHomologyComplFiberIso_hom_ne_zero_iff (hε₀ : 0 < ε)
    (hp : serreFibrations p) (n m : ℕ) (h : n + finrank ℝ V = m)
    (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyπ _ m ≫
        (twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom).hom α ≠ 0 ↔
      ((TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyπ _ m).hom α ≠ 0 :=
  not_congr (twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).toLinearEquiv.map_eq_zero_iff

/-- For a constant system `M` on `B`, the isomorphism
`TauCeti.TopCat.twistedHomologyComplFiberIso` is the comparison of twisted homology with constant
coefficients and ordinary homology, followed by the untwisted
`TauCeti.TopCat.singularHomologyComplFiberIso`. -/
lemma twistedHomologyComplFiberIso_hom_constant (M : ModuleCat.{u} R) (hε₀ : 0 < ε)
    (hp : serreFibrations p) (n m : ℕ) (h : n + finrank ℝ V = m) :
    (twistedHomologyComplFiberIso ((constantFunctor B).obj M) e hb hε hε₀ hp n m h).hom =
      (TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyCoefficientMap
          (pullbackConstantIso p.hom M).hom m ≫
        ((TopPair.ofSubset (p ⁻¹' {b})ᶜ).twistedHomologyConstantIso M m).hom ≫
          (singularHomologyComplFiberIso M e hb hε hε₀ hp n m h).hom :=
  -- The coefficient fibre `((constantFunctor B).obj M).obj b` is `M` only by definition, so the
  -- two factors are composed in term mode rather than by rewriting.
  (congrArg (· ≫ _) (twistedHomologyComplFiberConstantIso_hom_constant e hb hε M hε₀ m)).trans
    (Category.assoc _ _ _)

section Naturality

variable {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'}

/-- **The homology of a Serre fibration with pulled-back coefficients, modulo the complement of a
fibre, is natural in maps of fibrations.** Let `p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations
over a `T₁` space, `L` a local coefficient system on `B`, `e` a chart of dimension `r` at `b`, and
`f : E ⟶ E'` a map over `B`. Under the isomorphisms `Hₙ₊ᵣ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)`
of `TauCeti.TopCat.twistedHomologyComplFiberIso`, built from the same ball about `e b`, the map
`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` induced by `f` is the map induced on
the homology of the fibres by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`. -/
theorem twistedHomologyComplFiberIso_hom_naturality (hε₀ : 0 < ε) (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) (n m : ℕ) (h : n + finrank ℝ V = m) :
    fiberComplTwistedHomologyMap L hf b m ≫
        (twistedHomologyComplFiberIso L e hb hε hε₀ hp' n m h).hom =
      (twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b}) := by
  rw [twistedHomologyComplFiberIso_hom, twistedHomologyComplFiberIso_hom, Category.assoc,
    ← singularHomologyComplFiberIso_hom_naturality _ e hb hε hε₀ hp hp' hf n m h,
    reassoc_of% twistedHomologyComplFiberConstantIso_hom_naturality L e hb hε hε₀ hf m]

end Naturality

/-- **Twisted local homology at a point is the fibre of the coefficient system.** Let `L` be a
local coefficient system on a `T₁` space `B`, and `b` a point in the source of an open partial
homeomorphism `e : B → V` to a real normed space of finite dimension `r`, such as a chart of a
topological manifold modelled on `V`. Then `H_r(B, B ∖ {b}; L) ≅ L_b`, where `L_b` is the fibre of
`L` over `b`.

It is the case `p = 𝟙 B` of `TauCeti.TopCat.twistedHomologyComplFiberConstantIso`, after the
identification of `L` with its pullback along the identity, followed by the local homology
`TauCeti.singularHomologyComplSingletonFinrankIso` with coefficients in `L_b`. -/
def twistedHomologyComplSingletonIso (hε₀ : 0 < ε) :
    (TopPair.ofSubset ({b}ᶜ : Set B)).twistedHomology.{_, _, u} L (finrank ℝ V) ≅
      L.obj (FundamentalGroupoid.mk b) :=
  TopPair.twistedHomologyCoefficientIso (P := TopPair.ofSubset ({b}ᶜ : Set B))
      ((LocalCoefficientSystem.pullbackIdIso B).app L).symm (finrank ℝ V) ≪≫
    twistedHomologyComplFiberConstantIso (p := 𝟙 B) L e hb hε hε₀ (finrank ℝ V) ≪≫
    singularHomologyComplSingletonFinrankIso (L.obj (FundamentalGroupoid.mk b)) e hb

/-- `TauCeti.TopCat.twistedHomologyComplSingletonIso` is the change of coefficients from `L` to its
pullback along the identity, followed by `TauCeti.TopCat.twistedHomologyComplFiberConstantIso` for
`p = 𝟙 B` and by `TauCeti.singularHomologyComplSingletonFinrankIso`. -/
lemma twistedHomologyComplSingletonIso_hom (hε₀ : 0 < ε) :
    (twistedHomologyComplSingletonIso L e hb hε hε₀).hom =
      (TopPair.ofSubset ({b}ᶜ : Set B)).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullbackIdIso B).inv.app L) (finrank ℝ V) ≫
        (twistedHomologyComplFiberConstantIso (p := 𝟙 B) L e hb hε hε₀ (finrank ℝ V)).hom ≫
          (singularHomologyComplSingletonFinrankIso (L.obj (FundamentalGroupoid.mk b)) e hb).hom :=
  -- The pairs `{b}ᶜ` and `((𝟙 B) ⁻¹' {b})ᶜ` along the composite are equal only by definition, so
  -- the composite is split in term mode rather than by rewriting with `Iso.trans_hom`.
  congrArg (· ≫ _) (TopPair.twistedHomologyCoefficientIso_hom (P := TopPair.ofSubset ({b}ᶜ : Set B))
    ((LocalCoefficientSystem.pullbackIdIso B).app L).symm (finrank ℝ V))

end TauCeti.TopCat

/-! ### Classes living over the fundamental class -/

namespace TauCeti.LocalCoefficientSystem

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} [T1Space B] {p : E ⟶ B} {R : Type*} [Ring R]
  {L : LocalCoefficientSystem.{_, u, u} R B} (e : OpenPartialHomeomorph B V) {b : B}
  (hb : b ∈ e.source)

/-- **Living over the fundamental class through the twisted shriek map.** For a Serre fibration
`p : E ⟶ B` over a `T₁` space with a chart `e` of dimension `r` at `b`, and a local system `L` on
`B`, a class `α ∈ Hₙ₊ᵣ(E; p*L)` lives over the fundamental class at `b` exactly when its image under
the twisted shriek map `Hₙ₊ᵣ(E; p*L) → Hₙ₊ᵣ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)` of the inclusion
of `b` is nonzero, for any ball about `e b` inside the target of `e`. -/
theorem livesOverFundamentalClass_iff_twistedHomologyComplFiberIso_hom_ne_zero {ε : ℝ}
    (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : TopCat.serreFibrations p) {n m : ℕ}
    (h : n + finrank ℝ V = m) (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α ↔
      (TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom.hom
        ((((pullback p.hom).obj L).fiberLocalization p b m).hom α) ≠ 0 :=
  (livesOverFundamentalClass_iff _ _ _ α).trans
    (TopCat.twistedHomologyπ_comp_twistedHomologyComplFiberIso_hom_ne_zero_iff L e hb hε hε₀ hp n
      m h α).symm

include hb in
/-- **A class living over the fundamental class has degree at least the dimension of the base.**
For a Serre fibration `p : E ⟶ B` over a `T₁` space with a chart of dimension `r` at `b`, and a
local system `L` on `B`, the local homology `Hₖ(E, E ∖ p⁻¹(b); p*L)` vanishes for `k < r`, so no
class of `Hₖ(E; p*L)` of degree below `r` lives over the fundamental class at `b`. -/
theorem LivesOverFundamentalClass.finrank_le
    (hp : TopCat.serreFibrations p) {d : ℕ} {α : ((pullback p.hom).obj L).twistedHomology d}
    (h : ((pullback p.hom).obj L).LivesOverFundamentalClass p b α) : finrank ℝ V ≤ d := by
  by_contra hd
  have := ModuleCat.isZero_iff_subsingleton.1
    (TopCat.isZero_twistedHomology_complFiber L e hb hp (not_le.1 hd))
  exact (livesOverFundamentalClass_iff _ _ _ _).1 h (Subsingleton.elim _ _)

/-! ### Naturality of the twisted shriek map -/

section ShriekNaturality

variable {ε : ℝ} (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) {E' : _root_.TopCat.{u}}
  {p' : E' ⟶ B} (hp : TopCat.serreFibrations p) (hp' : TopCat.serreFibrations p') {f : E ⟶ E'}
  (hf : f ≫ p' = p) {n m : ℕ} (h : n + finrank ℝ V = m)

/-- **Naturality of the twisted shriek map of a point** (the source's Proposition 2.12, with local
coefficients). Let `p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations over a `T₁` space, with a
chart `e` of dimension `r` at `b`, let `L` be a local system on `B`, and let `f : E ⟶ E'` be a map
over `B`. The twisted shriek map `j_! : Hₙ₊ᵣ(E; p*L) → Hₙ(p⁻¹(b); L_b)` of the inclusion of `b` is
the localization at the fibre followed by `TauCeti.TopCat.twistedHomologyComplFiberIso`. It
commutes with `f`: `j_! ∘ f_* = f_* ∘ j_!`, where on the left `f` acts on `Hₙ₊ᵣ(E; p*L) →
Hₙ₊ᵣ(E'; p'*L)` as a map over `B`, and on the right through its restriction `p⁻¹(b) ⟶ p'⁻¹(b)`. -/
@[reassoc]
theorem homologyMap_comp_fiberLocalization_comp_twistedHomologyComplFiberIso_hom :
    HomologicalComplex.homologyMap (overTwistedChainComplexMap L f hf) m ≫
        ((pullback p'.hom).obj L).fiberLocalization p' b m ≫
          (TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp' n m h).hom =
      ((pullback p.hom).obj L).fiberLocalization p b m ≫
        (TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
            (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b}) := by
  rw [homologyMap_overTwistedChainComplexMap_comp_fiberLocalization_assoc L hf b m,
    TopCat.twistedHomologyComplFiberIso_hom_naturality L e hb hε hε₀ hp hp' hf n m h]

include hp' in
/-- **Living over the fundamental class under maps of fibrations, with local coefficients.** Let
`p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations over a `T₁` space, with a chart `e` of dimension
`r` at `b`, let `L` be a local system on `B`, and let `f : E ⟶ E'` be a map over `B`. The image
`f_* α ∈ Hₙ₊ᵣ(E'; p'*L)` of a class `α ∈ Hₙ₊ᵣ(E; p*L)` lives over the fundamental class at `b`
exactly when the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` sends the twisted shriek image
`j_! α ∈ Hₙ(p⁻¹(b); L_b)` to a nonzero class. This is the step of the source's Corollary 2.13 that
passes from a class of the fibre to a class of the total space, over a base which need not be
orientable when `L` is its orientation local system. -/
theorem livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff
    (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
        ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L f hf) m).hom α) ↔
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b})).hom
        ((TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom.hom
          ((((pullback p.hom).obj L).fiberLocalization p b m).hom α)) ≠ 0 := by
  have h' := congrArg (fun φ ↦ φ.hom α)
    (homologyMap_comp_fiberLocalization_comp_twistedHomologyComplFiberIso_hom e hb hε hε₀ hp hp'
      hf h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  rw [livesOverFundamentalClass_iff_twistedHomologyComplFiberIso_hom_ne_zero e hb hε hε₀ hp' h, h']

end ShriekNaturality

end TauCeti.LocalCoefficientSystem
