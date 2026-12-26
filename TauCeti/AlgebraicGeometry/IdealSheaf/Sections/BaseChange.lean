/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.FiberVanishing
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Base change of closed family restrictions

Restriction of sections is compatible with changing the base. The comparison of the
restriction morphisms requires no flatness or cohomology assumptions.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {P S P' T : Scheme.{u}} {p : P ⟶ S} {p' : P' ⟶ T} {a : P' ⟶ P} {g : T ⟶ S}
  (I : P.IdealSheafData) (H : IsPullback a p' p g) (M : P.Modules)

/-- The comparison on sections after pulling back a closed family, including the identification
of the restricted coefficient sheaves. -/
def closedFamilySectionBaseChange :
    (pullback g).obj ((pushforward (I.subschemeι ≫ p)).obj ((pullback I.subschemeι).obj M)) ⟶
    (pushforward ((I.comap a).subschemeι ≫ p')).obj
      ((pullback (I.comap a).subschemeι).obj ((pullback a).obj M)) :=
  let w := (I.isPullback_comap_subschemeι a).flip.toCommSq
  (pushforwardBaseChange (w.vert_comp H.toCommSq)).app _ ≫
    (pushforward ((I.comap a).subschemeι ≫ p')).map ((pullbackCompIsoOfCommSq w).hom.app M)

/-- The comparison is base change for the pasted square, followed by the pullback comparison
of coefficients. -/
theorem closedFamilySectionBaseChange_def :
    let w := (I.isPullback_comap_subschemeι a).flip.toCommSq
    I.closedFamilySectionBaseChange H M = (pushforwardBaseChange (w.vert_comp H.toCommSq)).app _ ≫
      (pushforward ((I.comap a).subschemeι ≫ p')).map ((pullbackCompIsoOfCommSq w).hom.app M) := by
  unfold closedFamilySectionBaseChange
  rfl

/-- Pulling back the restriction on the original base and then comparing sections gives the
restriction of the inverse image family. -/
@[reassoc]
theorem pullback_map_pushforward_map_unit_comp_closedFamilySectionBaseChange :
    (pullback g).map ((pushforward p).map
      ((pullbackPushforwardAdjunction I.subschemeι).unit.app M) ≫
      (pushforwardComp I.subschemeι p).hom.app _) ≫ I.closedFamilySectionBaseChange H M =
    (I.comap a).closedFamilySectionRestriction H M := by
  rw [closedFamilySectionBaseChange_def, closedFamilySectionRestriction_def]
  exact pullback_map_pushforward_map_unit_comp_pushforwardBaseChange_app I.subschemeι p M
    (I.isPullback_comap_subschemeι a).flip.toCommSq H.toCommSq

/-- Over a locally Noetherian base, the restricted section comparison is invertible if the
original proper family has base-flat coefficients of finite presentation and first cohomology
vanishes on the fibres over the points closed in each chart of an affine cover. -/
theorem isIso_closedFamilySectionBaseChange [IsProper (I.subschemeι ≫ p)] [IsLocallyNoetherian S]
    [((pullback I.subschemeι).obj M).IsFinitePresentation] {ι : Type*} (U : ι → S.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hflat : ∀ x : I.subscheme,
      let f := I.subschemeι ≫ p
      let N := (pullback I.subschemeι).obj M
      letI : Module (S.presheaf.stalk (f x)) (N.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (N.presheaf.stalk x))
    (h₁ : ∀ i, (I.subschemeι ≫ p).SubsingletonCohomologyAtChartClosedPoints
      ((pullback I.subschemeι).obj M) (hU i) 1) :
    IsIso (I.closedFamilySectionBaseChange H M) := by
  have : IsIso ((pushforwardBaseChange
      ((I.isPullback_comap_subschemeι a).flip.toCommSq.vert_comp H.toCommSq)).app
      ((pullback I.subschemeι).obj M)) :=
    (I.subschemeι ≫ p).isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
      _ U hU hcov hflat h₁
      (I.isPullback_subschemeMap_comap p H)
  rw [closedFamilySectionBaseChange_def]
  infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData
