/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Base change of closed family restrictions

Restriction of sections is compatible with changing the base. The comparison exists for
commutative squares without flatness or cohomology assumptions. Its invertibility theorem
requires a pullback square only on the closed family.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {P S P' T : Scheme.{u}} {p : P ⟶ S} {p' : P' ⟶ T} {a : P' ⟶ P} {g : T ⟶ S}
  (I : P.IdealSheafData) (w : CommSq a p' p g) (M : P.Modules)

/-- The comparison on sections after pulling back a closed family, including the identification
of the restricted coefficient sheaves. -/
def closedFamilySectionBaseChange :
    (pullback g).obj ((pushforward (I.subschemeι ≫ p)).obj ((pullback I.subschemeι).obj M)) ⟶
    (pushforward ((I.comap a).subschemeι ≫ p')).obj
      ((pullback (I.comap a).subschemeι).obj ((pullback a).obj M)) :=
  let v := (I.isPullback_comap_subschemeι a).flip.toCommSq
  (pushforwardBaseChange (v.vert_comp w)).app _ ≫
    (pushforward ((I.comap a).subschemeι ≫ p')).map ((pullbackCompIsoOfCommSq v).hom.app M)

/-- The comparison is base change for the pasted square, followed by the pullback comparison
of coefficients. -/
theorem closedFamilySectionBaseChange_def :
    let v := (I.isPullback_comap_subschemeι a).flip.toCommSq
    I.closedFamilySectionBaseChange w M = (pushforwardBaseChange (v.vert_comp w)).app _ ≫
      (pushforward ((I.comap a).subschemeι ≫ p')).map ((pullbackCompIsoOfCommSq v).hom.app M) := by
  rfl

/-- Pulling back the restriction on the original base and then comparing sections gives the
restriction of the inverse image family. -/
@[reassoc]
theorem pullback_map_pushforward_map_unit_comp_closedFamilySectionBaseChange :
    (pullback g).map ((pushforward p).map
      ((pullbackPushforwardAdjunction I.subschemeι).unit.app M) ≫
      (pushforwardComp I.subschemeι p).hom.app _) ≫ I.closedFamilySectionBaseChange w M =
    (I.comap a).closedFamilySectionRestriction w M := by
  rw [closedFamilySectionBaseChange_def, closedFamilySectionRestriction_def]
  exact pullback_map_pushforward_map_unit_comp_pushforwardBaseChange_app I.subschemeι p M
    (I.isPullback_comap_subschemeι a).flip.toCommSq w

/-- Suppose the square on the closed family is Cartesian, as holds for an ambient pullback by
`isPullback_subschemeMap_comap`. Over a locally Noetherian base, the comparison is invertible if the
affine charts cover the image of the test base, the coefficients of the proper family are of
finite presentation and base-flat over these charts, and first cohomology vanishes on fibres
over points closed in the charts. -/
theorem isIso_closedFamilySectionBaseChange [IsProper (I.subschemeι ≫ p)] [IsLocallyNoetherian S]
    (H : IsPullback (subschemeMap (I.comap a) I a (I.le_map_comap a))
      ((I.comap a).subschemeι ≫ p') (I.subschemeι ≫ p) g)
    [((pullback I.subschemeι).obj M).IsFinitePresentation] {ι : Type*} (U : ι → S.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hflat : ∀ i (x : I.subscheme), (I.subschemeι ≫ p) x ∈ U i →
      let f := I.subschemeι ≫ p
      let N := (pullback I.subschemeι).obj M
      letI : Module (S.presheaf.stalk (f x)) (N.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (N.presheaf.stalk x))
    (h₁ : ∀ i, (I.subschemeι ≫ p).SubsingletonCohomologyAtChartClosedPoints
      ((pullback I.subschemeι).obj M) (hU i) 1) :
    IsIso (I.closedFamilySectionBaseChange w M) := by
  have : IsIso ((pushforwardBaseChange
      ((I.isPullback_comap_subschemeι a).flip.toCommSq.vert_comp w)).app
      ((pullback I.subschemeι).obj M)) :=
    (I.subschemeι ≫ p).isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints
      _ U hU hflat h₁ hg H
  rw [closedFamilySectionBaseChange_def]
  infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData
