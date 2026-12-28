/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Separated group schemes

The identity section of a group scheme is always an immersion, and the group scheme is separated
whenever it is a closed immersion.
Translation by the tautological point carries the base change of the identity section to the
relative diagonal. The resulting pullback square identifies the diagonal with the inverse image
of the identity section under `(x, y) ↦ y⁻¹x`. Over a base with at most one point, every section
is closed, so every group scheme is separated. This includes spectra of fields and Artinian local
rings. Neither finite type nor commutativity is needed. A separated commutative group scheme is
separated as a group scheme (`TauCeti.AlgebraicGeometry.isSeparated_forget₂Grp_obj`), and
separatedness is preserved by base change of (commutative) group schemes
(`TauCeti.AlgebraicGeometry.isSeparated_pullback_mapGrp_obj`,
`TauCeti.AlgebraicGeometry.isSeparated_pullback_mapCommGrp_obj`).

## References

* The Stacks Project, Tags 047J and 04R9.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry

/-- The graph of `b` is the fibre of `(g, t) ↦ b(t)⁻¹ * g` over the identity section. -/
theorem isPullback_lift_leftTranslationProd_inv_fst {S : Scheme.{u}} {G T : Over S}
    [GrpObj G] (b : T ⟶ G) :
    IsPullback (lift b (𝟙 T)).left T.hom ((leftTranslationProd b).inv ≫ fst G T).left
      η[G].left := by
  let e : SplitEpi G.hom := ⟨η[G].left, Over.w η[G]⟩
  let t := leftTranslationProd b
  have hsection : (lift (1 : T ⟶ G) (𝟙 T)).left = (e.pullback T.hom).section_ := by
    apply e.eq_pullback_section
    · simp [e, Hom.one_def]
    · simp
  have htranslate : lift (1 : T ⟶ G) (𝟙 T) ≫ t.hom = lift b (𝟙 T) := by
    simp [t, lift_comp_leftTranslationProd_hom]
  refine (e.isPullback_pullback_section T.hom).of_iso (Iso.refl _)
    ((Over.forget S).mapIso t) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom, Category.id_comp]
    rw [← hsection, ← Over.comp_left, htranslate]
  · simp
  · simpa only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom, Category.comp_id,
      ← Over.fst_left, ← Over.comp_left] using
      congrArg Over.Hom.left (t.hom_inv_id_assoc (fst G T)).symm
  · simp [e]

/-- The diagonal of a group scheme is the pullback of the identity section along the morphism
`(x, y) ↦ y⁻¹x`. -/
theorem isPullback_diagonal_one {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    IsPullback (pullback.diagonal G.hom) G.hom
      ((leftTranslationProd (𝟙 G)).inv ≫ fst G G).left η[G].left := by
  have hdiag : (lift (𝟙 G) (𝟙 G)).left = pullback.diagonal G.hom := by
    ext <;> simp
  simpa only [hdiag] using isPullback_lift_leftTranslationProd_inv_fst (𝟙 G)

end TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- The identity section of a group scheme is an immersion. -/
instance isImmersion_one {S : Scheme.{u}} (G : Over S) [GrpObj G] : IsImmersion η[G].left :=
  η[G].left.isImmersion_of_comp_eq_id (Over.w η[G])

/-- The identity section of a separated group scheme is a closed immersion. -/
instance isClosedImmersion_one_of_isSeparated {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [IsSeparated G.hom] : IsClosedImmersion η[G].left :=
  η[G].left.isClosedImmersion_of_comp_eq_id (Over.w η[G])

/-- A group scheme with closed identity section is separated over its base. -/
theorem isSeparated_of_isClosedImmersion_one {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [IsClosedImmersion η[G].left] : IsSeparated G.hom :=
  ⟨MorphismProperty.of_isPullback (GroupScheme.isPullback_diagonal_one G).flip
    (inferInstanceAs (IsClosedImmersion η[G].left))⟩

/-- Every group scheme over a base with at most one point is separated,
without finiteness assumptions. -/
instance isSeparated_of_grpObj {S : Scheme.{u}} [Subsingleton S]
    (G : Over S) [GrpObj G] : IsSeparated G.hom := by
  have : IsClosedImmersion η[G].left :=
    isClosedImmersion_of_comp_eq_id G.hom _ (Over.w η[G])
  exact isSeparated_of_isClosedImmersion_one G

/-- The group scheme underlying a separated commutative group scheme is separated: it has the same
underlying scheme over the base. -/
instance isSeparated_forget₂Grp_obj {S : Scheme.{u}} (G : CommGrp (Over S)) [IsSeparated G.X.hom] :
    IsSeparated ((CommGrp.forget₂Grp (Over S)).obj G).X.hom :=
  inferInstanceAs (IsSeparated G.X.hom)

/-- The base change of a separated group scheme along any morphism of schemes is separated. -/
instance isSeparated_pullback_mapGrp_obj {S T : Scheme.{u}} (b : T ⟶ S) (G : Grp (Over S))
    [IsSeparated G.X.hom] : IsSeparated ((Over.pullback b).mapGrp.obj G).X.hom :=
  inferInstanceAs (IsSeparated (pullback.snd G.X.hom b))

/-- The base change of a separated commutative group scheme along any morphism of schemes is
separated. -/
instance isSeparated_pullback_mapCommGrp_obj {S T : Scheme.{u}} (b : T ⟶ S)
    (G : CommGrp (Over S)) [IsSeparated G.X.hom] :
    IsSeparated ((Over.pullback b).mapCommGrp.obj G).X.hom :=
  inferInstanceAs (IsSeparated (pullback.snd G.X.hom b))

end TauCeti.AlgebraicGeometry
