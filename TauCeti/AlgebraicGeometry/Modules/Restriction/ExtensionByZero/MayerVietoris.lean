/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero
public import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The short exact sequence of extension by zero over two opens

For opens `U` and `V` of a scheme, extend the restrictions of a module sheaf on the intersection,
the two opens and the union by zero to the ambient scheme. The resulting Mayer–Vietoris square
gives a short exact sequence with maps `(a, -b)` and `(c, d)`. On the intersection the stalk
sequence is split exact, with the signed diagonal followed by addition. At a point in just one
open, the second map identifies that open's summand with the last term. Outside the union all
stalks vanish.

* [Stacks, Lemma 20.33.1](https://stacks.math.columbia.edu/tag/08BU).
-/

public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U V W : X.Opens}

private abbrev moduleStalk (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor (X := X.toTopCat) AddCommGrpCat.{u} x

private lemma isZero_moduleStalk_restrictExtendByZero (M : X.Modules) {x : X} (hx : x ∉ U) :
    IsZero ((moduleStalk x).obj ((restrictExtendByZero U).obj M)) :=
  @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_stalk_extendByZero U _ hx)

/-- The Mayer–Vietoris square of the extensions of a module sheaf restricted to the intersection,
the two opens and their union. -/
lemma restrictExtendByZero_commSq (U V : X.Opens) (M : X.Modules) :
    CommSq ((restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app M)
      ((restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app M)
      ((restrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app M)
      ((restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app M) :=
  ⟨by simp⟩

private lemma isIso_moduleStalk_restrictExtendByZeroMap (h : U ≤ V) (M : X.Modules)
    (x : X) (hx : x ∈ V → x ∈ U) :
    IsIso ((moduleStalk x).map ((restrictExtendByZeroMap h).app M)) := by
  by_cases hV : x ∈ V
  · have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M (hx hV)
    have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M hV
    have hcomp : (moduleStalk x).map ((restrictExtendByZeroMap h).app M) ≫
        (moduleStalk x).map ((extendByZeroAdjunction V).counit.app M) =
          (moduleStalk x).map ((extendByZeroAdjunction U).counit.app M) := by
      rw [← Functor.map_comp, restrictExtendByZeroMap_app_counit]
    exact IsIso.of_isIso_fac_right hcomp
  · exact (isZero_moduleStalk_restrictExtendByZero M (fun hU ↦ hV (h hU))).isIso
      (isZero_moduleStalk_restrictExtendByZero M hV) _

private lemma bicartesian_moduleStalk_restrictExtendByZeroCommSq
    (U V : X.Opens) (M : X.Modules) (x : X) :
    BicartesianSq
      ((moduleStalk x).map ((restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app M))
      ((moduleStalk x).map ((restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app M))
      ((moduleStalk x).map ((restrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app M))
      ((moduleStalk x).map ((restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app M)) := by
  have sq := (moduleStalk x).map_commSq (restrictExtendByZero_commSq U V M)
  by_cases hx : x ∈ V
  · have := isIso_moduleStalk_restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U) M x
      (fun hU ↦ ⟨hU, hx⟩)
    have := isIso_moduleStalk_restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V) M x
      (fun _ ↦ hx)
    exact .of_isPullback_isPushout (IsPullback.of_horiz_isIso sq) (IsPushout.of_horiz_isIso sq)
  · have := isIso_moduleStalk_restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V) M x
      (fun hV ↦ (hx hV).elim)
    have := isIso_moduleStalk_restrictExtendByZeroMap (U := U) (V := U ⊔ V) le_sup_left M x
      (fun hUV ↦ hUV.resolve_right hx)
    exact .of_isPullback_isPushout (IsPullback.of_vert_isIso sq) (IsPushout.of_vert_isIso sq)

/-- The extension-by-zero short complex of two opens is short exact for every module sheaf. -/
theorem restrictExtendByZero_shortExact (U V : X.Opens) (M : X.Modules) :
    (restrictExtendByZero_commSq U V M).shortComplex.ShortExact := by
  let S := (restrictExtendByZero_commSq U V M).shortComplex
  have hs (x : X) : (S.map (moduleStalk x)).ShortExact := by
    exact ShortComplex.shortExact_of_iso
      ((restrictExtendByZero_commSq U V M).shortComplexMapIso (F := moduleStalk x)).symm
      (bicartesian_moduleStalk_restrictExtendByZeroCommSq U V M x).shortExact_shortComplex
  apply ShortExact.reflects_shortExact_of_faithful
    (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)
  have h : JointlyReflectIsomorphisms fun x : X ↦
      TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
    ⟨fun f hf ↦ (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso f).2 hf⟩
  exact (h.shortExact_iff _).2 hs

end AlgebraicGeometry.Scheme.Modules
