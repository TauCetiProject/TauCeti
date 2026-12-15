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
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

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

/-- Restrict a module sheaf to an open and extend it back by zero. -/
abbrev restrictExtendByZero (U : X.Opens) : X.Modules ⥤ X.Modules :=
  restrictFunctor U.ι ⋙ extendByZero U

private lemma isIso_restrict_map_extendByZero_counit (h : U ≤ V) (M : X.Modules) :
    IsIso ((restrictFunctor U.ι).map ((extendByZeroAdjunction V).counit.app M)) := by
  have : (extendByZero V).Full := (extendByZeroAdjunction V).fullyFaithfulLOfIsIsoUnit.full
  have : (extendByZero V).Faithful :=
    (extendByZeroAdjunction V).fullyFaithfulLOfIsIsoUnit.faithful
  exact isIso_restrictFunctor_map_of_le _ h

/-- The comparison for nested opens is the adjoint transpose of the inverse, over the smaller
open, of the counit of extension by zero from the larger open. -/
def restrictExtendByZeroMap (h : U ≤ V) : restrictExtendByZero U ⟶ restrictExtendByZero V :=
  have : IsIso (Functor.whiskerRight (extendByZeroAdjunction V).counit (restrictFunctor U.ι)) :=
    (NatTrans.isIso_iff_isIso_app _).2 (isIso_restrict_map_extendByZero_counit h)
  Functor.whiskerRight (inv (Functor.whiskerRight (extendByZeroAdjunction V).counit
    (restrictFunctor U.ι))) (extendByZero U) ≫
    Functor.whiskerLeft (restrictExtendByZero V) (extendByZeroAdjunction U).counit

/-- The comparison for nested opens commutes with the two counits. -/
@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_app_counit (h : U ≤ V) (M : X.Modules) :
    (restrictExtendByZeroMap h).app M ≫ (extendByZeroAdjunction V).counit.app M =
      (extendByZeroAdjunction U).counit.app M := by
  have := isIso_restrict_map_extendByZero_counit h M
  simp only [restrictExtendByZeroMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatIso.isIso_inv_app]
  have hn := (extendByZeroAdjunction U).counit.naturality
    ((extendByZeroAdjunction V).counit.app M)
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc]
  simp

private abbrev moduleStalk (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor (X := X.toTopCat) AddCommGrpCat.{u} x

private lemma isZero_moduleStalk_restrictExtendByZero (M : X.Modules) {x : X} (hx : x ∉ U) :
    IsZero ((moduleStalk x).obj ((restrictExtendByZero U).obj M)) :=
  @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_stalk_extendByZero U _ hx)

private lemma isIso_moduleStalk_restrictExtendByZero_counit (M : X.Modules) {x : X}
    (hx : x ∈ U) : IsIso ((moduleStalk x).map ((extendByZeroAdjunction U).counit.app M)) := by
  have := isIso_restrict_map_extendByZero_counit (le_refl U) M
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have hb := Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map U.ι
    ((extendByZeroAdjunction U).counit.app M) (by simpa using hx)
  rw [Hom.coe_stalkₗ, ← TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom] at hb
  exact hb

/-- The extension-by-zero counit embeds the extended restriction as a subsheaf. -/
instance mono_extendByZeroAdjunction_counit_app (U : X.Opens) (M : X.Modules) :
    Mono ((extendByZeroAdjunction U).counit.app M) := by
  let F := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X
  apply F.mono_of_mono_map
  refine (TopCat.Presheaf.mono_iff_stalk_mono _).2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · have := isIso_moduleStalk_restrictExtendByZero_counit M hx
    exact inferInstanceAs (Mono ((moduleStalk x).map ((extendByZeroAdjunction U).counit.app M)))
  · exact (isZero_moduleStalk_restrictExtendByZero M hx).mono
      ((moduleStalk x).map ((extendByZeroAdjunction U).counit.app M))

@[simp]
lemma restrictExtendByZeroMap_refl : restrictExtendByZeroMap (le_refl U) = 𝟙 _ := by
  apply NatTrans.ext'
  funext M
  apply (cancel_mono ((extendByZeroAdjunction U).counit.app M)).1
  simp

@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_app_comp (h : U ≤ V) (k : V ≤ W) (M : X.Modules) :
    (restrictExtendByZeroMap h).app M ≫ (restrictExtendByZeroMap k).app M =
      (restrictExtendByZeroMap (h.trans k)).app M := by
  apply (cancel_mono ((extendByZeroAdjunction W).counit.app M)).1
  simp

/-- The comparison for a chain of inclusions is the composite of the two comparisons. -/
lemma restrictExtendByZeroMap_comp (h : U ≤ V) (k : V ≤ W) :
    restrictExtendByZeroMap h ≫ restrictExtendByZeroMap k =
      restrictExtendByZeroMap (h.trans k) := by
  apply NatTrans.ext'
  funext M
  exact restrictExtendByZeroMap_app_comp h k M

/-- The Mayer–Vietoris square of the extensions of a module sheaf restricted to the intersection,
the two opens and their union. -/
lemma restrictExtendByZeroCommSq (U V : X.Opens) (M : X.Modules) :
    CommSq ((restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app M)
      ((restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app M)
      ((restrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app M)
      ((restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app M) :=
  ⟨by simp⟩

private lemma isIso_moduleStalk_restrictExtendByZeroMap (h : U ≤ V) (M : X.Modules)
    (x : X) (hx : x ∈ V → x ∈ U) :
    IsIso ((moduleStalk x).map ((restrictExtendByZeroMap h).app M)) := by
  by_cases hV : x ∈ V
  · have := isIso_moduleStalk_restrictExtendByZero_counit M (hx hV)
    have := isIso_moduleStalk_restrictExtendByZero_counit M hV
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
  have sq := (moduleStalk x).map_commSq (restrictExtendByZeroCommSq U V M)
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
    (restrictExtendByZeroCommSq U V M).shortComplex.ShortExact := by
  let S := (restrictExtendByZeroCommSq U V M).shortComplex
  let F := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X
  have hs (x : X) : (S.map (moduleStalk x)).ShortExact := by
    exact ShortComplex.shortExact_of_iso ((restrictExtendByZeroCommSq U V M).mapShortComplexIso
      (moduleStalk x)).symm
      (bicartesian_moduleStalk_restrictExtendByZeroCommSq U V M x).shortExact_shortComplex
  apply ShortExact.reflects_shortExact_of_faithful F
  refine { exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2 fun x ↦ (hs x).exact
           mono_f := ?_
           epi_g := ?_ }
  · exact (TopCat.Presheaf.mono_iff_stalk_mono _).2 fun x ↦ (hs x).mono_f
  · have : Sheaf.IsLocallySurjective (S.map F).g :=
      (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2
        fun x ↦ (AddCommGrpCat.epi_iff_surjective _).1 (hs x).epi_g
    infer_instance

end AlgebraicGeometry.Scheme.Modules
