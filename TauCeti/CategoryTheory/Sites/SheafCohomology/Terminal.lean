/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.CategoryTheory.Yoneda

/-!
# Sheaf cohomology at a terminal object

Mathlib carries two accounts of the cohomology of an abelian sheaf `F` on a site `(C, J)`:

* `CategoryTheory.Sheaf.H F n`, the `Ext`-groups from the constant sheaf `ℤ`, which is the
  cohomology of the site as a whole;
* `CategoryTheory.Sheaf.H' F n X`, the `Ext`-groups from the sheafification of the free abelian
  presheaf on `yoneda.obj X`, which is the cohomology of the object `X`.

They agree when `X` is a terminal object, and this file supplies that comparison. The abstract
Mayer-Vietoris sequence of `Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris` is stated
in terms of `Sheaf.H'`, so the comparison is what lets a covering of the whole site compute
`Sheaf.H`. The source comparison identifies the free generator with the constant section one,
as characterized by `Limits.IsTerminal.freeYonedaSheafSectionsEquiv_inv_comp`. This makes the
terminal-object comparison compatible with inverse image on sheaf cohomology.

Over any ring, the constant regular module sheaf corepresents sections over a terminal object.
It is the free module sheaf on that object.

## Main declarations

* `CategoryTheory.Limits.IsTerminal.constantModuleCorepresentableBy`: the corepresentation.
* `CategoryTheory.Limits.IsTerminal.freeModuleYonedaSheafIsoConstant`: the resulting isomorphism.

* `TauCeti.CategoryTheory.extFunctorObjIsoFunctorH`: Mathlib's sheaf cohomology functor
  `Sheaf.functorH` as the functor `Extⁿ(ℤ, -)` out of the constant integral sheaf;
* `CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH`: the comparison as a natural
  isomorphism in the coefficient sheaf;
* `CategoryTheory.Sheaf.cohomologyPresheafObjIsoH`: its specialization
  `Hⁿ(T, F) ≅ Hⁿ(F)` at a terminal object `T`, as an isomorphism of abelian groups;
* `CategoryTheory.Sheaf.subsingleton_H_iff_subsingleton_H'`: in particular, the cohomology of
  the site vanishes in some degree exactly when that of a terminal object does;
* `CategoryTheory.Sheaf.H.equiv₀_cohomologyPresheafObjIsoH_hom_apply`: in degree `0` the
  comparison is the identity on sections over `T`;
* `CategoryTheory.Limits.IsTerminal.constantIntegersCorepresentableBy`: the constant sheaf of
  integers corepresents the sections over a terminal object;
* `CategoryTheory.Limits.IsTerminal.extUliftFreeYonedaSheafEquivH`: the comparison with `Sheaf.H`
  for coefficients in a universe `max w v` larger than that of the morphisms of the site, where the
  cohomology of an object is `Ext` out of `TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`.

Terminal-object comparisons identify the native section restriction and cohomology maps.
For module coefficients the comparison also identifies the linear Ext functors, with
compatibility under Yoneda products and the degree-zero section identification. This is
the terminal-object comparison used for the constant coefficients of HodgeConjecture
PR #184, `Definitions/AlgebraicGeometry/Hodge/Filtration.lean`.
-/

public section

open CategoryTheory Limits Opposite

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

noncomputable section

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Mathlib's sheaf cohomology functor `Sheaf.functorH J n` is the functor `Extⁿ(ℤ, -)` out of
the constant integral sheaf: the components are identities, and `Sheaf.H.map` is postcomposition
of `Ext` classes. -/
def extFunctorObjIsoFunctorH (n : ℕ) :
    (_root_.CategoryTheory.Abelian.extFunctor n).obj
        (op ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) ≅
      _root_.CategoryTheory.Sheaf.functorH J n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    ext x
    exact (_root_.CategoryTheory.Sheaf.H.map_apply f x).symm)

/-- The comparison with `Sheaf.functorH` is the identity on `Ext` classes. -/
lemma extFunctorObjIsoFunctorH_hom_app_apply (n : ℕ) {F : Sheaf J AddCommGrpCat.{v}}
    (x : _root_.CategoryTheory.Sheaf.H F n) :
    (extFunctorObjIsoFunctorH n).hom.app F x = x := by
  rfl

/-- The inverse comparison with `Sheaf.functorH` is the identity on cohomology classes. -/
lemma extFunctorObjIsoFunctorH_inv_app_apply (n : ℕ) {F : Sheaf J AddCommGrpCat.{v}}
    (x : _root_.CategoryTheory.Sheaf.H F n) :
    (extFunctorObjIsoFunctorH n).inv.app F x = x := by
  rfl

end

end CategoryTheory

end TauCeti

namespace CategoryTheory.Limits.IsTerminal

section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Type w) [Ring R] [HasWeakSheafify J (ModuleCat.{w} R)] {T : C}

/-- The constant sheaf of the regular module corepresents sections over a terminal object. -/
noncomputable def constantModuleCorepresentableBy (hT : IsTerminal T) :
    ((sheafSections J (ModuleCat.{w} R)).obj (Opposite.op T) ⋙
      forget (ModuleCat.{w} R)).CorepresentableBy
        ((constantSheaf J (ModuleCat.{w} R)).obj (ModuleCat.of R R)) :=
  ((constantSheafAdj J (ModuleCat.{w} R) hT).corepresentableBy _).ofIso
    (Functor.isoWhiskerLeft _ (coyoneda.mapIso (Shrink.linearEquiv R R).toModuleIso.op ≪≫
      ModuleCat.coyonedaObjIsoForget R))

/-- A morphism from the constant regular module gives the image of one under its adjoint. -/
-- No simp attribute: the simplifier normalizes the codomain of the equivalence first.
lemma constantModuleCorepresentableBy_homEquiv (hT : IsTerminal T) {F : Sheaf J (ModuleCat.{w} R)}
    (f : (constantSheaf J (ModuleCat.{w} R)).obj (ModuleCat.of R R) ⟶ F) :
    (hT.constantModuleCorepresentableBy J R).homEquiv f =
      ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _ f).hom (1 : R) := by
  rw [constantModuleCorepresentableBy, Functor.CorepresentableBy.ofIso_homEquiv_apply]
  let q := (constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv _ _ f
  -- The coyoneda map precomposes the adjoint with the shrink isomorphism.
  refine (ModuleCat.coyonedaObjIsoForget_hom_app R _
    ((Shrink.linearEquiv R R).toModuleIso.hom ≫ q)).trans ?_
  simp [q]

end

open TauCeti.CategoryTheory

section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Type v) [Ring R] [HasWeakSheafify J (ModuleCat.{v} R)] {T : C}

/-- The free module sheaf on a terminal object is the constant regular module sheaf. -/
noncomputable def freeModuleYonedaSheafIsoConstant (hT : IsTerminal T) :
    (freeModuleYonedaSheafFunctor J R).obj T ≅
      (constantSheaf J (ModuleCat.{v} R)).obj (ModuleCat.of R R) :=
  (freeModuleYonedaSheafCorepresentableBy J R T).uniqueUpToIso
    (hT.constantModuleCorepresentableBy J R)

/-- Under the terminal comparison, the global section is the adjoint evaluated at one. -/
-- No simp attribute: the simplifier first evaluates composites by naturality.
lemma freeModuleYonedaSheafSectionsEquivOfRing_freeModuleYonedaSheafIsoConstant_hom_comp
    (hT : IsTerminal T)
    {F : Sheaf J (ModuleCat.{v} R)}
    (g : (constantSheaf J (ModuleCat.{v} R)).obj (ModuleCat.of R R) ⟶ F) :
    freeModuleYonedaSheafSectionsEquivOfRing J R T F
      ((hT.freeModuleYonedaSheafIsoConstant J R).hom ≫ g) =
      ((constantSheafAdj J (ModuleCat.{v} R) hT).homEquiv _ _ g).hom (1 : R) := by
  rw [← freeModuleYonedaSheafCorepresentableBy_homEquiv, ← constantModuleCorepresentableBy_homEquiv]
  exact (freeModuleYonedaSheafCorepresentableBy J R T).homEquiv_uniqueUpToIso_hom_comp
    (hT.constantModuleCorepresentableBy J R) g

end

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

omit [HasSheafify J AddCommGrpCat.{v}] in
variable (J) in
/-- The constant sheaf of integers corepresents the sections over a terminal object, for abelian
sheaves with values in any universe for which sheafification exists. -/
noncomputable def constantIntegersCorepresentableBy [HasSheafify J AddCommGrpCat.{w}] {T : C}
    (hT : IsTerminal T) :
    ((sheafSections J AddCommGrpCat.{w}).obj (Opposite.op T) ⋙
      forget AddCommGrpCat).CorepresentableBy
      ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  ((constantSheafAdj J AddCommGrpCat.{w} hT).corepresentableBy _).ofIso
    (Functor.isoWhiskerLeft _ AddCommGrpCat.coyonedaObjIsoForget)

omit [HasSheafify J AddCommGrpCat.{v}] in
/-- The section corepresented by a morphism out of the constant sheaf of integers is the image of
`1` under the adjoint morphism. -/
lemma constantIntegersCorepresentableBy_homEquiv [HasSheafify J AddCommGrpCat.{w}] {T : C}
    (hT : IsTerminal T) {F : Sheaf J AddCommGrpCat.{w}}
    (f : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    (hT.constantIntegersCorepresentableBy J).homEquiv f =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv _ _ f) :=
  (rfl)

/-- The free abelian sheaf on a terminal object is the constant sheaf of integers. -/
noncomputable def freeYonedaSheafIsoConstant {T : C} (hT : IsTerminal T) :
    (freeYonedaSheafFunctor J).obj T ≅
      (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (freeYonedaSheafCorepresentableBy J T).uniqueUpToIso
    (hT.constantIntegersCorepresentableBy J)

/-- The terminal-object comparison identifies the free generator with the constant section
one, so precomposition with its inverse preserves the represented section. -/
lemma freeYonedaSheafSectionsEquiv_inv_comp {T : C} (hT : IsTerminal T)
    (F : Sheaf J AddCommGrpCat.{v}) (a : (freeYonedaSheafFunctor J).obj T ⟶ F) :
    AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{v} hT).homEquiv _ _
          (hT.freeYonedaSheafIsoConstant.inv ≫ a)) =
      freeYonedaSheafSectionsEquiv J T F a := by
  rw [← constantIntegersCorepresentableBy_homEquiv, freeYonedaSheafIsoConstant,
    Functor.CorepresentableBy.homEquiv_uniqueUpToIso_inv_comp,
    freeYonedaSheafCorepresentableBy_homEquiv]

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

variable (J) in
/-- At a terminal object `T`, the cohomology presheaf evaluated at `T` is the cohomology of the
site, naturally in the coefficient sheaf. -/
noncomputable def cohomologyPresheafEvaluationIsoFunctorH (n : ℕ) {T : C} (hT : IsTerminal T) :
    cohomologyPresheafFunctor J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op T) ≅
      functorH J n :=
  (Abelian.extFunctor n).mapIso
      hT.freeYonedaSheafIsoConstant.symm.op ≪≫
    TauCeti.CategoryTheory.extFunctorObjIsoFunctorH n

/-- At a terminal object, the cohomology of the object is the cohomology of the site. -/
noncomputable abbrev cohomologyPresheafObjIsoH (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ)
    {T : C} (hT : IsTerminal T) :
    H' F n T ≅ AddCommGrpCat.of (H F n) :=
  (cohomologyPresheafEvaluationIsoFunctorH J n hT).app F

/-- The cohomology of a sheaf vanishes in some degree exactly when its cohomology at a terminal
object does. -/
lemma subsingleton_H_iff_subsingleton_H' (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ)
    {T : C} (hT : IsTerminal T) :
    Subsingleton (F.H.{w} n) ↔ Subsingleton (F.H'.{w} n T) := by
  let e := F.cohomologyPresheafObjIsoH n hT
  exact ⟨fun _ ↦ (ConcreteCategory.bijective_of_isIso e.hom).injective.subsingleton,
    fun _ ↦ (ConcreteCategory.bijective_of_isIso e.inv).injective.subsingleton⟩

/-- The terminal-object comparison is precomposition of extensions with the inverse
of the free-sheaf comparison. -/
lemma cohomologyPresheafObjIsoH_hom_apply (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ)
    {T : C} (hT : IsTerminal T) (x : F.H' n T) :
    (F.cohomologyPresheafObjIsoH n hT).hom x =
      (Abelian.Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp x (zero_add n) :=
  (rfl)

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- In degree `0`, the terminal-object comparison is compatible with the identifications of both
`H⁰(T, F)` and `H⁰(F)` with the sections of `F` over the terminal object `T`. -/
lemma H.equiv₀_cohomologyPresheafObjIsoH_hom_apply (F : Sheaf J AddCommGrpCat.{v})
    {T : C} (hT : IsTerminal T) (x : F.H' 0 T) :
    H.equiv₀ F hT ((F.cohomologyPresheafObjIsoH 0 hT).hom x) =
      TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv F T x := by
  rw [cohomologyPresheafObjIsoH_hom_apply, TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_apply,
    ← hT.freeYonedaSheafSectionsEquiv_inv_comp]
  exact congrArg (fun a ↦ AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj J AddCommGrpCat.{v} hT).homEquiv _ _ a))
    (TauCeti.ext_addEquiv₀_mk₀_comp _ _)

/-- The global degree-zero class of a section over a terminal object is its
sectionwise degree-zero class transported by the terminal comparison. -/
lemma H.equiv₀_symm_eq_cohomologyPresheafObjIsoH_hom (F : Sheaf J AddCommGrpCat.{v})
    {T : C} (hT : IsTerminal T) (p : F.obj.obj (op T)) :
    (H.equiv₀ F hT).symm p = (F.cohomologyPresheafObjIsoH 0 hT).hom
      ((TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv F T).symm p) := by
  apply (H.equiv₀ F hT).injective
  rw [AddEquiv.apply_symm_apply, H.equiv₀_cohomologyPresheafObjIsoH_hom_apply,
    AddEquiv.apply_symm_apply]

end CategoryTheory.Sheaf

/-! ### Terminal comparison and its actual global-sections component -/

universe u' v'
open TauCeti.CategoryTheory CategoryTheory.Abelian

namespace CategoryTheory.Limits.IsTerminal
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]
variable {J} in
/-- The free-Yoneda identifications at terminal objects commute with their unique maps. -/
lemma freeYonedaSheafIsoConstant_naturality {S T : C} (hS : IsTerminal S)
    (hT : IsTerminal T) (i : S ⟶ T) :
    (freeYonedaSheafFunctor J).map i ≫ hT.freeYonedaSheafIsoConstant.hom =
      hS.freeYonedaSheafIsoConstant.hom := by
  let Z := (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))
  have hTn := hT.freeYonedaSheafSectionsEquiv_inv_comp (J := J) Z
    (hT.freeYonedaSheafIsoConstant.hom)
  have hSn := hS.freeYonedaSheafSectionsEquiv_inv_comp (J := J) Z
    (hS.freeYonedaSheafIsoConstant.hom)
  rw [Iso.inv_hom_id] at hTn hSn
  apply (freeYonedaSheafSectionsEquiv J S Z).injective
  rw [freeYonedaSheafSectionsEquiv_naturality_left, ← hTn, ← hSn]
  exact ConcreteCategory.congr_hom
    (constantSheafAdj_homEquiv_comp_map J hS hT i
      (AddCommGrpCat.of (ULift ℤ)) Z (𝟙 Z)) (ULift.up (1 : ℤ))

end CategoryTheory.Limits.IsTerminal

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]
variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
variable {J} in
/-- Changing the terminal object transports cohomology by the actual restriction map. -/
lemma cohomologyPresheafObjIsoH_terminal_change (F : Sheaf J AddCommGrpCat.{v})
    {S T : C} (hS : IsTerminal S) (hT : IsTerminal T) (i : S ⟶ T)
    (n : ℕ) (x : F.H' n T) :
    (F.cohomologyPresheafObjIsoH n hS).inv ((F.cohomologyPresheafObjIsoH n hT).hom x) =
      (F.cohomologyPresheaf n).map i.op x := by
  let xE : Ext.{w} ((freeYonedaSheafFunctor J).obj T) F n := x
  -- The terminal comparison composes with the constant/free-Yoneda isomorphism in Ext;
  -- the cohomology presheaf map precomposes with the free-Yoneda map of `i`.
  change (Ext.mk₀ hS.freeYonedaSheafIsoConstant.hom).comp
      ((Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp xE (zero_add n)) (zero_add n) =
    (Ext.mk₀ ((freeYonedaSheafFunctor J).map i)).comp xE (zero_add n)
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  congr 1
  rw [← hS.freeYonedaSheafIsoConstant_naturality (J := J) hT i, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

omit [HasSheafify J AddCommGrpCat.{v}] in
variable {J} in
/-- Restricting a section between terminal objects preserves its global degree-zero class. -/
lemma H.equiv₀_symm_map_terminal_change [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{v'} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w}) {U V : C}
    (hU : IsTerminal U) (hV : IsTerminal V) (i : U ⟶ V) (p : F.obj.obj (op V)) :
    (H.equiv₀ F hU).symm (F.obj.map i.op p) = (H.equiv₀ F hV).symm p := by
  obtain ⟨x, rfl⟩ := (H.equiv₀ F hV).surjective p
  apply (H.equiv₀ F hU).injective
  rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom
    (constantSheafAdj_homEquiv_comp_map J hU hV i
      (AddCommGrpCat.of (ULift ℤ)) F (Ext.addEquiv₀ x)) (ULift.up (1 : ℤ))
end CategoryTheory.Sheaf

/-! ### Coefficients in a larger universe -/

namespace CategoryTheory.Limits.IsTerminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{max w v}] {T : C} (hT : IsTerminal T)

/-- The free abelian sheaf `ℤ_T` on a terminal object `T` is the constant sheaf `ℤ`. -/
noncomputable def uliftFreeYonedaSheafIsoConstant :
    (uliftFreeYonedaSheafFunctor.{w} J).obj T ≅
      (constantSheaf J AddCommGrpCat.{max w v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (uliftFreeYonedaSheafCorepresentableBy J T).uniqueUpToIso
    (hT.constantIntegersCorepresentableBy J)

/-- Under the identification of `ℤ_T` with the constant sheaf `ℤ`, the section over `T` of a
morphism out of `ℤ_T` is the image of `1`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_inv_comp
    {F : Sheaf J AddCommGrpCat.{max w v}} (f : (uliftFreeYonedaSheafFunctor.{w} J).obj T ⟶ F) :
    AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{max w v} hT).homEquiv _ _
          (hT.uliftFreeYonedaSheafIsoConstant.inv ≫ f)) =
      uliftFreeYonedaSheafSectionsEquiv J T F f := by
  rw [← constantIntegersCorepresentableBy_homEquiv, uliftFreeYonedaSheafIsoConstant,
    Functor.CorepresentableBy.homEquiv_uniqueUpToIso_inv_comp,
    uliftFreeYonedaSheafCorepresentableBy_homEquiv]

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{max w v})]

/-- The cohomology `Hⁿ(T, F)` of a terminal object `T` is the cohomology `Hⁿ(F)` of the site. -/
noncomputable def extUliftFreeYonedaSheafEquivH (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n ≃+ F.H n :=
  TauCeti.extAddEquivOfIso hT.uliftFreeYonedaSheafIsoConstant (Iso.refl F) n

lemma extUliftFreeYonedaSheafEquivH_apply {F : Sheaf J AddCommGrpCat.{max w v}} {n : ℕ}
    (x : Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n) :
    hT.extUliftFreeYonedaSheafEquivH F n x =
      (Ext.mk₀ hT.uliftFreeYonedaSheafIsoConstant.inv).comp x (zero_add n) := by
  simp [extUliftFreeYonedaSheafEquivH]

/-- The comparison `Hⁿ(T, F) ≃+ Hⁿ(F)` commutes with composition with `Ext` classes of coefficient
sheaves. -/
lemma extUliftFreeYonedaSheafEquivH_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n p m : ℕ}
    (x : Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n) (β : Ext.{w'} F G p)
    (h : n + p = m) :
    hT.extUliftFreeYonedaSheafEquivH G m (x.comp β h) =
      Ext.comp (hT.extUliftFreeYonedaSheafEquivH F n x) β h := by
  rw [extUliftFreeYonedaSheafEquivH_apply, extUliftFreeYonedaSheafEquivH_apply,
    Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- In degree zero, the comparison `H⁰(T, F) ≃+ H⁰(F)` is the identity of the sections over `T`. -/
@[simp]
lemma equiv₀_extUliftFreeYonedaSheafEquivH {F : Sheaf J AddCommGrpCat.{max w v}}
    (x : Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F 0) :
    Sheaf.H.equiv₀ F hT (hT.extUliftFreeYonedaSheafEquivH F 0 x) =
      extZeroUliftFreeYonedaSheafEquiv F T x := by
  rw [extUliftFreeYonedaSheafEquivH_apply, extZeroUliftFreeYonedaSheafEquiv_apply,
    ← uliftFreeYonedaSheafSectionsEquiv_inv_comp hT]
  exact congrArg (fun a ↦ AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj J AddCommGrpCat.{max w v} hT).homEquiv _ _ a))
    (TauCeti.ext_addEquiv₀_mk₀_comp _ _)

end CategoryTheory.Limits.IsTerminal

/-! ### Module coefficients -/

namespace CategoryTheory.Limits.IsTerminal

open TauCeti.CategoryTheory CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Type v) [CommRing R] [HasSheafify J (ModuleCat.{v} R)]

variable {T : C} (hT : IsTerminal T)
include hT

/-- The comparison sends the free generator to the constant section one. -/
lemma freeModuleYonedaSheafSectionsEquiv_inv_comp (F : Sheaf J (ModuleCat.{v} R))
    (a : (freeModuleYonedaSheafFunctor J R).obj T ⟶ F) :
    (constantSheafAdj J (ModuleCat R) hT).homEquiv _ _
        ((hT.freeModuleYonedaSheafIsoConstant J R).inv ≫ a) 1 =
      freeModuleYonedaSheafSectionsEquiv J R T F a := by
  have h := freeModuleYonedaSheafSectionsEquivOfRing_freeModuleYonedaSheafIsoConstant_hom_comp
    J R hT ((hT.freeModuleYonedaSheafIsoConstant J R).inv ≫ a)
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h
  exact h.symm.trans (congrArg (fun e ↦ e a)
    (freeModuleYonedaSheafSectionsEquiv_toEquiv J R T F).symm)

/-- The comparisons commute with the unique map between terminal objects. -/
lemma freeModuleYonedaSheafIsoConstant_naturality {S : C} (hS : IsTerminal S) (i : S ⟶ T) :
    (freeModuleYonedaSheafFunctor J R).map i ≫ (hT.freeModuleYonedaSheafIsoConstant J R).hom =
      (hS.freeModuleYonedaSheafIsoConstant J R).hom := by
  let Z := (constantSheaf J (ModuleCat R)).obj (ModuleCat.of R R)
  have hTn := hT.freeModuleYonedaSheafSectionsEquiv_inv_comp R Z
    (hT.freeModuleYonedaSheafIsoConstant J R).hom
  have hSn := hS.freeModuleYonedaSheafSectionsEquiv_inv_comp R Z
    (hS.freeModuleYonedaSheafIsoConstant J R).hom
  rw [Iso.inv_hom_id] at hTn hSn
  apply (freeModuleYonedaSheafSectionsEquiv J R S Z).injective
  rw [freeModuleYonedaSheafSectionsEquiv_naturality_left, ← hTn, ← hSn]
  exact ConcreteCategory.congr_hom
    (constantSheafAdj_homEquiv_comp_map J hS hT i (ModuleCat.of R R) Z (𝟙 Z)) 1

variable [HasExt.{w} (Sheaf J (ModuleCat.{v} R))]

/-- In all degrees the linear Ext functor out of the terminal free module sheaf agrees
with the linear Ext functor out of the constant regular module sheaf. -/
@[expose] noncomputable def freeModuleYonedaSheafExtIsoConstant (n : ℕ) :
    linearExtFunctorObj R ((freeModuleYonedaSheafFunctor J R).obj T) n ≅
      linearExtFunctorObj R ((constantSheaf J (ModuleCat R)).obj (ModuleCat.of R R)) n :=
  (linearExtFunctor R _ n).mapIso (hT.freeModuleYonedaSheafIsoConstant J R).symm.op

/-- The linear comparison acts by precomposition with the inverse of the source
identification. -/
lemma freeModuleYonedaSheafExtIsoConstant_hom_app_apply {F : Sheaf J (ModuleCat.{v} R)}
    {n : ℕ} (x : Ext.{w} ((freeModuleYonedaSheafFunctor J R).obj T) F n) :
    (hT.freeModuleYonedaSheafExtIsoConstant R n).hom.app F x =
      (Ext.mk₀ (hT.freeModuleYonedaSheafIsoConstant J R).inv).comp x (zero_add n) :=
  rfl

/-- The comparison commutes with Yoneda products in the coefficient sheaves, including
the connecting classes of short exact sequences. -/
lemma freeModuleYonedaSheafExtIsoConstant_comp {F G : Sheaf J (ModuleCat.{v} R)}
    {n p m : ℕ} (x : Ext.{w} ((freeModuleYonedaSheafFunctor J R).obj T) F n)
    (β : Ext.{w} F G p) (h : n + p = m) :
    (hT.freeModuleYonedaSheafExtIsoConstant R m).hom.app G (x.comp β h) =
      Ext.comp ((hT.freeModuleYonedaSheafExtIsoConstant R n).hom.app F x) β h := by
  rw [freeModuleYonedaSheafExtIsoConstant_hom_app_apply,
    freeModuleYonedaSheafExtIsoConstant_hom_app_apply,
    Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- At degree zero the Ext comparison preserves the section represented by a class. -/
lemma freeModuleYonedaSheafExtIsoConstant_zero {F : Sheaf J (ModuleCat.{v} R)}
    (x : Ext.{w} ((freeModuleYonedaSheafFunctor J R).obj T) F 0) :
    (constantSheafAdj J (ModuleCat R) hT).homEquiv _ _
        (Ext.linearEquiv₀ (R := R) ((hT.freeModuleYonedaSheafExtIsoConstant R 0).hom.app F x)) 1 =
      freeModuleYonedaSheafSectionsEquiv J R T F (Ext.linearEquiv₀ (R := R) x) := by
  rw [freeModuleYonedaSheafExtIsoConstant_hom_app_apply,
    ← freeModuleYonedaSheafSectionsEquiv_inv_comp R hT]
  exact congrArg (fun a ↦ (constantSheafAdj J (ModuleCat R) hT).homEquiv _ _ a 1)
    (TauCeti.ext_addEquiv₀_mk₀_comp _ _)

end CategoryTheory.Limits.IsTerminal
