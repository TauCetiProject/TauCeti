/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Equivalence
public import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda

import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalVanishing
import TauCeti.CategoryTheory.Yoneda

/-!
# Detecting cohomology classes with universe-lifted coefficients

Let `C` be a site with objects in `Type w` and morphisms in `Type v`. When `v` is smaller than
`w`, as for the big sites of schemes, abelian sheaves are taken with values in
`AddCommGrpCat.{max w v}`, and the cohomology of an object `X` is
`Ext(ℤ[ULift (yoneda.obj X)], F)`, the `Ext` group out of the free abelian sheaf
`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor` on the universe lift of the representable
presheaf. The tools that detect vanishing of cohomology classes, such as Čech exactness, local
vanishing and restriction to the members of a disjoint union, are stated for sites whose
coefficients live in the universe of the morphisms.

This file transports them. The category `ULiftHom.{w} C` has the same objects as `C` and
morphisms in `Type (max w v)`; it is equivalent to `C`, and carries the topology
`TauCeti.CategoryTheory.ULiftHomSite.topology J` induced through this equivalence. Abelian sheaves
on the two sites agree (`TauCeti.CategoryTheory.ULiftHomSite.sheafEquiv`), and under this
equivalence the free sheaf `ℤ[ULift (yoneda.obj X)]` corresponds to the free sheaf on the
representable presheaf of `X` in `ULiftHom C`
(`TauCeti.CategoryTheory.ULiftHomSite.freeIso`). So the cohomology of `X` with lifted coefficients
is the cohomology of `X` on `ULiftHom C`
(`TauCeti.CategoryTheory.ULiftHomSite.extEquiv`), compatibly with restriction maps.

## Main declarations

* `TauCeti.CategoryTheory.ULiftHomSite.extEquiv`: cohomology with lifted coefficients is
  cohomology on the site `ULiftHom C`.
* `TauCeti.CategoryTheory.ULiftHomSite.uliftCohomologyPresheafIso`: the presheaf
  `CategoryTheory.Sheaf.uliftCohomologyPresheaf` is the restriction to `C` of the cohomology
  presheaf of the corresponding sheaf on `ULiftHom.{w} C`; it is natural in the sheaf, as the
  isomorphism of functors `TauCeti.CategoryTheory.ULiftHomSite.uliftCohomologyPresheafFunctorIso`.
* `TauCeti.CategoryTheory.ext_uliftFreeYonedaSheaf_eq_zero_of_cechExactAt`: a covering family of
  a terminal object, whose Čech complex is exact and whose Čech nerve has no cohomology in lower
  positive degrees, detects vanishing of cohomology classes.
* `TauCeti.CategoryTheory.exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero`: a
  positive-degree cohomology class vanishes locally.
* `TauCeti.CategoryTheory.ext_uliftFreeYonedaSheaf_eq_zero_of_isLimit_restrictions`: restriction
  to a family along which every sheaf has product sections detects vanishing.

## References

* The Stacks Project, Section 21.10 (tag 03AV), *Čech cohomology and cohomology*, for detection
  of vanishing by Čech cohomology.
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian

namespace TauCeti.CategoryTheory

universe w v

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

namespace ULiftHomSite

/-- The Grothendieck topology on `ULiftHom.{w} C` induced by `J` through the equivalence
`ULiftHom.equiv : C ≌ ULiftHom C`: a sieve covers an object if its image in `C` does. -/
abbrev topology : GrothendieckTopology (ULiftHom.{w} C) :=
  (ULiftHom.equiv (C := C)).inverse.inducedTopology J

/-- Abelian sheaves on `C` are abelian sheaves on `ULiftHom.{w} C`, for the coefficients
`AddCommGrpCat.{max w v}`. -/
abbrev sheafEquiv :
    Sheaf J AddCommGrpCat.{max w v} ≌ Sheaf (topology J) AddCommGrpCat.{max w v} :=
  (ULiftHom.equiv (C := C)).sheafCongr J (topology J) AddCommGrpCat.{max w v}

/-- The sheaf on `C` corresponding to the free abelian sheaf on the representable presheaf of
`X` in `ULiftHom C` corepresents the sections over `X`. -/
def corep (X : C) :
    ((sheafSections J AddCommGrpCat.{max w v}).obj (op X) ⋙
        forget AddCommGrpCat).CorepresentableBy
      ((sheafEquiv J).inverse.obj ((freeYonedaSheafFunctor (topology J)).obj
        (ULiftHom.objUp X))) where
  homEquiv :=
    (((sheafEquiv J).symm.toAdjunction).homEquiv _ _).trans
      (freeYonedaSheafSectionsEquiv (topology J) (ULiftHom.objUp X) _).toEquiv
  homEquiv_comp g f := by
    let adj := (sheafEquiv J).symm.toAdjunction
    exact (congrArg (freeYonedaSheafSectionsEquiv (topology J) (ULiftHom.objUp X) _)
      (adj.homEquiv_naturality_right f g)).trans
      (freeYonedaSheafSectionsEquiv_naturality_right (topology J) _
        ((sheafEquiv J).functor.map g))

/-- The free abelian sheaf on the representable presheaf of `X` in `ULiftHom C`, transported to
`C`, is the free abelian sheaf `ℤ[ULift (yoneda.obj X)]`: both corepresent the sections over
`X`. -/
def freeIso (X : C) :
    (sheafEquiv J).inverse.obj ((freeYonedaSheafFunctor (topology J)).obj (ULiftHom.objUp X)) ≅
      (uliftFreeYonedaSheafFunctor.{w} J).obj X :=
  (corep J X).uniqueUpToIso (uliftFreeYonedaSheafCorepresentableBy J X)

/-- Under `corep`, composition with `freeIso` reads a morphism out of `ℤ[ULift (yoneda.obj X)]`
as a section over `X`. -/
lemma corep_homEquiv_freeIso_hom_comp {X : C} {H : Sheaf J AddCommGrpCat.{max w v}}
    (k : (uliftFreeYonedaSheafFunctor.{w} J).obj X ⟶ H) :
    (corep J X).homEquiv ((freeIso J X).hom ≫ k) =
      uliftFreeYonedaSheafSectionsEquiv J _ H k := by
  rw [freeIso, Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom_comp,
    uliftFreeYonedaSheafCorepresentableBy_homEquiv]

/-- `freeIso` is natural in `X`. -/
lemma freeIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    (sheafEquiv J).inverse.map ((freeYonedaSheafFunctor (topology J)).map (ULiftHom.up.map f)) ≫
        (freeIso J Y).hom =
      (freeIso J X).hom ≫ (uliftFreeYonedaSheafFunctor.{w} J).map f := by
  apply (corep J X).homEquiv.injective
  rw [corep_homEquiv_freeIso_hom_comp,
    ← Category.comp_id ((uliftFreeYonedaSheafFunctor.{w} J).map f),
    uliftFreeYonedaSheafSectionsEquiv_naturality_left]
  have h := corep_homEquiv_freeIso_hom_comp J (X := Y) (𝟙 _)
  rw [Category.comp_id] at h
  rw [← h]
  -- Unfold `corep` and write `(sheafEquiv J).inverse` as `(sheafEquiv J).symm.functor`, the left
  -- adjoint of `(sheafEquiv J).symm.toAdjunction`, so that `Adjunction.homEquiv_naturality_left`
  -- applies: the two functors agree only up to unfolding `Equivalence.symm`.
  change freeYonedaSheafSectionsEquiv (topology J) (ULiftHom.objUp X) _
      ((sheafEquiv J).symm.toAdjunction.homEquiv _ _
        ((sheafEquiv J).symm.functor.map ((freeYonedaSheafFunctor (topology J)).map
          (ULiftHom.up.map f)) ≫ (freeIso J Y).hom)) =
    ((uliftFreeYonedaSheafFunctor.{w} J).obj Y).obj.map f.op
      (freeYonedaSheafSectionsEquiv (topology J) (ULiftHom.objUp Y) _
        ((sheafEquiv J).symm.toAdjunction.homEquiv _ _ (freeIso J Y).hom))
  rw [Adjunction.homEquiv_naturality_left]
  exact freeYonedaSheafSectionsEquiv_naturality_left (topology J) (ULiftHom.up.map f) _ _

/-- The adjunction `(sheafEquiv J).inverse ⊣ (sheafEquiv J).functor` of the equivalence of sheaf
categories, along which `Ext` groups are transported. -/
abbrev adj : (sheafEquiv J).inverse ⊣ (sheafEquiv J).functor :=
  (sheafEquiv J).symm.toAdjunction

variable {J}

/-- **Cohomology with lifted coefficients is cohomology on `ULiftHom C`.** The group
`Extⁿ(ℤ[ULift (yoneda.obj X)], F)` is the `n`-th cohomology group of the corresponding sheaf on
`ULiftHom.{w} C` at `X`. -/
def extEquiv (F : Sheaf J AddCommGrpCat.{max w v}) (X : C) (n : ℕ) :
    Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F n ≃+
      Ext.{max w v} ((freeYonedaSheafFunctor (topology J)).obj (ULiftHom.objUp X))
        ((sheafEquiv J).functor.obj F) n :=
  (TauCeti.extAddEquivOfIso (freeIso J X).symm (Iso.refl F) n).trans (adj J).extEquiv

/-- `extEquiv` composes with `freeIso` and transports along the adjunction `adj`. -/
lemma extEquiv_apply (F : Sheaf J AddCommGrpCat.{max w v}) {X : C} {n : ℕ}
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F n) :
    extEquiv F X n x = (adj J).extEquiv
      ((Ext.mk₀ (freeIso J X).hom).comp x (zero_add n)) := by
  simp only [extEquiv, AddEquiv.trans_apply, TauCeti.extAddEquivOfIso_apply, Iso.symm_inv,
    Iso.refl_hom, Ext.comp_mk₀_id]

/-- `CategoryTheory.Sheaf.cohomologyPresheaf_map_apply` for the site `ULiftHom C`, with the
identification `Sheaf.H'AddEquivExt` of the cohomology groups with `Ext` groups written out.
Rewriting with the general lemma directly does not match these terms, and elaborating it against
them times out. -/
private lemma map_H'AddEquivExt_symm (F' : Sheaf (topology J) AddCommGrpCat.{max w v})
    {U V : ULiftHom.{w} C} (i : U ⟶ V) {n : ℕ}
    (y : Ext.{max w v} ((freeYonedaSheafFunctor (topology J)).obj V) F' n) :
    (F'.cohomologyPresheaf n).map i.op ((F'.H'AddEquivExt n V).symm y) =
      (F'.H'AddEquivExt n U).symm
        ((Ext.mk₀ ((freeYonedaSheafFunctor (topology J)).map i)).comp y (zero_add n)) :=
  Sheaf.cohomologyPresheaf_map_apply F' i n y

/-- `extEquiv` is compatible with restriction along a morphism `f : X ⟶ Y` of `C`. -/
lemma extEquiv_restrict (F : Sheaf J AddCommGrpCat.{max w v}) {X Y : C} (f : X ⟶ Y) {n : ℕ}
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj Y) F n) :
    extEquiv F X n ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map f)).comp x (zero_add n)) =
      (Ext.mk₀ ((freeYonedaSheafFunctor (topology J)).map (ULiftHom.up.map f))).comp
        (extEquiv F Y n x) (zero_add n) := by
  rw [extEquiv_apply, extEquiv_apply, ← Adjunction.extEquiv_naturality_left₀,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
  congr 3
  exact (freeIso_hom_naturality J f).symm

/-- `extEquiv` is compatible with a morphism `φ : F ⟶ G` of coefficient sheaves. -/
lemma extEquiv_comp_mk₀ {F G : Sheaf J AddCommGrpCat.{max w v}} (φ : F ⟶ G) {X : C} {n : ℕ}
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F n) :
    extEquiv G X n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (extEquiv F X n x).comp (Ext.mk₀ ((sheafEquiv J).functor.map φ)) (add_zero n) := by
  rw [extEquiv_apply, extEquiv_apply, ← Adjunction.extEquiv_naturality_right₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- Under `extEquiv` and `Sheaf.H'AddEquivExt`, restriction of cohomology classes on `ULiftHom C`
along `ULiftHom.up.map f` is restriction of `Ext` classes along
`ℤ[ULift (yoneda.obj X)] ⟶ ℤ[ULift (yoneda.obj Y)]`. -/
lemma cohomologyPresheaf_map_extEquiv (F : Sheaf J AddCommGrpCat.{max w v}) {X Y : C}
    (f : X ⟶ Y) {n : ℕ} (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj Y) F n) :
    (((sheafEquiv J).functor.obj F).cohomologyPresheaf n).map
        (ULiftHom.up.map f : ULiftHom.objUp X ⟶ ULiftHom.objUp Y).op
        ((((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp Y)).symm
          (extEquiv F Y n x)) =
      (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp X)).symm
        (extEquiv F X n
          ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map f)).comp x (zero_add n))) :=
  (map_H'AddEquivExt_symm _ _ _).trans (congrArg
    (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp X)).symm
    (extEquiv_restrict F f x).symm)

/-- **Cohomology presheaves with lifted coefficients.** The cohomology presheaf of an abelian sheaf
`F` on `C` with values in `AddCommGrpCat.{max w v}` is the restriction to `C` of the cohomology
presheaf of the corresponding sheaf on `ULiftHom.{w} C`, whose morphisms live in the coefficient
universe. The components are `extEquiv`. -/
def uliftCohomologyPresheafIso (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    F.uliftCohomologyPresheaf n ≅
      ULiftHom.up.op ⋙ ((sheafEquiv J).functor.obj F).cohomologyPresheaf n :=
  NatIso.ofComponents
    (fun V ↦ AddEquiv.toAddCommGrpIso ((extEquiv F V.unop n).trans
      (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp V.unop)).symm))
    (fun {V W} f ↦ by
      ext x
      exact (cohomologyPresheaf_map_extEquiv F f.unop x).symm)

-- The two evaluation lemmas below are for `rw`, not `simp`: `simp` rewrites the implicit types
-- `(ULiftHom.up.op ⋙ _).obj V` in their left-hand sides, so the `simpNF` linter rejects the tag.
/-- The components of `uliftCohomologyPresheafIso` are `extEquiv`, read as cohomology classes on
`ULiftHom.{w} C`. -/
lemma uliftCohomologyPresheafIso_hom_app_apply (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (V : Cᵒᵖ) (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n) :
    (uliftCohomologyPresheafIso F n).hom.app V x =
      (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp V.unop)).symm
        (extEquiv F V.unop n x) :=
  (rfl)

/-- The components of the inverse of `uliftCohomologyPresheafIso` are the inverses of `extEquiv`,
applied to cohomology classes on `ULiftHom.{w} C` read as `Ext` classes. -/
lemma uliftCohomologyPresheafIso_inv_app_apply (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ)
    (V : Cᵒᵖ) (y : ((sheafEquiv J).functor.obj F).H' n (ULiftHom.objUp V.unop)) :
    (uliftCohomologyPresheafIso F n).inv.app V y =
      (extEquiv F V.unop n).symm
        (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp V.unop) y) :=
  (rfl)

/-- `uliftCohomologyPresheafIso` is natural in the coefficient sheaf. -/
@[reassoc]
lemma uliftCohomologyPresheafIso_hom_naturality {F G : Sheaf J AddCommGrpCat.{max w v}}
    (φ : F ⟶ G) (n : ℕ) :
    (Sheaf.uliftCohomologyPresheafFunctor J n).map φ ≫ (uliftCohomologyPresheafIso G n).hom =
      (uliftCohomologyPresheafIso F n).hom ≫
        Functor.whiskerLeft ULiftHom.up.op
          ((Sheaf.cohomologyPresheafFunctor (topology J) n).map
            ((sheafEquiv J).functor.map φ)) := by
  ext V (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n)
  apply (((sheafEquiv J).functor.obj G).H'AddEquivExt n (ULiftHom.objUp V.unop)).injective
  -- Unfold the compositions, writing the map of `Sheaf.uliftCohomologyPresheafFunctor` as the
  -- postcomposition `x.comp (Ext.mk₀ φ)` (its definition) and reading the right-hand side at
  -- `ULiftHom.objUp V.unop`, so that the evaluation lemmas below match syntactically.
  change ((sheafEquiv J).functor.obj G).H'AddEquivExt n (ULiftHom.objUp V.unop)
      ((uliftCohomologyPresheafIso G n).hom.app V (x.comp (Ext.mk₀ φ) (add_zero n))) =
    ((sheafEquiv J).functor.obj G).H'AddEquivExt n (ULiftHom.objUp V.unop)
      (((Sheaf.cohomologyPresheafFunctor (topology J) n).map ((sheafEquiv J).functor.map φ)).app
        (op (ULiftHom.objUp V.unop)) ((uliftCohomologyPresheafIso F n).hom.app V x))
  rw [Sheaf.cohomologyPresheafFunctor_map_app_apply, uliftCohomologyPresheafIso_hom_app_apply,
    uliftCohomologyPresheafIso_hom_app_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact extEquiv_comp_mk₀ φ x

variable (J) in
/-- **Cohomology presheaves with lifted coefficients, functorially.** The isomorphisms
`uliftCohomologyPresheafIso F n`, as an isomorphism of functors in the coefficient sheaf `F`. -/
def uliftCohomologyPresheafFunctorIso (n : ℕ) :
    Sheaf.uliftCohomologyPresheafFunctor J n ≅
      (sheafEquiv J).functor ⋙ Sheaf.cohomologyPresheafFunctor (topology J) n ⋙
        (Functor.whiskeringLeft _ _ _).obj ULiftHom.up.op :=
  NatIso.ofComponents (fun F ↦ uliftCohomologyPresheafIso F n)
    (fun φ ↦ uliftCohomologyPresheafIso_hom_naturality φ n)

/-- The components of `uliftCohomologyPresheafFunctorIso` are `uliftCohomologyPresheafIso`. -/
@[simp]
lemma uliftCohomologyPresheafFunctorIso_hom_app (n : ℕ) (F : Sheaf J AddCommGrpCat.{max w v}) :
    (uliftCohomologyPresheafFunctorIso J n).hom.app F = (uliftCohomologyPresheafIso F n).hom :=
  (rfl)

/-- The components of the inverse of `uliftCohomologyPresheafFunctorIso` are the inverses of
`uliftCohomologyPresheafIso`. -/
@[simp]
lemma uliftCohomologyPresheafFunctorIso_inv_app (n : ℕ) (F : Sheaf J AddCommGrpCat.{max w v}) :
    (uliftCohomologyPresheafFunctorIso J n).inv.app F = (uliftCohomologyPresheafIso F n).inv :=
  (rfl)

/-- A class of `Extⁿ(ℤ[ULift (yoneda.obj X)], F)` vanishes if and only if the corresponding
cohomology class of `X` on `ULiftHom C` does. -/
private lemma eq_zero_iff_H'AddEquivExt_symm_extEquiv_eq_zero
    (F : Sheaf J AddCommGrpCat.{max w v}) {X : C} {n : ℕ}
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F n) :
    x = 0 ↔ (((sheafEquiv J).functor.obj F).H'AddEquivExt n (ULiftHom.objUp X)).symm
      (extEquiv F X n x) = 0 := by
  rw [AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

end ULiftHomSite

open ULiftHomSite

variable {J}

/-- **Čech detection with lifted coefficients.** Let `U` be a family covering a terminal object
`T`, and `F` an abelian sheaf with values in `AddCommGrpCat.{max w v}`. If the Čech complex of `F`
for `U` is exact in degree `n + 1` and the finite products of members of `U` have no cohomology in
the positive degrees below `n + 1`, then every class of `Hⁿ⁺¹(T, F)` that vanishes on each member
of `U` is zero. -/
theorem ext_uliftFreeYonedaSheaf_eq_zero_of_cechExactAt [HasFiniteProducts C]
    {ι : Type (max w v)} (U : ι → C) {T : C} (hT : IsTerminal T) (hU : J.CoversTop U) (n : ℕ)
    {F : Sheaf J AddCommGrpCat.{max w v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ), k < n →
      Subsingleton (Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj
        (∏ᶜ fun j ↦ U (a j))) F (k + 1)))
    (h : ((cechComplexFunctor U).obj F.obj).ExactAt (n + 1))
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F (n + 1))
    (hx : ∀ i, (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (hT.from (U i)))).comp x
      (zero_add _) = 0) :
    x = 0 := by
  -- Transport every hypothesis to the site `ULiftHom C` and apply
  -- `cohomologyPresheaf_eq_zero_of_cechExactAt` there.
  have : HasFiniteProducts (ULiftHom.{w} C) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (ULiftHom.equiv (C := C)).inverse⟩
  let U' : ι → ULiftHom.{w} C := fun i ↦ ULiftHom.objUp (U i)
  let hT' : IsTerminal (ULiftHom.objUp T) := hT.isTerminalObj (ULiftHom.equiv (C := C)).functor
  have hU' : (topology J).CoversTop U' := fun X ↦ by
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine J.superset_covering ?_ (hU (ULiftHom.objDown X))
    rintro Y f ⟨i, ⟨g⟩⟩
    exact ⟨Y, ULiftHom.up.map f, 𝟙 _, ⟨i, ⟨ULiftHom.up.map g⟩⟩, (Category.id_comp f).symm⟩
  have h' : ((cechComplexFunctor U').obj ((sheafEquiv J).functor.obj F).obj).ExactAt (n + 1) :=
    (Functor.exactAt_cechComplexFunctor_obj_comp_iff (ULiftHom.equiv (C := C)).inverse U' F.obj
      (fun _ _ ↦ inferInstance) (n + 1)).mpr h
  have hF' (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) (hk : k < n) :
      Subsingleton ((((sheafEquiv J).functor.obj F).H' (k + 1) (∏ᶜ fun j ↦ U' (a j)))) := by
    have h₁ : Subsingleton (Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj
        (∏ᶜ fun j ↦ (ULiftHom.equiv (C := C)).inverse.obj (U' (a j)))) F (k + 1)) := hF m a k hk
    let e := PreservesProduct.iso (ULiftHom.equiv (C := C)).inverse fun j ↦ U' (a j)
    have h₂ := @Equiv.subsingleton _ _ (TauCeti.extAddEquivOfIso
      ((uliftFreeYonedaSheafFunctor.{w} J).mapIso e) (Iso.refl F) (k + 1)).toEquiv h₁
    exact @Equiv.subsingleton _ _
      ((extEquiv F (ULiftHom.objDown (∏ᶜ fun j ↦ U' (a j))) (k + 1)).trans
        (((sheafEquiv J).functor.obj F).H'AddEquivExt (k + 1) _).symm).toEquiv.symm h₂
  let F' := (sheafEquiv J).functor.obj F
  have hx' (i : ι) : (F'.cohomologyPresheaf (n + 1)).map (hT'.from (U' i)).op
      ((F'.H'AddEquivExt (n + 1) _).symm (extEquiv F T (n + 1) x)) = 0 := by
    rw [hT'.hom_ext (hT'.from (U' i)) (ULiftHom.up.map (hT.from (U i))),
      cohomologyPresheaf_map_extEquiv, hx i, map_zero, map_zero]
  exact (eq_zero_iff_H'AddEquivExt_symm_extEquiv_eq_zero F x).2
    (cohomologyPresheaf_eq_zero_of_cechExactAt U' hT' hU' n hF' h' _ hx')

/-- **Local vanishing with lifted coefficients.** Every positive-degree cohomology class of an
object `X` vanishes on the members of some covering sieve of `X`. -/
theorem exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero
    {F : Sheaf J AddCommGrpCat.{max w v}} {X : C} {n : ℕ}
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F (n + 1)) :
    ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map f)).comp x (zero_add _) = 0 := by
  have hS := Sheaf.cohomologyPresheaf_equalizerSieve_zero_mem ((sheafEquiv J).functor.obj F) n
    (U := op (ULiftHom.objUp X)) (extEquiv F X (n + 1) x)
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hS
  refine ⟨_, hS, fun Y f ⟨Z, g, h, hg, hf⟩ ↦ ?_⟩
  let g' : ULiftHom.objDown Z ⟶ X := g.down
  have e : (uliftFreeYonedaSheafFunctor.{w} J).map f =
      (uliftFreeYonedaSheafFunctor.{w} J).map h ≫ (uliftFreeYonedaSheafFunctor.{w} J).map g' := by
    rw [← Functor.map_comp]
    exact congrArg _ hf
  have key : (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map g')).comp x (zero_add _) = 0 :=
    (eq_zero_iff_H'AddEquivExt_symm_extEquiv_eq_zero F _).2
      ((cohomologyPresheaf_map_extEquiv F g' x).symm.trans (hg.trans (map_zero _)))
  rw [e, ← Ext.mk₀_comp_mk₀_assoc, key]
  exact Ext.comp_zero _ _ _ _ _

/-- **Disjoint detection with lifted coefficients.** Let `f i : V i ⟶ X` be a family along which
the sections of every abelian sheaf over `X` are the product of its sections over the `V i`. Then
a positive-degree cohomology class of `X` that vanishes on every `V i` is zero. -/
theorem ext_uliftFreeYonedaSheaf_eq_zero_of_isLimit_restrictions
    {F : Sheaf J AddCommGrpCat.{max w v}} {ι : Type*} {X : C} {V : ι → C} (f : ∀ i, V i ⟶ X)
    (t : ∀ G : Sheaf J AddCommGrpCat.{max w v},
      IsLimit (Fan.mk (G.obj.obj (op X)) fun i ↦ G.obj.map (f i).op))
    {n : ℕ} (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F (n + 1))
    (hx : ∀ i, (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (f i))).comp x
      (zero_add _) = 0) :
    x = 0 := by
  let F' := (sheafEquiv J).functor.obj F
  refine (eq_zero_iff_H'AddEquivExt_symm_extEquiv_eq_zero F x).2
    ((injectiveResolution F').cohomologyPresheaf_eq_zero_of_isLimit_restrictions n
      (fun i ↦ (ULiftHom.up.map (f i) : ULiftHom.objUp (V i) ⟶ ULiftHom.objUp X))
      (fun G ↦ t ((sheafEquiv J).inverse.obj G)) _ fun i ↦ ?_)
  rw [cohomologyPresheaf_map_extEquiv, hx i, map_zero, map_zero]

end TauCeti.CategoryTheory
