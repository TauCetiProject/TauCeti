/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Flat
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Projective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Cover
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import TauCeti.CategoryTheory.Monoidal.Limits
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Flatness of free module sheaves on representables

Let `R` be a sheaf of commutative rings on a small site. A sheaf of `R`-modules `M` is flat when
`M ⊗ -` is an exact functor, that is, when `tensorLeft M` preserves finite limits; this is the
condition Mathlib's `Module.Flat.iff_preservesFiniteLimits_tensorLeft` gives for modules.

The tensor product of sheaves of modules is the sheafification of the sectionwise tensor product,
and sheafification is exact. Hence if tensoring with a presheaf of modules `P` preserves
monomorphisms, so does tensoring with its sheafification
(`PresheafOfModules.preservesMonomorphisms_tensorLeft_sheafification_obj`). Tensoring with a sheaf
of modules is right exact, since it has a right adjoint, so preserving monomorphisms already makes
it exact (`CategoryTheory.Functor.preservesFiniteLimits_of_preservesMonomorphisms`, for any right
exact functor between abelian categories).
Hence the sheafification of a sectionwise flat presheaf of modules is flat
(`PresheafOfModulesOfCommRing.preservesFiniteLimits_tensorLeft_sheafification_obj_of_flat`),
in particular that of a projective presheaf of modules
(`PresheafOfModules.preservesFiniteLimits_tensorLeft_sheafification_obj_of_projective`).

Applied to the free presheaf of modules on a presheaf of sets, which is sectionwise free, this
shows that its sheafification is flat
(`PresheafOfModules.preservesFiniteLimits_tensorLeft_sheafification_free_obj`). In particular the
free module sheaf `SheafOfModules.freeYonedaFunctor R U` on an object `U` of
the site, the extension by zero `j_{U!} R|_U` of the structure sheaf, is flat
(`SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj`). Together with the
fact that these sheaves form a separating family (`SheafOfModules.isSeparating_freeYonedaFunctor`),
they provide flat generators of the category of sheaves of modules, from which flat resolutions
of complexes of sheaves of modules are built.

Free module sheaves on arbitrary bases are also flat
(`TauCeti.SheafOfModules.preservesFiniteLimits_tensorLeft_free`): they are coproducts of the
tensor unit, and coproducts of sheaves of modules are exact. For the same reason the canonical
cover of a sheaf of modules by free module sheaves on objects of the site is flat
(`SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaCover`).

## References

* The Stacks Project, Modules on Sites, Section 18.28 (flat modules), in particular
  Lemma 18.28.7 (Tag 03EV).
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R : Sheaf J CommRingCat.{u}}

open TauCeti.SheafOfModules

namespace PresheafOfModules

/-- If tensoring with a presheaf of modules `P` preserves monomorphisms, then so does tensoring
with its sheafification. -/
lemma preservesMonomorphisms_tensorLeft_sheafification_obj
    (P : PresheafOfModules.{u} (ringCatSheaf R).obj) [(tensorLeft P).PreservesMonomorphisms] :
    (tensorLeft ((sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj P)).PreservesMonomorphisms
    where
  preserves {M N} f _ := by
    let a := sheafification.{u} (𝟙 (ringCatSheaf R).obj)
    -- Up to the identifications `a.obj M.val ≅ M` and the tensor map of the monoidal functor
    -- `a`, the morphism `a.obj P ◁ f` is the sheafification of `P ◁ f.val`.
    let e : a.obj P ⊗ N ⟶ a.obj (P ⊗ N.val) :=
      (a.obj P ◁ (sheafificationIso _ N).inv) ≫ Functor.LaxMonoidal.μ a P N.val
    have hfac : (a.obj P ◁ f) ≫ e =
        ((a.obj P ◁ (sheafificationIso _ M).inv) ≫ Functor.LaxMonoidal.μ a P M.val) ≫
          a.map (P ◁ f.val) := by
      rw [← whiskerLeft_comp_assoc, sheafificationIso_inv_naturality, whiskerLeft_comp_assoc,
        Category.assoc, Functor.LaxMonoidal.μ_natural_right]
    have : Mono f.val := (SheafOfModules.forget _).map_mono f
    have : Mono (P ◁ f.val) := (tensorLeft P).map_mono f.val
    have : Mono ((a.obj P ◁ f) ≫ e) := by
      rw [hfac]
      infer_instance
    -- The goal `Mono ((tensorLeft (a.obj P)).map f)` is stated through `tensorLeft`.
    exact (mono_of_mono _ e : Mono (a.obj P ◁ f))

end PresheafOfModules

namespace PresheafOfModulesOfCommRing

/-- The sheafification of a presheaf of modules whose modules of sections are all flat is a flat
sheaf of modules: tensoring with it is exact. -/
instance preservesFiniteLimits_tensorLeft_sheafification_obj_of_flat
    (P : PresheafOfModulesOfCommRing.{u} R.obj) [∀ X, Module.Flat (R.obj.obj X) (P.obj X)] :
    PreservesFiniteLimits (tensorLeft
      ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj P)) := by
  -- The underlying presheaf of rings of `ringCatSheaf R` is `R.obj ⋙ forget₂ _ _` by definition,
  -- so presheaves of modules over it are `PresheafOfModulesOfCommRing R.obj`, with the same
  -- sectionwise tensor product.
  have : (tensorLeft (C := PresheafOfModules.{u} (ringCatSheaf R).obj) P).PreservesMonomorphisms :=
    inferInstanceAs (tensorLeft P).PreservesMonomorphisms
  have := PresheafOfModules.preservesMonomorphisms_tensorLeft_sheafification_obj (R := R) P
  -- Tensoring with a sheaf of modules is a left adjoint, hence right exact.
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

end PresheafOfModulesOfCommRing

namespace PresheafOfModules

/-- The sheafification of a projective presheaf of modules is a flat sheaf of modules: tensoring
with it is exact. -/
instance preservesFiniteLimits_tensorLeft_sheafification_obj_of_projective
    (P : PresheafOfModules.{u} (ringCatSheaf R).obj) [Projective P] :
    PreservesFiniteLimits (tensorLeft ((sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj P)) :=
  -- the projectivity of `P` is stated in `PresheafOfModules (ringCatSheaf R).obj`, whose ring
  -- presheaf is by definition `R.obj ⋙ forget₂ _ _`, so it is passed explicitly to the
  -- statement over `PresheafOfModulesOfCommRing R.obj`
  have (X : Cᵒᵖ) : Module.Flat (R.obj.obj X) (PresheafOfModulesOfCommRing.obj P X) :=
    @PresheafOfModulesOfCommRing.flat_obj_of_projective _ _ R.obj P ‹_› X
  PresheafOfModulesOfCommRing.preservesFiniteLimits_tensorLeft_sheafification_obj_of_flat (R := R) P

end PresheafOfModules

namespace PresheafOfModules

/-- The sheafification of the free presheaf of modules on a presheaf of sets is a flat sheaf of
modules: tensoring with it is exact. -/
instance preservesFiniteLimits_tensorLeft_sheafification_free_obj (F : Cᵒᵖ ⥤ Type u) :
    PreservesFiniteLimits (tensorLeft ((sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj
      ((free (ringCatSheaf R).obj).obj F))) := by
  -- the free presheaf of modules `freeObj F` is sectionwise free over the rings of sections of
  -- `R`; it is read over `R.obj ⋙ forget₂ _ _`, the underlying presheaf of rings of
  -- `ringCatSheaf R` by definition.
  rw [free_obj]
  exact PresheafOfModulesOfCommRing.preservesFiniteLimits_tensorLeft_sheafification_obj_of_flat
    (freeObj F)

end PresheafOfModules

namespace SheafOfModules

/-- A free sheaf of modules is flat, with no finiteness assumption on its basis. -/
instance _root_.TauCeti.SheafOfModules.preservesFiniteLimits_tensorLeft_free (I : Type u) :
    PreservesFiniteLimits (tensorLeft (free (R := ringCatSheaf R) I)) := by
  have : PreservesFiniteLimits (tensorLeft (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :=
    inferInstanceAs (PreservesFiniteLimits (tensorUnitLeft _))
  exact (isColimitFreeCofan I).preservesFiniteLimits_tensorLeft fun _ ↦
    (inferInstance : PreservesFiniteLimits (tensorLeft (𝟙_ _)))

/-- The free module sheaf on an object `U` of the site is flat: tensoring with it is exact. -/
instance preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj (U : C) :
    PreservesFiniteLimits (tensorLeft ((freeYonedaFunctor (ringCatSheaf R)).obj U)) := by
  rw [freeYonedaFunctor_obj]
  infer_instance

/-- The canonical cover `M.freeYonedaCover` of a sheaf of modules by free module sheaves on
objects of the site is flat, as a coproduct of flat sheaves of modules. -/
instance preservesFiniteLimits_tensorLeft_freeYonedaCover
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    PreservesFiniteLimits (tensorLeft M.freeYonedaCover) :=
  (coproductIsCoproduct _).preservesFiniteLimits_tensorLeft fun s ↦
    preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj s.as.1

end SheafOfModules
