/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Completion

/-!
# Analytification of modules

Let `X` be a scheme locally of finite type over `ℂ`, with comparison `φ_X : X^an ⟶ X`. The
analytification of an `𝒪_X`-module `F` is its pullback `F^an = φ_X^* F`, an `𝒪_{X^an}`-module
(`TauCeti.complexSchemeAnalytification.moduleAnalytification`). Its stalk at `x` is
`𝒪_{X^an,x} ⊗ F_{φ_X(x)}`, the tensor product being over `𝒪_{X,φ_X(x)}`
(`TauCeti.SheafOfModules.pullbackStalk_isBaseChange`).

Since the stalk maps `𝒪_{X,φ_X(x)} → 𝒪_{X^an,x}` are faithfully flat
(`TauCeti.complexSchemeAnalytification.faithfullyFlat_stalkMap_comparison`), this functor is exact.
It is also faithful. The image of `φ_X` contains only the closed points of `X`, but `X` is a
Jacobson space, so a section of a sheaf on `X` is determined by its germs at closed points. An exact
faithful functor of abelian categories reflects isomorphisms, zero objects
(`CategoryTheory.Functor.isZero_obj_iff`) and exact sequences
(`CategoryTheory.ShortComplex.exact_map_iff_of_faithful`,
`CategoryTheory.ShortExact.shortExact_map_iff`). None of this needs `F` to be quasi-coherent.

The scheme `X` is locally Noetherian, so its coherent modules are the modules of finite
presentation, and these have analytifications of finite presentation. This gives the functor
`TauCeti.complexSchemeAnalytification.coherentAnalytification` from coherent `𝒪_X`-modules to
`𝒪_{X^an}`-modules of finite presentation, which preserves finite limits, finite colimits and tensor
products, is faithful and reflects isomorphisms. It is not full in general: on the affine line,
multiplication by `exp` is an endomorphism of `𝒪_{X^an}` that does not come from an endomorphism of
`𝒪_X`.

## Main definitions

* `TauCeti.complexSchemeAnalytification.moduleAnalytification X`: the functor `F ↦ F^an` from
  `𝒪_X`-modules to `𝒪_{X^an}`-modules.
* `TauCeti.complexSchemeAnalytification.moduleAnalytificationAdjunction X`: its adjunction with the
  direct image along `φ_X`.
* `TauCeti.complexSchemeAnalytification.moduleAnalytificationUnitIso X`,
  `TauCeti.complexSchemeAnalytification.moduleAnalytificationFreeIso X J`: the isomorphisms
  `(𝒪_X)^an ≅ 𝒪_{X^an}` and `(𝒪_X^(J))^an ≅ 𝒪_{X^an}^(J)`.
* `TauCeti.complexSchemeAnalytification.coherentAnalytification X`: its restriction to modules of
  finite presentation.

## Main results

* The instances saying that `moduleAnalytification X` is braided monoidal, preserves homology and
  finite limits, is a left adjoint, is faithful and reflects isomorphisms.
* `TauCeti.complexSchemeAnalytification.subsingleton_stalk_moduleAnalytification_obj_iff`: the
  support of `F^an` is the preimage of the support of `F`.
* The instances saying that `coherentAnalytification X` is braided monoidal, preserves finite limits
  and finite colimits, is faithful and reflects isomorphisms.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, 1.3 and
  Proposition 1.3.1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  nos. 9 and 12.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (PreservesFiniteColimits PreservesFiniteLimits)
open LocallyRingedSpace.Hom (toRingCatSheafHom)
open TauCeti.AlgebraicGeometry (FinitelyPresentedSheaf)

namespace TauCeti.complexSchemeAnalytification

open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-! ### Analytification of arbitrary modules -/

/-- **Analytification of modules.** The functor sending an `𝒪_X`-module `F` to the
`𝒪_{X^an}`-module `F^an = φ_X^* F`, the pullback along the comparison `φ_X : X^an ⟶ X`.

It is Mathlib's pullback along `toRingCatSheafHom (comparison X).left`
(`moduleAnalytification_eq`), left adjoint to the direct image (`moduleAnalytificationAdjunction`).
The body is exposed because the statements of `moduleAnalytificationAdjunction_eq` and
`moduleAnalytificationUnitIso_hom` typecheck only if `moduleAnalytification X` unfolds to this
pullback. -/
-- The locally ringed space underlying `forgetToLocallyRingedSpace.obj X` is by definition that of
-- the scheme `X.obj.left`, so the `𝒪`-modules of the two are the same.
@[expose] def moduleAnalytification :
    X.obj.left.Modules ⥤ (complexSchemeAnalytification.obj X).obj.left.Modules :=
  let F : (forgetToLocallyRingedSpace.obj X).left.Modules ⥤
      (complexSchemeAnalytification.obj X).obj.left.Modules :=
    SheafOfModules.pullback (toRingCatSheafHom (comparison X).left)
  F

/-- Analytification of modules is the pullback of sheaves of modules along the comparison. -/
theorem moduleAnalytification_eq :
    moduleAnalytification X = SheafOfModules.pullback (toRingCatSheafHom (comparison X).left) :=
  (rfl)

/-- **Analytification of modules is left adjoint to the direct image** along the comparison
`φ_X : X^an ⟶ X`. Its unit `F ⟶ φ_{X,*} F^an` sends a section of `F` to its analytification. -/
def moduleAnalytificationAdjunction :
    moduleAnalytification X ⊣
      (_root_.SheafOfModules.pushforward (toRingCatSheafHom (comparison X).left) :
        (complexSchemeAnalytification.obj X).obj.left.Modules ⥤
          (forgetToLocallyRingedSpace.obj X).left.Modules) :=
  _root_.SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (comparison X).left)

/-- The adjunction of analytification and direct image is Mathlib's adjunction of pullback and
pushforward. -/
theorem moduleAnalytificationAdjunction_eq :
    moduleAnalytificationAdjunction X = _root_.SheafOfModules.pullbackPushforwardAdjunction
      (toRingCatSheafHom (comparison X).left) :=
  (rfl)

/-- The stalk maps of the comparison, as a morphism of ringed spaces, are faithfully flat. -/
theorem faithfullyFlat_ringStalkMap_comparison
    (x : (complexSchemeAnalytification.obj X).obj.left) :
    (SheafOfModules.ringStalkMap (toRingCatSheafHom (comparison X).left) x).hom.FaithfullyFlat := by
  rw [LocallyRingedSpace.Hom.ringStalkMap_toRingCatSheafHom]
  exact faithfullyFlat_stalkMap_comparison X x

instance isLeftAdjoint_moduleAnalytification : (moduleAnalytification X).IsLeftAdjoint :=
  (moduleAnalytificationAdjunction X).isLeftAdjoint

instance additive_moduleAnalytification : (moduleAnalytification X).Additive :=
  SheafOfModules.additive_pullback (toRingCatSheafHom (comparison X).left)

/-- Analytification of modules is compatible with tensor products. -/
instance braidedModuleAnalytification : (moduleAnalytification X).Braided :=
  SheafOfModules.pullbackBraided (toRingCatSheafHom (comparison X).left)

/-- **Analytification of modules is exact**: it preserves homology. -/
instance preservesHomology_moduleAnalytification : (moduleAnalytification X).PreservesHomology :=
  SheafOfModules.preservesHomology_pullback_of_flat (toRingCatSheafHom (comparison X).left)
    fun x ↦ (faithfullyFlat_ringStalkMap_comparison X x).flat

/-- Analytification of modules is left exact. -/
instance preservesFiniteLimits_moduleAnalytification :
    PreservesFiniteLimits (moduleAnalytification X) :=
  SheafOfModules.preservesFiniteLimits_pullback_of_flat (toRingCatSheafHom (comparison X).left)
    fun x ↦ (faithfullyFlat_ringStalkMap_comparison X x).flat

/-- **Analytification of modules is faithful.** -/
instance faithful_moduleAnalytification : (moduleAnalytification X).Faithful where
  map_injective h := by
    -- The space underlying `forgetToLocallyRingedSpace.obj X` is by definition that of the scheme
    -- `X.obj.left`. This is used here and for `range_comparison_base` below, which is about the
    -- closed points of `X.obj.left`.
    have : JacobsonSpace (forgetToLocallyRingedSpace.obj X).left.toPresheafedSpace :=
      LocallyOfFiniteType.jacobsonSpace X.obj.hom
    refine (SheafOfModules.jointlyFaithful_pullback_of_faithfullyFlat_closedPoints
      (fun _ : Unit ↦ toRingCatSheafHom (comparison X).left) fun y hy ↦ ?_).map_injective fun _ ↦ h
    obtain ⟨x, rfl⟩ := (range_comparison_base (X := X)).ge hy
    exact ⟨(), x, rfl, faithfullyFlat_ringStalkMap_comparison X x⟩

/-- **The support of the analytification.** The stalk of `F^an` at `x` vanishes if and only if the
stalk of `F` at the image of `x` in `X` does. -/
theorem subsingleton_stalk_moduleAnalytification_obj_iff (F : X.obj.left.Modules)
    (x : (complexSchemeAnalytification.obj X).obj.left) :
    Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (X := (complexSchemeAnalytification.obj X).obj.left.carrier)
        ((moduleAnalytification X).obj F).val.presheaf x) ↔
      Subsingleton (F.presheaf.stalk ((comparison X).left.base x)) :=
  SheafOfModules.subsingleton_stalk_pullback_iff_of_faithfullyFlat
    (toRingCatSheafHom (comparison X).left) F x (faithfullyFlat_ringStalkMap_comparison X x)

/-- The analytification of the structure sheaf of `X` is the structure sheaf of `X^an`. -/
def moduleAnalytificationUnitIso :
    (moduleAnalytification X).obj (_root_.SheafOfModules.unit X.obj.left.ringCatSheaf) ≅
      _root_.SheafOfModules.unit (complexSchemeAnalytification.obj X).obj.left.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitIso (toRingCatSheafHom (comparison X).left)

/-- The identification `(𝒪_X)^an ≅ 𝒪_{X^an}` is Mathlib's canonical comparison
`SheafOfModules.pullbackObjUnitToUnit`, which sends the pullback of a function on `X` to its
composite with `φ_X` (`SheafOfModules.pullbackObjUnitToUnit_val_app_unit_app`). -/
theorem moduleAnalytificationUnitIso_hom :
    (moduleAnalytificationUnitIso X).hom =
      _root_.SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom (comparison X).left) :=
  (rfl)

/-- The unit map `(𝒪_X)^an ⟶ 𝒪_{X^an}` of the monoidal structure on analytification is
`moduleAnalytificationUnitIso`. -/
@[simp]
theorem η_moduleAnalytification :
    Functor.OplaxMonoidal.η (moduleAnalytification X) = (moduleAnalytificationUnitIso X).hom :=
  SheafOfModules.pullback_η (toRingCatSheafHom (comparison X).left)

/-- The unit map `𝒪_{X^an} ⟶ (𝒪_X)^an` of the monoidal structure on analytification is the inverse
of `moduleAnalytificationUnitIso`. -/
@[simp]
theorem ε_moduleAnalytification :
    Functor.LaxMonoidal.ε (moduleAnalytification X) = (moduleAnalytificationUnitIso X).inv :=
  SheafOfModules.pullback_ε (toRingCatSheafHom (comparison X).left)

/-- The analytification of the free `𝒪_X`-module on `J` is the free `𝒪_{X^an}`-module on `J`. -/
def moduleAnalytificationFreeIso (J : Type u) :
    (moduleAnalytification X).obj (_root_.SheafOfModules.free (R := X.obj.left.ringCatSheaf) J) ≅
      _root_.SheafOfModules.free J :=
  _root_.SheafOfModules.pullbackObjFreeIso (toRingCatSheafHom (comparison X).left) J

/-- The identification of the analytification of a free module sends the analytification of the
inclusion of the summand `j` to the inclusion of the summand `j`. -/
@[reassoc (attr := simp)]
theorem map_ιFree_comp_moduleAnalytificationFreeIso_hom {J : Type u} (j : J) :
    (moduleAnalytification X).map
        (_root_.SheafOfModules.ιFree (R := X.obj.left.ringCatSheaf) j) ≫
        (moduleAnalytificationFreeIso X J).hom =
      (moduleAnalytificationUnitIso X).hom ≫ _root_.SheafOfModules.ιFree j :=
  _root_.SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
    (toRingCatSheafHom (comparison X).left) j

variable {X}

/-- The analytification of a module of finite type is of finite type. -/
instance isFiniteType_moduleAnalytification_obj (F : X.obj.left.Modules) [hF : F.IsFiniteType] :
    ((moduleAnalytification X).obj F).IsFiniteType :=
  SheafOfModules.isFiniteType_pullback (toRingCatSheafHom (comparison X).left) F (hG := hF)

/-- The analytification of a module of finite presentation is of finite presentation. -/
instance isFinitePresentation_moduleAnalytification_obj (F : X.obj.left.Modules)
    [hF : F.IsFinitePresentation] : ((moduleAnalytification X).obj F).IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_pullback (toRingCatSheafHom (comparison X).left) F (hG := hF)

/-! ### Analytification of coherent modules -/

variable (X)

/-- **Coherent analytification.** The functor `F ↦ F^an` from coherent `𝒪_X`-modules, that is
modules of finite presentation on the locally Noetherian scheme `X`, to `𝒪_{X^an}`-modules of finite
presentation. -/
-- `@[expose]` is forced by dependent typing, as for `FinitelyPresentedSheaf.pullback`: otherwise
-- `coherentAnalytification_map_hom` does not typecheck.
@[expose] def coherentAnalytification :
    FinitelyPresentedSheaf X.obj.left ⥤ (_root_.SheafOfModules.isFinitePresentation
      (complexSchemeAnalytification.obj X).obj.left.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (FinitelyPresentedSheaf.toModules X.obj.left ⋙ moduleAnalytification X)
    fun F ↦ isFinitePresentation_moduleAnalytification_obj
      ((FinitelyPresentedSheaf.toModules X.obj.left).obj F)

/-- Forgetting finite presentation gives the analytification of modules. -/
theorem coherentAnalytification_comp_ι :
    coherentAnalytification X ⋙ (_root_.SheafOfModules.isFinitePresentation
        (complexSchemeAnalytification.obj X).obj.left.ringCatSheaf).ι =
      FinitelyPresentedSheaf.toModules X.obj.left ⋙ moduleAnalytification X :=
  (rfl)

@[simp]
theorem coherentAnalytification_obj_obj (F : FinitelyPresentedSheaf X.obj.left) :
    ((coherentAnalytification X).obj F).obj =
      (moduleAnalytification X).obj ((FinitelyPresentedSheaf.toModules X.obj.left).obj F) :=
  (rfl)

@[simp]
theorem coherentAnalytification_map_hom {F G : FinitelyPresentedSheaf X.obj.left} (f : F ⟶ G) :
    ((coherentAnalytification X).map f).hom =
      (moduleAnalytification X).map ((FinitelyPresentedSheaf.toModules X.obj.left).map f) :=
  (rfl)

instance additive_coherentAnalytification : (coherentAnalytification X).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

/-- **Coherent analytification is left exact.** Kernels of morphisms of coherent `𝒪_X`-modules are
computed in all `𝒪_X`-modules, since `X` is locally Noetherian. -/
instance preservesFiniteLimits_coherentAnalytification :
    PreservesFiniteLimits (coherentAnalytification X) :=
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  inferInstanceAs (PreservesFiniteLimits (ObjectProperty.lift _ _ _))

/-- **Coherent analytification is right exact.** -/
instance preservesFiniteColimits_coherentAnalytification :
    PreservesFiniteColimits (coherentAnalytification X) :=
  inferInstanceAs (PreservesFiniteColimits (ObjectProperty.lift _ _ _))

/-- **Coherent analytification is compatible with tensor products.** The tensor product of modules
of finite presentation is that of the underlying modules, and the comparison isomorphisms are those
of `moduleAnalytification X`. -/
-- `FinitelyPresentedSheaf.toModules` is by definition the inclusion of the full subcategory, so
-- `coherentAnalytification X` is the lift of the composite written here.
instance braidedCoherentAnalytification : (coherentAnalytification X).Braided :=
  ObjectProperty.braidedLift _
    ((Scheme.Modules.isFinitePresentation X.obj.left).ι ⋙ moduleAnalytification X) _

/-- The unit map `𝒪_{X^an} ⟶ (𝒪_X)^an` of coherent analytification is that of the analytification
of modules. -/
@[simp]
theorem ε_coherentAnalytification_hom :
    (Functor.LaxMonoidal.ε (coherentAnalytification X)).hom =
      Functor.LaxMonoidal.ε (moduleAnalytification X) :=
  ObjectProperty.lift_ι_comp_ε_hom _ (Scheme.Modules.isFinitePresentation X.obj.left)
    (moduleAnalytification X) _

/-- The unit map `(𝒪_X)^an ⟶ 𝒪_{X^an}` of coherent analytification is that of the analytification
of modules. -/
@[simp]
theorem η_coherentAnalytification_hom :
    (Functor.OplaxMonoidal.η (coherentAnalytification X)).hom =
      Functor.OplaxMonoidal.η (moduleAnalytification X) :=
  ObjectProperty.lift_ι_comp_η_hom _ (Scheme.Modules.isFinitePresentation X.obj.left)
    (moduleAnalytification X) _

/-- The tensor comparison `F^an ⊗ G^an ⟶ (F ⊗ G)^an` of coherent analytification is that of the
analytification of modules. -/
@[simp]
theorem μ_coherentAnalytification_hom (F G : FinitelyPresentedSheaf X.obj.left) :
    (Functor.LaxMonoidal.μ (coherentAnalytification X) F G).hom =
      Functor.LaxMonoidal.μ (moduleAnalytification X)
        ((FinitelyPresentedSheaf.toModules X.obj.left).obj F)
        ((FinitelyPresentedSheaf.toModules X.obj.left).obj G) :=
  ObjectProperty.lift_ι_comp_μ_hom _ (Scheme.Modules.isFinitePresentation X.obj.left)
    (moduleAnalytification X) _ F G

/-- The inverse tensor comparison `(F ⊗ G)^an ⟶ F^an ⊗ G^an` of coherent analytification is that of
the analytification of modules. -/
@[simp]
theorem δ_coherentAnalytification_hom (F G : FinitelyPresentedSheaf X.obj.left) :
    (Functor.OplaxMonoidal.δ (coherentAnalytification X) F G).hom =
      Functor.OplaxMonoidal.δ (moduleAnalytification X)
        ((FinitelyPresentedSheaf.toModules X.obj.left).obj F)
        ((FinitelyPresentedSheaf.toModules X.obj.left).obj G) :=
  ObjectProperty.lift_ι_comp_δ_hom _ (Scheme.Modules.isFinitePresentation X.obj.left)
    (moduleAnalytification X) _ F G

/-- **Coherent analytification is faithful.** -/
instance faithful_coherentAnalytification : (coherentAnalytification X).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

/-- **Coherent analytification reflects isomorphisms**: a morphism of coherent `𝒪_X`-modules is an
isomorphism if its analytification is. -/
instance reflectsIsomorphisms_coherentAnalytification :
    (coherentAnalytification X).ReflectsIsomorphisms :=
  have : (coherentAnalytification X ⋙ (_root_.SheafOfModules.isFinitePresentation
      (complexSchemeAnalytification.obj X).obj.left.ringCatSheaf).ι).ReflectsIsomorphisms := by
    rw [coherentAnalytification_comp_ι]
    infer_instance
  reflectsIsomorphisms_of_comp _ (_root_.SheafOfModules.isFinitePresentation
    (complexSchemeAnalytification.obj X).obj.left.ringCatSheaf).ι

end TauCeti.complexSchemeAnalytification
