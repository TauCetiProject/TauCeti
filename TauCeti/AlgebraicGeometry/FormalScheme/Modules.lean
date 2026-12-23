/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
public import TauCeti.Topology.Sheaves.Functors

/-!
# Sheaves of modules and coherent modules on a formal scheme

An `𝒪_X`-module on a formal scheme `X` is a sheaf of modules over its structure sheaf of rings
(`TauCeti.FormalScheme.Modules`), so that `X.Modules` is an abelian category, and the ideal sheaves
of `X` (`TauCeti.FormalScheme.IdealSheafData`) are the submodules of its unit object, the structure
sheaf. An `𝒪_X`-module is *coherent* when it is locally finitely presented, and
`TauCeti.FormalScheme.Coh X` is the full subcategory of coherent `𝒪_X`-modules. The structure sheaf
of a locally noetherian formal scheme is a coherent sheaf of rings (EGA I, Ch. I, 10.10.3), so
there the locally finitely presented modules are the coherent modules in the sense of EGA I, Ch. 0,
§5.3. The structure sheaf and the zero module are coherent, and coherent modules are closed under
binary products (direct sums) and tensor products, so `Coh X` is a monoidal category with a zero
object and binary products.

No topology on sections is part of the data, and coherence is a condition on the module, not a
choice of presentation. On a locally noetherian formal scheme with ideal of definition `𝒥`, EGA I,
Ch. I, 10.10 shows that the sections of a coherent module are
`Γ(U, F) = lim_n Γ(U, F ⊗ 𝒪_X ⧸ 𝒥 ^ (n + 1))`, so that a topology is recovered from the ideals of
definition as for `𝒪_X` itself; this file does not prove that description.

A morphism `f : X ⟶ Y` of formal schemes gives a morphism of sheaves of rings
`𝒪_Y → f_* 𝒪_X` (`TauCeti.FormalScheme.toRingCatSheafHom`), hence a direct image functor
`TauCeti.FormalScheme.Modules.pushforward f : X.Modules ⥤ Y.Modules`, whose sections over an open
`U` of `Y` are the sections over `f⁻¹ U` with scalars restricted along `𝒪_Y(U) → 𝒪_X(f⁻¹ U)`, and
an inverse image functor `TauCeti.FormalScheme.Modules.pullback f`, its left adjoint. Both are
compatible with identities and composition, and the inverse image of the structure sheaf is the
structure sheaf. These constructions follow Mathlib's `AlgebraicGeometry.Scheme.Modules` for
schemes, and specialise Mathlib's `SheafOfModules.pushforward` and `SheafOfModules.pullback`.

An ordinary scheme `S`, regarded as a formal scheme, has the same `𝒪`-modules as `S`
(`AlgebraicGeometry.Scheme.toFormalSchemeModulesEquiv`) and the same coherent modules, the finitely
presented `𝒪_S`-modules (`AlgebraicGeometry.Scheme.toFormalSchemeCohEquiv`), and direct and inverse
images along morphisms of schemes are the same functors (`Modules.pushforward_ofScheme_map`,
`Modules.pullback_ofScheme_map`).

## Main definitions

* `TauCeti.FormalScheme.Modules X`: the abelian category of `𝒪_X`-modules.
* `TauCeti.FormalScheme.Coh X`: the full subcategory of coherent `𝒪_X`-modules.
* `TauCeti.FormalScheme.Modules.pushforward f`, `TauCeti.FormalScheme.Modules.pullback f`: direct
  and inverse image along a morphism of formal schemes, with
  `TauCeti.FormalScheme.Modules.pullbackPushforwardAdjunction f`.
* `TauCeti.FormalScheme.Modules.pullbackObjUnitIso f`: `f^* 𝒪_Y ≅ 𝒪_X`, the site-level
  `TauCeti.SheafOfModules.pullbackObjUnitIso` applied to `toRingCatSheafHom f`.
* `AlgebraicGeometry.Scheme.toFormalSchemeModulesEquiv`,
  `AlgebraicGeometry.Scheme.toFormalSchemeCohEquiv`: the comparison with modules on schemes.
* `TauCeti.FormalScheme.Modules.sectionsFunctor X U`,
  `TauCeti.FormalScheme.Modules.stalkFunctor X x`: the sections over an open `U` and the stalk at a
  point `x`, as functors to modules over the commutative rings `Γ(U, 𝒪_X)` and `𝒪_{X,x}`. The germ
  and restriction maps between them are `SheafOfModules.germ` and `SheafOfModules.res`.

* `TauCeti.FormalScheme.Spf.basicOpenSectionsFunctor A f`: the sections over the basic open `D(f)`
  of `Spf A`, as a functor to modules over the completed localisation `A_{f}`. The restriction maps
  are semilinear (`TauCeti.FormalScheme.Spf.basicOpenRes`).

## Main results

* `TauCeti.FormalScheme.Modules.preservesFiniteLimits_pullback_of_flat`: inverse image along a
  morphism with flat stalk maps preserves finite limits.
* `TauCeti.FormalScheme.Modules.isFinitePresentation_pullback_obj_of_presentation`: the inverse
  image of a module with a finite global presentation is coherent.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 4.3 and 5.3, and
  Ch. I, 10.10.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- The structure sheaf of a formal scheme, as a sheaf of (not necessarily commutative) rings, the
coefficients of sheaves of modules. -/
abbrev ringCatSheaf (X : FormalScheme.{u}) : TopCat.Sheaf RingCat.{u} X.carrier :=
  TauCeti.SheafOfModules.ringCatSheaf X.sheaf

/-- The abelian category of `𝒪_X`-modules on a formal scheme `X`: sheaves of modules over its
structure sheaf. The ideal sheaves of `X` are the submodules of the structure sheaf
`SheafOfModules.unit X.ringCatSheaf`. -/
abbrev Modules (X : FormalScheme.{u}) : Type (u + 1) :=
  SheafOfModules.{u} X.ringCatSheaf

/-- The **coherent** `𝒪_X`-modules on a formal scheme `X`: the full subcategory of the
`𝒪_X`-modules that are locally finitely presented. On a locally noetherian formal scheme, whose
structure sheaf is a coherent sheaf of rings, these are the coherent modules of EGA I, Ch. I,
10.10. -/
abbrev Coh (X : FormalScheme.{u}) : Type (u + 1) :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).FullSubcategory

/-- The inclusion of the coherent `𝒪_X`-modules into all `𝒪_X`-modules. -/
abbrev Coh.ι (X : FormalScheme.{u}) : X.Coh ⥤ X.Modules :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι

/-- The underlying `𝒪_X`-module of a coherent module is finitely presented. -/
instance (F : X.Coh) : F.obj.IsFinitePresentation :=
  F.property

/-- The structure sheaf `𝒪_X` is coherent: it is the unit of the monoidal category `Coh X`. -/
instance isFinitePresentation_unit (X : FormalScheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_unit

/-- The zero `𝒪_X`-module is coherent, so `Coh X` has a zero object. This is
`TauCeti.SheafOfModules.containsZero_isFinitePresentation`, which instance search does not find on
its own because it cannot solve for the universe levels of the site. -/
instance containsZero_isFinitePresentation (X : FormalScheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).ContainsZero :=
  TauCeti.SheafOfModules.containsZero_isFinitePresentation.{u, u, u}

/-- The direct sum of two coherent `𝒪_X`-modules is coherent, so `Coh X` has binary products. This
is `TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFinitePresentation`, which instance search
does not find on its own because it cannot solve for the universe levels of the site. -/
instance isClosedUnderBinaryProducts_isFinitePresentation (X : FormalScheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderBinaryProducts :=
  TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFinitePresentation.{u, u, u}

/-! ### Direct and inverse images -/

/-- The morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X` of a morphism `f : X ⟶ Y` of formal schemes:
on an open `U` of `Y` it is the ring homomorphism `𝒪_Y(U) → 𝒪_X(f⁻¹ U)` of `f`. -/
@[expose] def toRingCatSheafHom (f : X ⟶ Y) :
    Y.ringCatSheaf ⟶ ((Opens.map f.hom.base).sheafPushforwardContinuous _ _ _).obj
      X.ringCatSheaf where
  hom := Functor.whiskerRight f.hom.c _

@[simp]
theorem toRingCatSheafHom_hom_app (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    (toRingCatSheafHom f).hom.app U = (forget₂ CommRingCat RingCat).map (f.hom.c.app U) :=
  (rfl)

/-- The stalk maps of a morphism of formal schemes, viewed as a morphism of ringed spaces through
`toRingCatSheafHom`, are the stalk maps of the underlying morphism of locally ringed spaces. -/
@[simp]
theorem ringStalkMap_toRingCatSheafHom (f : X ⟶ Y) (x : X.carrier) :
    TauCeti.SheafOfModules.ringStalkMap (toRingCatSheafHom f) x = f.hom.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, TauCeti.SheafOfModules.ringStalkMap_germ]
  exact (LocallyRingedSpace.stalkMap_germ_apply f.hom U x hx r).symm

/-- The pushforward of presheaves of modules along `𝒪_Y → f_* 𝒪_X` has a left adjoint. This is
Mathlib's instance for pushforwards along a morphism `S ⟶ F.op ⋙ R` of presheaves of rings, which
instance search does not find here because the target of `toRingCatSheafHom f` only unfolds to
that form. -/
instance isRightAdjoint_presheafPushforward (f : X ⟶ Y) :
    (PresheafOfModules.pushforward.{u} (toRingCatSheafHom f).hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top (toRingCatSheafHom f).hom)

namespace Modules

variable (X) in
/-- The sections over an open `U` of a formal scheme `X`, as a functor from `𝒪_X`-modules to
`Γ(U, 𝒪_X)`-modules. This is `SheafOfModules.openSectionsFunctor` for the structure sheaf. -/
noncomputable abbrev sectionsFunctor (U : Opens X.toTopCat) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.obj (op U)) :=
  SheafOfModules.openSectionsFunctor X.sheaf U

variable (X) in
/-- The stalk at a point `x` of a formal scheme `X`, as a functor from `𝒪_X`-modules to
`𝒪_{X,x}`-modules. This is `SheafOfModules.stalkFunctor` for the structure sheaf. -/
noncomputable abbrev stalkFunctor (x : X.toTopCat) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  SheafOfModules.stalkFunctor X.sheaf x

/-- Taking sections over an open is additive. Instance search does not find this from the general
statement, as it does not unfold `X.sheaf` to `X.presheaf`. -/
instance additive_sectionsFunctor (U : Opens X.toTopCat) : (sectionsFunctor X U).Additive :=
  SheafOfModules.additive_openSectionsFunctor X.sheaf U

/-- Taking sections over an open is left exact. -/
instance preservesFiniteLimits_sectionsFunctor (U : Opens X.toTopCat) :
    PreservesFiniteLimits (sectionsFunctor X U) :=
  SheafOfModules.preservesFiniteLimits_openSectionsFunctor X.sheaf U

/-- Taking stalks at a point is additive. -/
instance additive_stalkFunctor (x : X.toTopCat) : (stalkFunctor X x).Additive :=
  SheafOfModules.additive_stalkFunctor X.sheaf x

section Functorial

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The direct image `f_*` of `𝒪_X`-modules along a morphism `f : X ⟶ Y` of formal schemes. -/
@[expose] noncomputable def pushforward : X.Modules ⥤ Y.Modules :=
  SheafOfModules.pushforward (toRingCatSheafHom f)

/-- The direct image of `𝒪_X`-modules is Mathlib's direct image of sheaves of modules along the
morphism of ring sheaves `toRingCatSheafHom f`. -/
theorem pushforward_eq : pushforward f = SheafOfModules.pushforward (toRingCatSheafHom f) :=
  (rfl)

/-- The sections of the direct image `f_* M` over an open `U` of `Y` are the sections of `M` over
`f⁻¹ U`, with scalars restricted along the ring homomorphism `𝒪_Y(U) → 𝒪_X(f⁻¹ U)` of `f`. -/
@[simp]
theorem pushforward_obj_val_obj (M : X.Modules) (U : Opens Y) :
    ((pushforward f).obj M).val.obj (op U) =
      (ModuleCat.restrictScalars ((toRingCatSheafHom f).hom.app (op U)).hom).obj
        (M.val.obj (op ((Opens.map f.hom.base).obj U))) :=
  (rfl)

/-- The restriction maps of the direct image `f_* M`, as maps of abelian groups, are those of `M`
between the preimages under `f`. -/
@[simp]
theorem pushforward_obj_val_presheaf_map (M : X.Modules) {U V : Opens Y} (i : U ⟶ V) :
    ((pushforward f).obj M).val.presheaf.map i.op =
      M.val.presheaf.map ((Opens.map f.hom.base).map i).op :=
  (rfl)

@[simp]
theorem pushforward_map_val_app (φ : M ⟶ N) (U : Opens Y) :
    ((pushforward f).map φ).val.app (op U) =
      (ModuleCat.restrictScalars ((toRingCatSheafHom f).hom.app (op U)).hom).map
        (φ.val.app (op ((Opens.map f.hom.base).obj U))) :=
  (rfl)

/-- The inverse image `f^*` of `𝒪_Y`-modules along a morphism `f : X ⟶ Y` of formal schemes: the
left adjoint of the direct image `f_*`. -/
@[expose] noncomputable def pullback : Y.Modules ⥤ X.Modules :=
  SheafOfModules.pullback (toRingCatSheafHom f)

/-- The inverse image of `𝒪_Y`-modules is Mathlib's inverse image of sheaves of modules along the
morphism of ring sheaves `toRingCatSheafHom f`. -/
theorem pullback_eq : pullback f = SheafOfModules.pullback (toRingCatSheafHom f) :=
  (rfl)

/-- The inverse image `f^*` is left adjoint to the direct image `f_*`. -/
noncomputable def pullbackPushforwardAdjunction : pullback f ⊣ pushforward f :=
  SheafOfModules.pullbackPushforwardAdjunction _

instance : (pullback f).IsLeftAdjoint := (pullbackPushforwardAdjunction f).isLeftAdjoint

instance : (pushforward f).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint

section

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

instance : (pushforward f).Additive := Functor.additive_of_preservesBinaryBiproducts _

instance : (pullback f).Additive := Functor.additive_of_preservesBinaryBiproducts _

end

variable (X) in
/-- The direct image along the identity is the identity functor. -/
noncomputable def pushforwardId : pushforward (𝟙 X) ≅ 𝟭 _ :=
  SheafOfModules.pushforwardId _

@[simp]
theorem pushforwardId_hom_app_val_app (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    ((pushforwardId X).hom.app M).val.app U = 𝟙 _ :=
  (rfl)

@[simp]
theorem pushforwardId_inv_app_val_app (M : X.Modules) (U : (Opens X)ᵒᵖ) :
    ((pushforwardId X).inv.app M).val.app U = 𝟙 _ :=
  (rfl)

variable (X) in
/-- The inverse image along the identity is the identity functor. -/
noncomputable def pullbackId : pullback (𝟙 X) ≅ 𝟭 _ :=
  SheafOfModules.pullbackId _

variable (X) in
/-- Under the adjunctions `f^* ⊣ f_*`, the identification of the inverse image along the identity
is conjugate to that of the direct image. -/
theorem conjugateEquiv_pullbackId_hom :
    conjugateEquiv .id (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom =
      (pushforwardId X).inv :=
  SheafOfModules.conjugateEquiv_pullbackId_hom _

/-- The direct image along a composite is the composite of the direct images. -/
noncomputable def pushforwardComp : pushforward f ⋙ pushforward g ≅ pushforward (f ≫ g) :=
  SheafOfModules.pushforwardComp _ _

@[simp]
theorem pushforwardComp_hom_app_val_app (M : X.Modules) (U : (Opens Z)ᵒᵖ) :
    ((pushforwardComp f g).hom.app M).val.app U = 𝟙 _ :=
  (rfl)

@[simp]
theorem pushforwardComp_inv_app_val_app (M : X.Modules) (U : (Opens Z)ᵒᵖ) :
    ((pushforwardComp f g).inv.app M).val.app U = 𝟙 _ :=
  (rfl)

/-- The inverse image along a composite is the composite of the inverse images. -/
noncomputable def pullbackComp : pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  SheafOfModules.pullbackComp _ _

/-- Under the adjunctions `f^* ⊣ f_*`, the identification of the inverse image along a composite
is conjugate to that of the direct image. -/
theorem conjugateEquiv_pullbackComp_inv :
    conjugateEquiv ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
        (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv =
      (pushforwardComp f g).hom :=
  SheafOfModules.conjugateEquiv_pullbackComp_inv _ _

/-- The inverse image of the structure sheaf is the structure sheaf: `f^* 𝒪_Y ≅ 𝒪_X`, the
isomorphism being Mathlib's comparison `SheafOfModules.pullbackObjUnitToUnit`. This is
`TauCeti.SheafOfModules.pullbackObjUnitIso`, as `Opens.map f.hom.base` is final
(`TopCat.Hom.final_opensMap`). -/
noncomputable def pullbackObjUnitIso :
    (pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf :=
  TauCeti.SheafOfModules.pullbackObjUnitIso (toRingCatSheafHom f)

@[simp]
theorem pullbackObjUnitIso_hom :
    (pullbackObjUnitIso f).hom = SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f) :=
  (rfl)

/-- **Flat inverse image is exact.** If the stalk maps `𝒪_{Y,f(x)} → 𝒪_{X,x}` of a morphism of
formal schemes `f : X ⟶ Y` are flat, then the inverse image of `𝒪_Y`-modules along `f` preserves
finite limits. It always preserves colimits, being a left adjoint. -/
theorem preservesFiniteLimits_pullback_of_flat (hf : ∀ x, (f.hom.stalkMap x).hom.Flat) :
    PreservesFiniteLimits (pullback f) :=
  TauCeti.SheafOfModules.preservesFiniteLimits_pullback_of_flat _ fun x ↦ by
    simpa using hf x

/-- The inverse image of an `𝒪_Y`-module with a finite global presentation is coherent: the
inverse image of the presentation is a finite global presentation. -/
theorem isFinitePresentation_pullback_obj_of_presentation {M : Y.Modules} (P : M.Presentation)
    [P.IsFinite] : ((pullback f).obj M).IsFinitePresentation :=
  (P.map (pullback f) (pullbackObjUnitIso f).symm).isFinitePresentation

end Functorial

end Modules

namespace Spf

open AdicRing

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The sections over the basic open `D(f)` of `Spf A`, as a functor from `𝒪`-modules to modules
over the completed localisation `A_{f}`, which is the ring of functions on `D(f)`
(`TauCeti.FormalScheme.Spf.basicOpenSectionsIso`). -/
@[expose] noncomputable def basicOpenSectionsFunctor (f : A) :
    (ofSpf A).Modules ⥤ ModuleCat.{u} (CompletedAway A f) :=
  Modules.sectionsFunctor (ofSpf A) (basicOpen f) ⋙ ModuleCat.restrictScalars
    (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv.hom

variable {A}

/-! The underlying abelian group of `(basicOpenSectionsFunctor A f).obj F` is that of the sections
of `F` over `D(f)`, by definition of restriction of scalars. In the statements below,
`show ... from s` regards a section `s` as an element of the former, so that `A_{f}` acts on it. -/

/-- An element `r` of `A_{f}` acts on the sections over `D(f)` as the function `r'` on `D(f)` which
corresponds to it. -/
theorem basicOpenSectionsFunctor_smul (F : (ofSpf A).Modules) {f : A} {r : CompletedAway A f}
    {r' : (ofSpf A).presheaf.obj (op (basicOpen f))}
    (h : (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv r =
      r') (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    r • (show (basicOpenSectionsFunctor A f).obj F from s) = r' • s :=
  (ModuleCat.restrictScalars.smul_def' _ r s).trans (congrArg (· • s) h)

/-- An element `a` of `A` acts on the sections over `D(f)` as the restriction to `D(f)` of the
global function `a`. -/
theorem basicOpenSectionsFunctor_algebraMap_smul (F : (ofSpf A).Modules) (f a : A)
    (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    algebraMap A (CompletedAway A f) a • (show (basicOpenSectionsFunctor A f).obj F from s) =
      ((ofSpf A).presheaf.map (homOfLE le_top).op ((topSectionsIso A).inv a) :
        (ofSpf A).presheaf.obj (op (basicOpen f))) • s :=
  basicOpenSectionsFunctor_smul F
    (ConcreteCategory.congr_hom (algebraMap_comp_basicOpenSectionsIso_inv f) a) s

/-- On sections over `D(f)`, `basicOpenSectionsFunctor` is given by the same maps as
`TauCeti.FormalScheme.Modules.sectionsFunctor`. -/
theorem basicOpenSectionsFunctor_map_apply {F G : (ofSpf A).Modules} (φ : F ⟶ G) (f : A)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    (basicOpenSectionsFunctor A f).map φ s =
      (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ s :=
  ModuleCat.restrictScalars.map_apply _ ((Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ) s

/-- Taking sections over a basic open is left exact. -/
instance preservesFiniteLimits_basicOpenSectionsFunctor (f : A) :
    PreservesFiniteLimits (basicOpenSectionsFunctor A f) :=
  have : PreservesFiniteLimits (Modules.sectionsFunctor (ofSpf A) (basicOpen f)) :=
    Modules.preservesFiniteLimits_sectionsFunctor _
  have h {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
      (F : (ofSpf A).Modules ⥤ ModuleCat.{u} S) [PreservesFiniteLimits F] :
      PreservesFiniteLimits (F ⋙ ModuleCat.restrictScalars.{u} g) := comp_preservesFiniteLimits _ _
  h _ (Modules.sectionsFunctor (ofSpf A) (basicOpen f))

/-- The restriction of the sections of an `𝒪`-module on `Spf A` from `D(f)` to `D(g) ⊆ D(f)`, as a
semilinear map along the restriction map `A_{f} → A_{g}` of completed localisations. -/
noncomputable def basicOpenRes (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f) :
    (basicOpenSectionsFunctor A f).obj F →ₛₗ[(CompletedAway.restrict
      ((basicOpen_le_basicOpen_iff (IsAdicRing.ideal_spec A).2.1).mp h) :
        CompletedAway A f →+* CompletedAway A g)] (basicOpenSectionsFunctor A g).obj F where
  -- restriction of scalars does not change the underlying groups, so this is `res`
  toFun s := SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s
  map_add' := map_add _
  map_smul' r s := by
    let e (f : A) :=
      basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f
    have he : (e f).inv ≫ (Spf A).presheaf.map (homOfLE h).op =
        CommRingCat.ofHom (CompletedAway.restrict ((basicOpen_le_basicOpen_iff
          (IsAdicRing.ideal_spec A).2.1).mp h) : CompletedAway A f →+* CompletedAway A g) ≫
            (e g).inv :=
      (Iso.inv_comp_eq _).mpr <| ((Iso.eq_comp_inv _).mpr <| map_comp_basicOpenSectionsIso_hom
        (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 h).trans (Category.assoc _ _ _)
    exact (congrArg (SheafOfModules.res F h) (basicOpenSectionsFunctor_smul F rfl s)).trans
      ((map_smulₛₗ (SheafOfModules.res F h) ((e f).inv r) s).trans (basicOpenSectionsFunctor_smul F
        (ConcreteCategory.congr_hom he r).symm (SheafOfModules.res F h s)).symm)

/-- The semilinear map `basicOpenRes` is the restriction of sections. -/
theorem basicOpenRes_apply (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    basicOpenRes F h s = SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s := (rfl)

end Spf

/-! ### Ordinary schemes -/

section Scheme

variable {S T : Scheme.{u}}

/-- The structure sheaf of rings of an ordinary scheme `S`, regarded as a formal scheme, is that of
`S`: `Scheme.toFormalScheme` keeps the locally ringed space of `S`. -/
theorem ringCatSheaf_toFormalScheme (S : Scheme.{u}) :
    S.toFormalScheme.ringCatSheaf = S.ringCatSheaf :=
  (rfl)

/-- The morphism of ring sheaves of a morphism of schemes, regarded as a morphism of formal
schemes, is that of the morphism of schemes: `ofScheme.map f` keeps the morphism of locally ringed
spaces of `f` (`ofScheme_map`). -/
theorem toRingCatSheafHom_ofScheme_map (f : S ⟶ T) :
    toRingCatSheafHom (ofScheme.map f) = f.toRingCatSheafHom :=
  (rfl)

/-- Direct image along a morphism of schemes, regarded as a morphism of formal schemes, is the
direct image of modules on schemes. Both are Mathlib's `SheafOfModules.pushforward` along the same
morphism of ring sheaves (`toRingCatSheafHom_ofScheme_map`). -/
theorem Modules.pushforward_ofScheme_map (f : S ⟶ T) :
    Modules.pushforward (ofScheme.map f) = Scheme.Modules.pushforward f :=
  (Modules.pushforward_eq _).trans (congrArg _ (toRingCatSheafHom_ofScheme_map f))

/-- Inverse image along a morphism of schemes, regarded as a morphism of formal schemes, is the
inverse image of modules on schemes. Both are Mathlib's `SheafOfModules.pullback` along the same
morphism of ring sheaves (`toRingCatSheafHom_ofScheme_map`). -/
theorem Modules.pullback_ofScheme_map (f : S ⟶ T) :
    Modules.pullback (ofScheme.map f) = Scheme.Modules.pullback f :=
  -- `SheafOfModules.pullback` also takes an instance depending on the ring-sheaf morphism, so the
  -- definitional equality `toRingCatSheafHom_ofScheme_map` is used directly instead of `congrArg`.
  (rfl)

end Scheme

end TauCeti.FormalScheme

namespace AlgebraicGeometry.Scheme

open TauCeti.FormalScheme

/-- An ordinary scheme `S`, regarded as a formal scheme, has the same `𝒪`-modules as `S`: both
are the sheaves of modules over the same structure sheaf. Mathlib's `S.Modules` is by definition
`SheafOfModules S.ringCatSheaf`, and `S.toFormalScheme.ringCatSheaf` is `S.ringCatSheaf`
(`ringCatSheaf_toFormalScheme`), so the two categories are the same and the equivalence is the
identity. -/
@[expose, simps! functor_obj functor_map inverse_obj inverse_map]
noncomputable def toFormalSchemeModulesEquiv (S : Scheme.{u}) :
    S.toFormalScheme.Modules ≌ S.Modules :=
  CategoryTheory.Equivalence.refl

/-- An ordinary scheme `S`, regarded as a formal scheme, has the same coherent modules as `S`: the
finitely presented `𝒪_S`-modules. Both are the full subcategory of the finitely presented sheaves
of modules over `S.ringCatSheaf` (`ringCatSheaf_toFormalScheme`), so the equivalence is the
identity. -/
@[expose, simps! functor_obj functor_map inverse_obj inverse_map]
noncomputable def toFormalSchemeCohEquiv (S : Scheme.{u}) :
    S.toFormalScheme.Coh ≌ TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf S :=
  CategoryTheory.Equivalence.refl

end AlgebraicGeometry.Scheme
