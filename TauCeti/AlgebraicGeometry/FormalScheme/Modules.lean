/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.FinitePresentation
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Modules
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
* `TauCeti.FormalScheme.Modules.unitToPushforwardObjUnit f`: the structure map `𝒪_Y ⟶ f_* 𝒪_X`,
  adjoint to that isomorphism
  (`TauCeti.FormalScheme.Modules.homEquiv_pullbackObjUnitIso_hom`).
* `TauCeti.FormalScheme.Modules.pullbackBraided f`: `f^*` is a braided monoidal functor, with unit
  comparisons `TauCeti.FormalScheme.Modules.pullback_ε` and
  `TauCeti.FormalScheme.Modules.pullback_η`.
* `AlgebraicGeometry.Scheme.toFormalSchemeModulesEquiv`,
  `AlgebraicGeometry.Scheme.toFormalSchemeCohEquiv`: the comparison with modules on schemes. The
  first is braided monoidal (`AlgebraicGeometry.Scheme.toFormalSchemeModulesEquivInverseBraided`).
* `TauCeti.FormalScheme.Modules.sectionsFunctor X U`,
  `TauCeti.FormalScheme.Modules.stalkFunctor X x`: the sections over an open `U` and the stalk at a
  point `x`, as functors to modules over the commutative rings `Γ(U, 𝒪_X)` and `𝒪_{X,x}`. The germ
  and restriction maps between them are `SheafOfModules.germ` and `SheafOfModules.res`.

## Main results

* `TauCeti.FormalScheme.Modules.preservesFiniteLimits_pullback_of_flat`: inverse image along a
  flat morphism preserves finite limits.
* `TauCeti.FormalScheme.Modules.isFiniteType_pullback`,
  `TauCeti.FormalScheme.Modules.isFinitePresentation_pullback`: the inverse image of a module of
  finite type is of finite type, and the inverse image of a coherent module is coherent.
* `TauCeti.FormalScheme.Modules.isFiniteLocallyFree_pullback`: the inverse image of a finite locally
  free module is finite locally free.
* `TauCeti.FormalScheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃`: inverse image
  preserves short exact sequences whose last term is finite locally free.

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
  X.toLocallyRingedSpace.ringCatSheaf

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

/-- The coherent modules on a formal scheme form a category in `Type (u + 1)`, so it is essentially
small one universe up. This is what its Grothendieck groups need. -/
instance essentiallySmall_coh (X : FormalScheme.{u}) : EssentiallySmall.{u + 1} X.Coh :=
  essentiallySmallSelf.{u + 1, u, u + 1} _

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

/-- Finite products of coherent `𝒪_X`-modules are coherent, so `Coh X` has finite products. This is
`TauCeti.SheafOfModules.isClosedUnderFiniteProducts_isFinitePresentation`, which instance search
does not find on its own because it cannot solve for the universe levels of the site. -/
instance Coh.closedUnderFiniteProducts (X : FormalScheme.{u}) :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderFiniteProducts :=
  TauCeti.SheafOfModules.isClosedUnderFiniteProducts_isFinitePresentation.{u, u, u}

/-! ### Finite locally free modules -/

/-- The zero module is finite locally free. This is
`TauCeti.SheafOfModules.containsZero_isFiniteLocallyFree`, which instance search does not find on
its own because it cannot solve for the universe levels of the site. -/
instance containsZero_isFiniteLocallyFree (X : FormalScheme.{u}) :
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).ContainsZero :=
  TauCeti.SheafOfModules.containsZero_isFiniteLocallyFree.{u, u, u}

/-- A direct sum of finite locally free modules is finite locally free. This is
`TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFiniteLocallyFree`, which instance search does
not find on its own because it cannot solve for the universe levels of the site. -/
instance isClosedUnderBinaryProducts_isFiniteLocallyFree (X : FormalScheme.{u}) :
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).IsClosedUnderBinaryProducts :=
  TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFiniteLocallyFree.{u, u, u}

/-- The structure sheaf is finite locally free. -/
theorem isFiniteLocallyFree_unit (X : FormalScheme.{u}) :
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) :=
  (SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).prop_unit

/-! ### Direct and inverse images -/

/-- The morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X` of a morphism `f : X ⟶ Y` of formal schemes:
on an open `U` of `Y` it is the ring homomorphism `𝒪_Y(U) → 𝒪_X(f⁻¹ U)` of `f`. -/
@[expose] def toRingCatSheafHom (f : X ⟶ Y) :
    Y.ringCatSheaf ⟶ ((Opens.map f.hom.base).sheafPushforwardContinuous _ _ _).obj
      X.ringCatSheaf :=
  LocallyRingedSpace.Hom.toRingCatSheafHom f.hom

@[simp]
theorem toRingCatSheafHom_hom_app (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    (toRingCatSheafHom f).hom.app U = (forget₂ CommRingCat RingCat).map (f.hom.c.app U) :=
  (rfl)

/-- The stalk maps of a morphism of formal schemes, viewed as a morphism of ringed spaces through
`toRingCatSheafHom`, are the stalk maps of the underlying morphism of locally ringed spaces. -/
@[simp]
theorem ringStalkMap_toRingCatSheafHom (f : X ⟶ Y) (x : X.carrier) :
    TauCeti.SheafOfModules.ringStalkMap (toRingCatSheafHom f) x = f.hom.stalkMap x :=
  LocallyRingedSpace.Hom.ringStalkMap_toRingCatSheafHom f.hom x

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

/-- The adjunction between inverse and direct image is Mathlib's, for sheaves of modules along the
morphism of ring sheaves `toRingCatSheafHom f`. -/
theorem pullbackPushforwardAdjunction_eq : pullbackPushforwardAdjunction f =
    SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f) :=
  (rfl)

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

/-- The inverse image `f^*` along a morphism of formal schemes is a braided monoidal functor. This
is the structure `SheafOfModules.pullbackBraided` for the morphism of ring sheaves
`toRingCatSheafHom f`, so `SheafOfModules.pullback_μ_app_tmul_unit` computes its tensor comparison
`f^* M ⊗ f^* N ⟶ f^* (M ⊗ N)` on tensor products of inverse images of sections. -/
noncomputable instance pullbackBraided : (pullback f).Braided :=
  SheafOfModules.pullbackBraided (toRingCatSheafHom f)

/-- The unit comparison `f^* 𝒪_Y ⟶ 𝒪_X` of the inverse image is `pullbackObjUnitIso f`. -/
@[simp]
theorem pullback_η : Functor.OplaxMonoidal.η (pullback f) = (pullbackObjUnitIso f).hom :=
  (SheafOfModules.pullback_η _).trans (pullbackObjUnitIso_hom f).symm

/-- The unit comparison `𝒪_X ⟶ f^* 𝒪_Y` of the inverse image is the inverse of
`pullbackObjUnitIso f`. -/
@[simp]
theorem pullback_ε : Functor.LaxMonoidal.ε (pullback f) = (pullbackObjUnitIso f).inv := by
  simp only [← Functor.Monoidal.inv_η, pullback_η, IsIso.Iso.inv_hom]

/-- The structure map `𝒪_Y ⟶ f_* 𝒪_X` of a morphism `f : X ⟶ Y` of formal schemes, as a morphism of
`𝒪_Y`-modules. -/
noncomputable def unitToPushforwardObjUnit :
    SheafOfModules.unit Y.ringCatSheaf ⟶ (pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f)

/-- The structure map `𝒪_Y ⟶ f_* 𝒪_X` is Mathlib's, for the morphism of ring sheaves
`toRingCatSheafHom f`. -/
theorem unitToPushforwardObjUnit_eq :
    unitToPushforwardObjUnit f = SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f) :=
  (rfl)

/-- The structure map `𝒪_Y ⟶ f_* 𝒪_X` is adjoint to the isomorphism `f^* 𝒪_Y ≅ 𝒪_X`. -/
theorem homEquiv_pullbackObjUnitIso_hom :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackObjUnitIso f).hom =
      unitToPushforwardObjUnit f := by
  rw [pullbackObjUnitIso_hom, pullbackPushforwardAdjunction_eq, unitToPushforwardObjUnit_eq]
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

/-- **Flat inverse image is exact.** The inverse image of `𝒪_Y`-modules along a flat morphism
`f : X ⟶ Y` of formal schemes preserves finite limits. It always preserves colimits, being a left
adjoint. -/
instance preservesFiniteLimits_pullback_of_flat [Flat f] : PreservesFiniteLimits (pullback f) :=
  TauCeti.SheafOfModules.preservesFiniteLimits_pullback_of_flat _ fun x ↦ by
    simpa using Flat.flat_stalkMap f x

/-- The inverse image of an `𝒪_Y`-module of finite type is of finite type. -/
instance isFiniteType_pullback (M : Y.Modules) [M.IsFiniteType] :
    ((pullback f).obj M).IsFiniteType :=
  TauCeti.SheafOfModules.isFiniteType_pullback (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (toRingCatSheafHom f) M

/-- **The inverse image of a coherent module is coherent**, along any morphism of formal schemes. -/
instance isFinitePresentation_pullback (M : Y.Modules) [M.IsFinitePresentation] :
    ((pullback f).obj M).IsFinitePresentation :=
  TauCeti.SheafOfModules.isFinitePresentation_pullback (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (toRingCatSheafHom f) M

/-- The inverse image of a finite locally free module is finite locally free. -/
theorem isFiniteLocallyFree_pullback {F : Y.Modules}
    (hF : SheafOfModules.isFiniteLocallyFree Y.ringCatSheaf F) :
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf ((pullback f).obj F) :=
  TauCeti.SheafOfModules.isFiniteLocallyFree_pullback (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (toRingCatSheafHom f) hF

/-- The inverse image of a short exact sequence of `𝒪_Y`-modules whose last term is finite locally
free is short exact. No flatness of `f` is needed. -/
theorem shortExact_map_pullback_of_isFiniteLocallyFree_X₃ {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (h : SheafOfModules.isFiniteLocallyFree Y.ringCatSheaf S.X₃) :
    (S.map (pullback f)).ShortExact :=
  TauCeti.SheafOfModules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃ (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (toRingCatSheafHom f) hS h

end Functorial

end Modules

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

section Monoidal

variable (S : Scheme.{u})

/-- Tensor products of modules on a scheme `S` and on `S` as a formal scheme are the same, so the
comparison of the two categories is braided monoidal. -/
noncomputable instance toFormalSchemeModulesEquivInverseBraided :
    S.toFormalSchemeModulesEquiv.inverse.Braided :=
  -- `toFormalSchemeModulesEquiv` is by definition the identity equivalence
  inferInstanceAs (𝟭 S.Modules).Braided

/-- The unit comparison of `S.toFormalSchemeModulesEquiv.inverse` is the identity. -/
@[simp]
theorem toFormalSchemeModulesEquiv_inverse_η :
    Functor.OplaxMonoidal.η S.toFormalSchemeModulesEquiv.inverse = 𝟙 _ :=
  Functor.OplaxMonoidal.id_η (C := S.Modules)

/-- The tensor comparison of `S.toFormalSchemeModulesEquiv.inverse` is the identity. -/
@[simp]
theorem toFormalSchemeModulesEquiv_inverse_μ (M N : S.Modules) :
    Functor.LaxMonoidal.μ S.toFormalSchemeModulesEquiv.inverse M N = 𝟙 _ :=
  Functor.LaxMonoidal.id_μ (C := S.Modules) M N

end Monoidal

/-- An ordinary scheme `S`, regarded as a formal scheme, has the same coherent modules as `S`: the
finitely presented `𝒪_S`-modules. Both are the full subcategory of the finitely presented sheaves
of modules over `S.ringCatSheaf` (`ringCatSheaf_toFormalScheme`), so the equivalence is the
identity. -/
@[expose, simps! functor_obj functor_map inverse_obj inverse_map]
noncomputable def toFormalSchemeCohEquiv (S : Scheme.{u}) :
    S.toFormalScheme.Coh ≌ TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf S :=
  CategoryTheory.Equivalence.refl

/-- The comparison of coherent modules on a scheme and on the associated formal scheme is
additive. -/
instance additive_toFormalSchemeCohEquiv_functor (S : Scheme.{u}) :
    S.toFormalSchemeCohEquiv.functor.Additive where
  -- `toFormalSchemeCohEquiv` is by definition the identity equivalence.
  map_add := rfl

end AlgebraicGeometry.Scheme
