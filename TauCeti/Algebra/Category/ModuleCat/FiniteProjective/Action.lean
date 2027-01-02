/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.CategoryTheory.Action.EssentialImage
import TauCeti.CategoryTheory.Action.EssentiallySmall

/-!
# Actions of a monoid on finite projective modules

Let `R` be a ring and `G` a monoid. The representations of `G` on finitely generated projective
`R`-modules form a full subcategory of Mathlib's `Action (ModuleCat R) G`, closed under extensions
and therefore an exact category. If `R` is commutative it is closed under tensor products, which
are biexact, so that its exact `K₀` (`TauCeti.ExactK0`) is a commutative ring. For a finite group
`G` this is the Grothendieck ring of `R`-representations on finite projective modules, often
written `G₀ᴿ(RG)`; for the free monoid on one generator it is the endomorphism `K₀` of `R`, whose
objects are finite projective modules with an endomorphism.

A conflation is a sequence of equivariant maps which is short exact on underlying modules. It
splits there, since its last term is projective, but the splitting need not be equivariant: this is
why exact rather than split `K₀` is the right invariant. The underlying splitting is what makes
tensor products and extension of scalars along an arbitrary ring homomorphism exact.

## Main definitions

* `TauCeti.finiteProjectiveActions R G`: the property of having a finite projective underlying
  module.
* `TauCeti.finiteProjectiveActionsExactStructure R G`: the exact structure on these actions.
* `TauCeti.FiniteProjectiveActions.forget R G`: the monoidal functor forgetting the action.
* `TauCeti.FiniteProjectiveActions.of ρ`: the object of a representation `ρ`, with morphisms
  `homMk` and isomorphisms `isoMk` from intertwining maps; `rep` is the inverse construction.
* `TauCeti.FiniteProjectiveActions.extendScalars G f`: extension of scalars along `f : R →+* S`.

## Main results

* `TauCeti.FiniteProjectiveActions.conflation_iff` and `conflation_iff_nonempty_splitting`: the
  conflations are the sequences which are short exact, equivalently split exact, on underlying
  modules.
* The tensor product is biexact (an instance of `TauCeti.ExactStructure.IsMonoidal`), and
  `TauCeti.FiniteProjectiveActions.isConflationExact_extendScalars`: extension of scalars is exact.
* `TauCeti.FiniteProjectiveActions.tensorIso`, `unitIso` and `extendScalarsIso`: the tensor
  product, the unit and extension of scalars in terms of representations.

## References

* R. G. Swan, *K-Theory of Finite Groups and Orders*, Lecture Notes in Mathematics 149 (1970),
  for the Grothendieck ring of representations of a finite group on finite projective modules.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 7,
  for exact categories and the products induced by biexact pairings.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe v u

namespace TauCeti

variable (R : Type u) [Ring R] (G : Type v) [Monoid G]

/-- The actions of `G` on `R`-modules whose underlying module is finite projective. -/
def finiteProjectiveActions : ObjectProperty (Action (ModuleCat.{u} R) G) :=
  (finiteProjectiveModules R).inverseImage (Action.forget _ G)

variable {R G} in
@[simp]
theorem finiteProjectiveActions_iff {A : Action (ModuleCat.{u} R) G} :
    finiteProjectiveActions R G A ↔ finiteProjectiveModules R A.V :=
  Iff.rfl

/-- Actions on finite projective modules are closed under extensions. -/
theorem isExtensionClosed_finiteProjectiveActions :
    (ExactStructure.abelian (Action (ModuleCat.{u} R) G)).IsExtensionClosed
      (finiteProjectiveActions R G) :=
  (ExactStructure.isExtensionClosed_of_le_isProjective
    (finiteProjectiveModules_le_isProjective R)).inverseImage
      ((ExactStructure.isConflationExact_abelian_iff (Action.forget _ G)).mpr
        ⟨inferInstance, inferInstance⟩)

instance : (finiteProjectiveActions R G).ContainsZero :=
  inferInstanceAs ((finiteProjectiveModules R).inverseImage (Action.forget _ G)).ContainsZero

instance : (finiteProjectiveActions R G).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    ((finiteProjectiveModules R).inverseImage (Action.forget _ G)).IsClosedUnderIsomorphisms

instance : (finiteProjectiveActions R G).IsClosedUnderBinaryProducts :=
  inferInstanceAs
    ((finiteProjectiveModules R).inverseImage (Action.forget _ G)).IsClosedUnderBinaryProducts

/-- Actions on finite projective modules form an essentially small category. -/
instance : EssentiallySmall.{max v u} (finiteProjectiveActions R G).FullSubcategory := by
  have h : ((finiteProjectiveModules R).ι.mapAction G).essImage = finiteProjectiveActions R G := by
    rw [Functor.essImage_mapAction, ObjectProperty.essImage_ι, ObjectProperty.isoClosure_eq_self]
    -- Both sides are the finite projectivity of the underlying module.
    rfl
  rw [← h]
  have : EssentiallySmall.{max v u} (Action (finiteProjectiveModules R).FullSubcategory G) :=
    Action.essentiallySmall.{_, v, u, u} G
  exact (essentiallySmall_congr
    ((finiteProjectiveModules R).ι.mapAction G).toEssImage.asEquivalence).mp this

/-- The exact structure on the actions of `G` on finite projective modules, inherited from the
abelian category of all actions. Its conflations are the sequences which are short exact on
underlying modules (`TauCeti.FiniteProjectiveActions.conflation_iff`). -/
noncomputable def finiteProjectiveActionsExactStructure :
    ExactStructure (finiteProjectiveActions R G).FullSubcategory :=
  (ExactStructure.abelian _).fullSubcategory _ (isExtensionClosed_finiteProjectiveActions R G)

namespace FiniteProjectiveActions

/-- The functor sending an action on a finite projective module to the underlying module. -/
@[expose]
def forget : (finiteProjectiveActions R G).FullSubcategory ⥤ ModuleCat.{u} R :=
  (finiteProjectiveActions R G).ι ⋙ Action.forget _ G

variable {R G} in
/-- The functor `forget` sends an action to its underlying module. -/
@[simp]
theorem forget_obj (X : (finiteProjectiveActions R G).FullSubcategory) :
    (forget R G).obj X = X.obj.V :=
  rfl

variable {R G} in
/-- The functor `forget` sends a morphism of actions to the underlying morphism of modules. -/
@[simp]
theorem forget_map {X Y : (finiteProjectiveActions R G).FullSubcategory} (φ : X ⟶ Y) :
    (forget R G).map φ = φ.hom.hom :=
  rfl

instance : (forget R G).Additive := inferInstanceAs (_ ⋙ _).Additive
instance : (forget R G).Faithful := inferInstanceAs (_ ⋙ _).Faithful

variable {R G} in
/-- A sequence of actions is a conflation exactly when it is short exact on underlying modules. -/
theorem conflation_iff (S : ShortComplex (finiteProjectiveActions R G).FullSubcategory) :
    (finiteProjectiveActionsExactStructure R G).Conflation S ↔
      (S.map (forget R G)).ShortExact := by
  rw [finiteProjectiveActionsExactStructure, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation]
  -- `forget R G` is by definition the inclusion into all actions followed by `Action.forget`, and
  -- mapping a short complex along a composite functor is mapping it twice.
  exact ⟨fun h ↦ h.map_of_exact (Action.forget _ G),
    fun h ↦ ShortExact.reflects_shortExact_of_faithful (Action.forget _ G) h⟩

variable {R G} in
/-- A sequence of actions is a conflation exactly when it splits on underlying modules. The
splitting need not be equivariant. -/
theorem conflation_iff_nonempty_splitting
    (S : ShortComplex (finiteProjectiveActions R G).FullSubcategory) :
    (finiteProjectiveActionsExactStructure R G).Conflation S ↔
      Nonempty (S.map (forget R G)).Splitting := by
  rw [conflation_iff]
  refine ⟨fun hS ↦ ?_, fun ⟨s⟩ ↦ s.shortExact⟩
  have : Module.Projective R (S.map (forget R G)).X₃ :=
    (finiteProjectiveModules_iff.mp S.X₃.property).2
  exact ⟨hS.splittingOfProjective⟩

section Representation

variable {R G} {M N Q : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
  [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]

/-- The object given by a representation on a finite projective module. -/
@[expose]
def of (ρ : Representation R G M) : (finiteProjectiveActions R G).FullSubcategory where
  obj := ⟨ModuleCat.of R M, (ModuleCat.endRingEquiv _).symm.toMonoidHom.comp ρ⟩
  property := finiteProjectiveActions_iff.mpr <| finiteProjectiveModules_iff.mpr
    ⟨‹Module.Finite R M›, ‹Module.Projective R M›⟩

/-- An element `g` acts on the object of a representation `ρ` by `ρ g`. -/
@[simp]
theorem of_obj_ρ_apply (ρ : Representation R G M) (g : G) :
    (of ρ).obj.ρ g = .of (ModuleCat.ofHom (ρ g)) :=
  (rfl)

/-- The morphism of actions given by an intertwining linear map. -/
def homMk {ρ : Representation R G M} {σ : Representation R G N} (φ : M →ₗ[R] N)
    (h : ∀ g, φ ∘ₗ ρ g = σ g ∘ₗ φ) : of ρ ⟶ of σ :=
  ObjectProperty.homMk ⟨ModuleCat.ofHom φ, fun g ↦ by
    rw [of_obj_ρ_apply, of_obj_ρ_apply]
    -- `End.of` is the identity, and composition in `ModuleCat` is composition of linear maps.
    exact ModuleCat.hom_ext (h g)⟩

/-- The linear map underlying `homMk φ h` is `φ`. -/
@[simp]
theorem homMk_hom_hom {ρ : Representation R G M} {σ : Representation R G N} (φ : M →ₗ[R] N)
    (h : ∀ g, φ ∘ₗ ρ g = σ g ∘ₗ φ) : (homMk φ h).hom.hom = ModuleCat.ofHom φ :=
  (rfl)

/-- The isomorphism of actions given by an intertwining linear equivalence. -/
def isoMk {ρ : Representation R G M} {σ : Representation R G N} (e : M ≃ₗ[R] N)
    (h : ∀ g, e.toLinearMap ∘ₗ ρ g = σ g ∘ₗ e.toLinearMap) : of ρ ≅ of σ :=
  ObjectProperty.isoMk _ (Action.mkIso e.toModuleIso fun g ↦ by
    rw [of_obj_ρ_apply, of_obj_ρ_apply]
    -- `End.of` is the identity, and composition in `ModuleCat` is composition of linear maps.
    exact ModuleCat.hom_ext (h g))

/-- The linear map underlying `isoMk e h` is `e`. -/
@[simp]
theorem isoMk_hom_hom_hom {ρ : Representation R G M} {σ : Representation R G N} (e : M ≃ₗ[R] N)
    (h : ∀ g, e.toLinearMap ∘ₗ ρ g = σ g ∘ₗ e.toLinearMap) :
    (isoMk e h).hom.hom.hom = ModuleCat.ofHom e.toLinearMap :=
  (rfl)

/-- The linear map underlying the inverse of `isoMk e h` is the inverse of `e`. -/
@[simp]
theorem isoMk_inv_hom_hom {ρ : Representation R G M} {σ : Representation R G N} (e : M ≃ₗ[R] N)
    (h : ∀ g, e.toLinearMap ∘ₗ ρ g = σ g ∘ₗ e.toLinearMap) :
    (isoMk e h).inv.hom.hom = ModuleCat.ofHom e.symm.toLinearMap :=
  (rfl)

/-- The representation on the underlying module of an object. -/
def rep (X : (finiteProjectiveActions R G).FullSubcategory) : Representation R G X.obj.V :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp X.obj.ρ

/-- The representation of an object is given by the linear maps underlying its action. -/
@[simp]
theorem rep_apply (X : (finiteProjectiveActions R G).FullSubcategory) (g : G) :
    rep X g = (X.obj.ρ g).asHom.hom :=
  (rfl)

/-- The linear map underlying a morphism intertwines the representations of its source and
target. -/
theorem hom_comp_rep {X Y : (finiteProjectiveActions R G).FullSubcategory} (φ : X ⟶ Y) (g : G) :
    φ.hom.hom.hom ∘ₗ rep X g = rep Y g ∘ₗ φ.hom.hom.hom := by
  rw [rep_apply, rep_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, φ.hom.comm]

instance (X : (finiteProjectiveActions R G).FullSubcategory) : Module.Finite R X.obj.V :=
  (finiteProjectiveModules_iff.mp X.property).1

instance (X : (finiteProjectiveActions R G).FullSubcategory) : Module.Projective R X.obj.V :=
  (finiteProjectiveModules_iff.mp X.property).2

/-- The representation of the object of a representation is the given one. -/
@[simp]
theorem rep_of (ρ : Representation R G M) : rep (of ρ) = ρ :=
  (rfl)

/-- Every object is the object of its representation. -/
@[simp]
theorem of_rep (X : (finiteProjectiveActions R G).FullSubcategory) : of (rep X) = X :=
  (rfl)

/-- A short exact sequence of modules whose maps intertwine representations is a conflation. -/
theorem conflation_homMk {ρ : Representation R G M} {σ : Representation R G N}
    {τ : Representation R G Q} {i : M →ₗ[R] N} {p : N →ₗ[R] Q}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (h : ∀ g, i ∘ₗ ρ g = σ g ∘ₗ i) (h' : ∀ g, p ∘ₗ σ g = τ g ∘ₗ p) :
    (finiteProjectiveActionsExactStructure R G).Conflation
      (ShortComplex.mk (homMk i h) (homMk p h') ((forget R G).map_injective <| by
        rw [Functor.map_comp, forget_map, forget_map, homMk_hom_hom, homMk_hom_hom,
          Functor.map_zero]
        exact ModuleCat.hom_ext hex.linearMap_comp_eq_zero)) := by
  rw [conflation_iff]
  -- `forget` sends `homMk i h` and `homMk p h'` to the maps `i` and `p` (`homMk_hom_hom`).
  exact ModuleCat.shortComplex_shortExact _ hex hi hp

end Representation

section Monoidal

variable (R : Type u) [CommRing R]

/-- Actions on finite projective modules are closed under tensor products and contain the unit. -/
instance : (finiteProjectiveActions R G).IsMonoidal :=
  inferInstanceAs ((finiteProjectiveModules R).inverseImage (Action.forget _ G)).IsMonoidal

noncomputable instance : (forget R G).Monoidal := inferInstanceAs (_ ⋙ _).Monoidal

-- Conflations split on underlying modules, and tensoring preserves split sequences. Mapping a short
-- complex along a composite functor is by definition mapping it twice, so `s.map` is a splitting of
-- the image of `S` under `forget R G` followed by the tensor product, as `mapNatIso` requires.
/-- The tensor product of actions on finite projective modules is biexact. -/
instance : (finiteProjectiveActionsExactStructure R G).IsMonoidal where
  isConflationExact_tensorLeft X := ⟨fun {S} hS ↦ by
    rw [conflation_iff_nonempty_splitting] at hS ⊢
    obtain ⟨s⟩ := hS
    exact ⟨(s.map (tensorLeft ((forget R G).obj X))).ofIso
      (S.mapNatIso (Functor.Monoidal.commTensorLeft (forget R G) X)).symm⟩⟩
  isConflationExact_tensorRight X := ⟨fun {S} hS ↦ by
    rw [conflation_iff_nonempty_splitting] at hS ⊢
    obtain ⟨s⟩ := hS
    exact ⟨(s.map (tensorRight ((forget R G).obj X))).ofIso
      (S.mapNatIso (Functor.Monoidal.commTensorRight (forget R G) X)).symm⟩⟩

variable {R G} {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]

-- `Action` tensors modules and lets `g` act by `ρ g ⊗ σ g`, and its unit is `R` with the trivial
-- action, so the next two comparisons are the identity on underlying modules and the actions agree
-- by definition.
/-- The tensor product of the objects of two representations is the object of their tensor
product. -/
noncomputable def tensorIso (ρ : Representation R G M) (σ : Representation R G N) :
    of ρ ⊗ of σ ≅ of (ρ.tprod σ) :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The linear map underlying `tensorIso ρ σ` is the identity of `M ⊗[R] N`. -/
@[simp]
theorem tensorIso_hom_hom_hom (ρ : Representation R G M) (σ : Representation R G N) :
    (tensorIso ρ σ).hom.hom.hom = 𝟙 (ModuleCat.of R (M ⊗[R] N)) :=
  (rfl)

/-- The linear map underlying the inverse of `tensorIso ρ σ` is the identity of `M ⊗[R] N`. -/
@[simp]
theorem tensorIso_inv_hom_hom (ρ : Representation R G M) (σ : Representation R G N) :
    (tensorIso ρ σ).inv.hom.hom = 𝟙 (ModuleCat.of R (M ⊗[R] N)) :=
  (rfl)

/-- The tensor unit is the object of the trivial representation on `R`. -/
noncomputable def unitIso :
    𝟙_ (finiteProjectiveActions R G).FullSubcategory ≅ of (1 : Representation R G R) :=
  ObjectProperty.isoMk _ (Iso.refl _)

variable (R G) in
/-- The linear map underlying `unitIso` is the identity of `R`. -/
@[simp]
theorem unitIso_hom_hom_hom :
    (unitIso (R := R) (G := G)).hom.hom.hom = 𝟙 (ModuleCat.of R R) :=
  (rfl)

variable (R G) in
/-- The linear map underlying the inverse of `unitIso` is the identity of `R`. -/
@[simp]
theorem unitIso_inv_hom_hom :
    (unitIso (R := R) (G := G)).inv.hom.hom = 𝟙 (ModuleCat.of R R) :=
  (rfl)

end Monoidal

section ExtendScalars

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extension of scalars `S ⊗[R] -` along `f : R →+* S`, on actions on finite projective
modules. -/
@[expose]
noncomputable def extendScalars : (finiteProjectiveActions R G).FullSubcategory ⥤
    (finiteProjectiveActions S G).FullSubcategory :=
  (finiteProjectiveActions S G).lift
    ((finiteProjectiveActions R G).ι ⋙ (ModuleCat.extendScalars f).mapAction G) fun X ↦
      finiteProjectiveActions_iff.mpr <| finiteProjectiveModules_iff.mpr
        ⟨ModuleCat.finite_extendScalars_obj f X.obj.V,
          ModuleCat.projective_extendScalars_obj f X.obj.V⟩

/-- The module underlying the extension of scalars of `X` is the extension of scalars of the module
underlying `X`. -/
@[simp]
theorem extendScalars_obj_obj_V (X : (finiteProjectiveActions R G).FullSubcategory) :
    ((extendScalars G f).obj X).obj.V = (ModuleCat.extendScalars f).obj X.obj.V :=
  (rfl)

/-- The linear map underlying the extension of scalars of a morphism is the extension of scalars of
the underlying linear map. -/
@[simp]
theorem extendScalars_map_hom_hom {X Y : (finiteProjectiveActions R G).FullSubcategory}
    (φ : X ⟶ Y) :
    ((extendScalars G f).map φ).hom.hom = (ModuleCat.extendScalars f).map φ.hom.hom :=
  rfl

/-- An element `g` acts on the extension of scalars of `X` by the extension of scalars of its
action on `X`. -/
@[simp]
theorem extendScalars_obj_obj_ρ_apply (X : (finiteProjectiveActions R G).FullSubcategory) (g : G) :
    ((extendScalars G f).obj X).obj.ρ g =
      .of ((ModuleCat.extendScalars f).map (X.obj.ρ g).asHom) :=
  (rfl)

instance : (extendScalars G f).Additive := inferInstanceAs (ObjectProperty.lift _ _ _).Additive

noncomputable instance : (extendScalars G f).Monoidal :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Monoidal

/-- Extension of scalars along any ring homomorphism, not necessarily flat, is exact on actions on
finite projective modules. -/
theorem isConflationExact_extendScalars :
    (finiteProjectiveActionsExactStructure R G).IsConflationExact
      (finiteProjectiveActionsExactStructure S G) (extendScalars G f) where
  map_conflation hS := by
    rw [conflation_iff_nonempty_splitting] at hS ⊢
    obtain ⟨s⟩ := hS
    -- By definition `extendScalars G f` is `ModuleCat.extendScalars f` on underlying modules.
    exact ⟨s.map (ModuleCat.extendScalars f)⟩

variable {G} in
/-- Extension of scalars of the object of a representation is the object of its base change. -/
noncomputable def extendScalarsIso [Algebra R S] {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (ρ : Representation R G M) :
    (extendScalars G (algebraMap R S)).obj (of ρ) ≅ of (ρ.baseChange S) :=
  ObjectProperty.isoMk _ (Action.mkIso (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R M))
    fun g ↦ by
      rw [extendScalars_obj_obj_ρ_apply, of_obj_ρ_apply, of_obj_ρ_apply,
        Representation.baseChange_apply]
      -- `End.of` is the identity, and the module underlying `of ρ` is `M` by definition.
      exact ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (ModuleCat.ofHom (ρ g)))

section

variable {G} [Algebra R S] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] (ρ : Representation R G M)

/-- The linear map underlying `extendScalarsIso ρ` is the comparison
`ModuleCat.extendScalarsAlgebraMapIso` of underlying modules. -/
@[simp]
theorem extendScalarsIso_hom_hom_hom :
    (extendScalarsIso (S := S) ρ).hom.hom.hom =
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R M)).hom :=
  (rfl)

/-- The linear map underlying the inverse of `extendScalarsIso ρ` is the inverse of the comparison
`ModuleCat.extendScalarsAlgebraMapIso` of underlying modules. -/
@[simp]
theorem extendScalarsIso_inv_hom_hom :
    (extendScalarsIso (S := S) ρ).inv.hom.hom =
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R M)).inv :=
  (rfl)

end

end ExtendScalars

end FiniteProjectiveActions

end TauCeti
