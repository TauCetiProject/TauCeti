/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.FullyFaithful
public import TauCeti.CategoryTheory.Sites.Point.Comap
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.CategoryTheory.Adjunction.IsZero
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Extension by zero on the small étale site

For an étale morphism `j : X ⟶ Y`, extension by zero `j_!` of sheaves on the small étale site is
the left adjoint of the inverse image `j^*`, which is restriction along
`j.smallEtaleMap : X.Etale ⥤ Y.Etale`. We write it
`j.smallEtaleExtensionByZero A : Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Y) A`;
it is Mathlib's `Functor.sheafPullback` along `j.smallEtaleMap`, and
`j.smallEtaleExtensionByZeroAdjunction A` is the adjunction `j_! ⊣ j^*`. It exists for every étale
`j` when `A` has `u`-small limits and colimits and weak sheafification, for instance for sheaves of
modules over a ring in `Type u`. Composition and base change are in
`TauCeti/AlgebraicGeometry/Sites/Etale/ExtensionByZero/Functoriality.lean`.

When `j` is moreover a monomorphism, for instance an open immersion, `j.smallEtaleMap` is fully
faithful, and an étale `Y`-scheme admitting a `Y`-morphism to an étale `X`-scheme is itself an
étale `X`-scheme. Then `j_!` also exists for sheaves with values in any category with an initial
object in which sheafification exists, and it is exact when the values have a zero object and finite
limits. Its geometric stalks are computed as follows: at `s ≫ j` for a geometric point
`s : Spec Ω ⟶ X` the stalk of `j_! F` is the stalk of `F` at `s`, and at a geometric point of
`Y` not factoring through `j` it is zero when the coefficient category has zero morphisms (the
latter for every étale `j`). For sheaves of
`Λ`-modules, `j_!` preserves short exact sequences. Restricting back along an étale monomorphism
recovers the sheaf, `j^* j_! ≅ 𝟭`, so `j_!` is fully faithful; and for every étale `j`, the
pullback of `j_! F` along a morphism whose image avoids the image of `j` is zero.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZero`: extension by zero `j_!`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroAdjunction`: `j_! ⊣ j^*`.
* `AlgebraicGeometry.Scheme.Hom.conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id` and
  `AlgebraicGeometry.Scheme.Hom.conjugateEquiv_sheafAdjunctionContinuous_smallEtaleMap_id`: the
  comparison of `j_! ⊣ j^*` with the adjunction of `j_!` with restriction along `j.smallEtaleMap`.
* `AlgebraicGeometry.Scheme.Hom.isRightAdjoint_sheafPushforwardContinuous_smallEtaleMap`: `j_!`
  exists for every étale `j`.
* `AlgebraicGeometry.Scheme.Hom.preservesFiniteLimits_smallEtaleExtensionByZero`: `j_!` is exact
  for an étale monomorphism `j`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroCompSheafFiberIso`,
  `AlgebraicGeometry.Scheme.Hom.isZero_sheafFiber_smallEtaleExtensionByZero_obj` and
  `AlgebraicGeometry.Scheme.Hom.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range`:
  the stalks of `j_! F`.
* `AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtaleExtensionByZero`: `j_!` preserves short
  exact sequences of étale sheaves of `Λ`-modules.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroCompSmallEtalePullbackIso` and
  `AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtaleExtensionByZero`: `j^* j_! ≅ 𝟭` for an
  étale monomorphism `j`, so `j_!` is fully faithful.
* `AlgebraicGeometry.Scheme.Hom.isZero_smallEtalePullback_smallEtaleExtensionByZero_obj`: the
  pullback of `j_! F` to a scheme mapping into the complement of the image of `j` is zero.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IV, §11.3.
* The Stacks Project, Section 59.70, Extension by zero (tag 03S2).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j]

section Definition

/-- For a category `A` with `u`-small limits and colimits such that `smallEtaleTopology Y` admits
weak sheafification in `A`, restriction of sheaves along `j.smallEtaleMap` has a left adjoint. So
extension by zero exists along every étale morphism `j`. -/
instance isRightAdjoint_sheafPushforwardContinuous_smallEtaleMap {A : Type*} [Category* A]
    [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify (smallEtaleTopology Y) A] :
    (j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint :=
  isRightAdjoint_sheafPushforwardContinuous_smallEtaleTopology j.smallEtaleMap A _

variable (A : Type*) [Category* A]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- **Extension by zero** `j_!` along an étale morphism `j : X ⟶ Y`: the left adjoint of
restriction of small étale sheaves along `j.smallEtaleMap`, that is, of the inverse image `j^*`. -/
noncomputable abbrev smallEtaleExtensionByZero :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Y) A :=
  j.smallEtaleMap.sheafPullback A (smallEtaleTopology X) (smallEtaleTopology Y)

/-- Extension by zero is left adjoint to the inverse image: `j_! ⊣ j^*`. -/
noncomputable def smallEtaleExtensionByZeroAdjunction :
    j.smallEtaleExtensionByZero A ⊣ j.smallEtalePullback A :=
  (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).ofNatIsoRight (j.smallEtalePullbackIsoMapPushforward A).symm

/-- The adjunction `j_! ⊣ j^*` is the adjunction of `j_!` with restriction along `j.smallEtaleMap`,
transported along the identification of `j^*` with that restriction. -/
theorem smallEtaleExtensionByZeroAdjunction_def :
    j.smallEtaleExtensionByZeroAdjunction A =
      (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
        (smallEtaleTopology Y)).ofNatIsoRight (j.smallEtalePullbackIsoMapPushforward A).symm :=
  (rfl)

/-- Passing from `j_! ⊣ j^*` to the adjunction of `j_!` with restriction along `j.smallEtaleMap`
is the identification of `j^*` with that restriction. -/
@[simp]
theorem conjugateEquiv_smallEtaleExtensionByZeroAdjunction_id :
    conjugateEquiv (j.smallEtaleExtensionByZeroAdjunction A)
        (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X) (smallEtaleTopology Y))
        (𝟙 (j.smallEtaleExtensionByZero A)) =
      (j.smallEtalePullbackIsoMapPushforward A).hom := by
  rw [smallEtaleExtensionByZeroAdjunction_def, Adjunction.conjugateEquiv_ofNatIsoRight_self,
    Iso.symm_inv]

/-- Passing from the adjunction of `j_!` with restriction along `j.smallEtaleMap` to `j_! ⊣ j^*`
is the inverse of the identification of `j^*` with that restriction. -/
@[simp]
theorem conjugateEquiv_sheafAdjunctionContinuous_smallEtaleMap_id :
    conjugateEquiv
        (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X) (smallEtaleTopology Y))
        (j.smallEtaleExtensionByZeroAdjunction A) (𝟙 (j.smallEtaleExtensionByZero A)) =
      (j.smallEtalePullbackIsoMapPushforward A).inv := by
  rw [smallEtaleExtensionByZeroAdjunction_def, Adjunction.conjugateEquiv_self_ofNatIsoRight,
    Iso.symm_hom]

end Definition

/-- The unit of `j_! ⊣ j^*` is the unit of the adjunction between `j_!` and restriction along
`j.smallEtaleMap`, followed by the identification of this restriction with `j^*`. -/
theorem smallEtaleExtensionByZeroAdjunction_unit_app {A : Type*} [Category* A]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology X) A) :
    (j.smallEtaleExtensionByZeroAdjunction A).unit.app F =
      (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
          (smallEtaleTopology Y)).unit.app F ≫
        (j.smallEtalePullbackIsoMapPushforward A).inv.app
          ((j.smallEtaleExtensionByZero A).obj F) := by
  simp [smallEtaleExtensionByZeroAdjunction]

section Mono

variable [Mono j]

/-- For an étale monomorphism `j`, presheaves on `X.Etale` with values in a category with an
initial object have pointwise left Kan extensions along `j.smallEtaleMap.op`. -/
instance hasPointwiseLeftKanExtension_smallEtaleMap_op {A : Type*} [Category* A] [HasInitial A]
    (F : X.Etaleᵒᵖ ⥤ A) : j.smallEtaleMap.op.HasPointwiseLeftKanExtension F :=
  Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful (.ofFullyFaithful _)
    (fun _ _ f ↦ j.smallEtaleMap_essImage f) F

/-- **Extension by zero is exact.** For an étale monomorphism `j` (for instance an open
immersion), `j_!` preserves finite limits; as a left adjoint it also preserves colimits. -/
instance preservesFiniteLimits_smallEtaleExtensionByZero (A : Type*) [Category* A]
    [HasZeroObject A] [HasFiniteLimits A] [HasSheafify (smallEtaleTopology Y) A] :
    PreservesFiniteLimits (j.smallEtaleExtensionByZero A) :=
  Functor.preservesFiniteLimits_sheafPullback_of_fullyFaithful (.ofFullyFaithful _)
    (fun _ _ f ↦ j.smallEtaleMap_essImage f) _ _

section Stalks

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

variable (A : Type*) [Category* A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- **Stalks of an extension by zero on the image.** For an étale monomorphism `j` and a geometric
point `s : Spec Ω ⟶ X`, the stalk of `j_! F` at `s ≫ j` is naturally the stalk of `F` at `s`. -/
noncomputable abbrev smallEtaleExtensionByZeroCompSheafFiberIso (s : Spec (.of Ω) ⟶ X) :
    j.smallEtaleExtensionByZero A ⋙ (pointSmallEtale (s ≫ j)).sheafFiber ≅
      (pointSmallEtale s).sheafFiber :=
  (pointSmallEtale (s ≫ j)).sheafPullbackCompSheafFiberIso j.smallEtaleMap
    (j.smallEtaleMapCompFiberIso s) A

omit [Mono j] in
/-- **Stalks of an extension by zero off the image.** When the coefficient category has zero
morphisms, at a geometric point `s : Spec Ω ⟶ Y` that does not factor through the étale morphism
`j`, the stalk of `j_! F` is zero. -/
theorem isZero_sheafFiber_smallEtaleExtensionByZero_obj [HasZeroMorphisms A]
    {s : Spec (.of Ω) ⟶ Y} (hs : ∀ s' : Spec (.of Ω) ⟶ X, s' ≫ j ≠ s)
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((pointSmallEtale s).sheafFiber.obj ((j.smallEtaleExtensionByZero A).obj F)) := by
  let adj := (j.smallEtaleMap.sheafAdjunctionContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).comp (pointSmallEtale s).skyscraperSheafAdjunction
  rw [IsZero.iff_id_eq_zero]
  refine (adj.homEquiv F _).injective ?_
  ext W : 3
  exact Pi.hom_ext _ _ fun t ↦
    (hs (t.left ≫ W.unop.hom) ((Category.assoc _ _ _).trans (CategoryTheory.Over.w t))).elim

omit [Mono j] in
/-- **Stalks of an extension by zero off the image of `j`.** When the coefficient category has
zero morphisms, at a geometric point `s : Spec Ω ⟶ Y` whose image is not in the image of the étale
morphism `j`, the stalk of `j_! F` is zero. -/
theorem isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range [HasZeroMorphisms A]
    {s : Spec (.of Ω) ⟶ Y} (hs : s default ∉ Set.range j) (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((pointSmallEtale s).sheafFiber.obj ((j.smallEtaleExtensionByZero A).obj F)) :=
  j.isZero_sheafFiber_smallEtaleExtensionByZero_obj A
    (fun s' h ↦ hs ⟨s' default, by rw [← Scheme.Hom.comp_apply, h]⟩) F

end Stalks

section Restriction

variable (A : Type*) [Category* A]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- **Restriction of an extension by zero.** For an étale monomorphism `j` (for instance an open
immersion), restricting `j_! F` back along `j` recovers `F`: `j^* j_! ≅ 𝟭`. It comes from
`j.smallEtaleMap ⋙ j.smallEtaleBaseChange ≅ 𝟭`. -/
noncomputable def smallEtaleExtensionByZeroCompSmallEtalePullbackIso :
    j.smallEtaleExtensionByZero A ⋙ j.smallEtalePullback A ≅ 𝟭 _ :=
  Functor.sheafPullbackComp' j.smallEtaleMapCompSmallEtaleBaseChangeIso A _ _ _ ≪≫
    Functor.sheafPullbackId' (Iso.refl _) A _

/-- **Extension by zero is fully faithful** along an étale monomorphism `j`. -/
noncomputable def fullyFaithfulSmallEtaleExtensionByZero :
    (j.smallEtaleExtensionByZero A).FullyFaithful :=
  (j.smallEtaleExtensionByZeroAdjunction A).fullyFaithfulLOfCompIsoId
    (j.smallEtaleExtensionByZeroCompSmallEtalePullbackIso A)

instance full_smallEtaleExtensionByZero : (j.smallEtaleExtensionByZero A).Full :=
  (j.fullyFaithfulSmallEtaleExtensionByZero A).full

instance faithful_smallEtaleExtensionByZero : (j.smallEtaleExtensionByZero A).Faithful :=
  (j.fullyFaithfulSmallEtaleExtensionByZero A).faithful

end Restriction

/-- **Extension by zero of étale module sheaves is exact.** For an étale monomorphism `j` (for
instance an open immersion), `j_!` sends short exact sequences of étale sheaves of `Λ`-modules on
`X` to short exact sequences on `Y`. -/
theorem shortExact_map_smallEtaleExtensionByZero {Λ : Type u} [Ring Λ]
    {T : ShortComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    (T.map (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ))).ShortExact :=
  hT.map_of_exact _

end Mono

/-- **Extension by zero vanishes off the image.** If the images of `i` and of the étale morphism `j`
are disjoint, then `i^* j_! = 0`, for coefficients in any category with zero morphisms. -/
theorem isZero_smallEtalePullback_smallEtaleExtensionByZero_obj {Z : Scheme.{u}} (i : Z ⟶ Y)
    (hij : Disjoint (Set.range i) (Set.range j)) {A : Type*} [Category* A] [HasZeroMorphisms A]
    [(i.smallEtalePushforward A).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((i.smallEtalePullback A).obj ((j.smallEtaleExtensionByZero A).obj F)) :=
  (j.smallEtaleExtensionByZeroAdjunction A).isZero_comp_left_obj (i.smallEtaleAdjunction A)
    (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij) F

end AlgebraicGeometry.Scheme.Hom
