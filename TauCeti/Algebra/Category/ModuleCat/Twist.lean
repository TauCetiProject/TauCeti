/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.CategoryTheory.Monoidal.Action.Exact
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.StrongTrans
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Twisting modules by ring automorphisms

Let a monoid `H` act on a ring `A` by ring automorphisms, through a monoid homomorphism
`a : H →* RingAut A`. Twisting an `A`-module `M` by `h : H` means restricting its scalars along
`(a h)⁻¹`: the twisted module `T_h M` has the same underlying abelian group as `M`, with
`x` acting as `(a h)⁻¹ x` acts on `M`. A morphism of modules is the same map between the
twisted modules. Since `(a (g * h))⁻¹ = (a h)⁻¹ ∘ (a g)⁻¹`, twisting by `g * h` is twisting by
`h` and then by `g`, so that `T_(g * h) = T_g ∘ T_h`.

This file assembles these twists into a left action of `Discrete H` on `ModuleCat A`, in the
sense of Mathlib's `MonoidalLeftAction`, that is, a coherent categorical action of `H`:

* `MonoidHom.restrictScalarsMonoidalLeftAction a`: the action, with action functors
  `ModuleCat.restrictScalars (a h).symm`. Its unitor and associator are the comparison
  isomorphisms of restriction of scalars, `ModuleCat.restrictScalarsId'App` and
  `ModuleCat.restrictScalarsComp'App`, whose underlying linear maps are identities.
  As natural isomorphisms of action functors they are `ModuleCat.restrictScalarsId'` and
  `ModuleCat.restrictScalarsComp'` (`MonoidHom.actionUnitNatIso_restrictScalarsMonoidalLeftAction`
  and `MonoidHom.actionLeftTensorIso_restrictScalarsMonoidalLeftAction`).
* The action functors are additive equivalences, and they are `R`-linear for an `R`-algebra `A`
  when `H` acts by `R`-algebra automorphisms.
* `MonoidHom.twistElem`: an element of `M` viewed in its twist, with the twisting action of `A`
  (`MonoidHom.smul_twistElem`) and the unitor and associator computed on such elements.
  Equivariance of a natural transformation can be checked on them
  (`MonoidHom.isLeftLinear_of_twistElem`). When `H` acts by `R`-algebra automorphisms,
  `MonoidHom.twistLinearEquiv` identifies `M` with its twists as `R`-modules.
* `MonoidHom.twistIso`: an additive equivalence `e : X ≃ Y` with `e (t x) = (a h t) (e x)` is an
  isomorphism from the twist of `X` by `h` to `Y`.
* A property of modules is stable under the action when it is preserved by each twist. This is the
  case for the finitely generated modules, for the discrete modules of a topological ring
  (`TauCeti.discreteModules`) when `H` acts by homeomorphisms, and for the smooth modules for a
  family of left ideals (`TauCeti.smoothModules`) when each twist preserves the family up to
  cofinality. The action then restricts to these full subcategories
  (`MonoidHom.discreteModulesMonoidalLeftAction`, `MonoidHom.smoothModulesMonoidalLeftAction`). The
  action functors on discrete modules are additive and exact.
* `RingHom.leftLinearRestrictScalars`: restriction of scalars along a ring homomorphism
  intertwining two such actions is equivariant for the twisting actions, with identity lineators.
* `RingHom.leftLinearRestrictScalarsOfUnits`: the same for a ring homomorphism which intertwines the
  two actions up to conjugation by a cocycle of units; the lineators are multiplication by units.
  The comparisons of restriction of scalars along the identity and along a composite are equivariant
  (`RingHom.isLeftLinear_restrictScalarsId'_hom` for the trivial cocycle and
  `RingHom.isLeftLinear_restrictScalarsComp'_hom` for the product of the cocycles).

Through `MonoidalLeftAction.pseudofunctor`, the action is a pseudofunctor out of the one-object
bicategory of `H` whose unit and composition comparisons are those of restriction of scalars.
For a monoid `G` acting on `A` by ring automorphisms and on a type `X`,
`TauCeti.actionCategoryTwist X a` is this pseudofunctor composed with the label functor
`ActionCategory.π` of the action category `G ⋉ X`, so that an arrow labelled `g` acts by
restricting scalars along `(a g)⁻¹`.

* `TauCeti.actionCategoryTwistRestrictScalars`: restriction of scalars along a ring homomorphism
  intertwining two actions of `G` is a strong transformation between these pseudofunctors, with
  identity naturality isomorphisms.
* A property `P x` of `A`-modules depending on a point `x` of `X` and preserved by the twists cuts
  out a family of full subcategories over `G ⋉ X`, Mathlib's
  `Pseudofunctor.ObjectProperty.fullsubcategory`. Its unit and composition comparisons at arbitrary
  arrows, and the comparisons of the two sides of a commutative square, are those of restriction of
  scalars (`TauCeti.fullsubcategory_actionCategoryTwist_mapId'_app`,
  `TauCeti.fullsubcategory_actionCategoryTwist_mapComp'_app`,
  `TauCeti.fullsubcategory_actionCategoryTwist_isoMapOfCommSq_app`). Its transport functors are
  additive, and `R`-linear for an `R`-algebra `A` when `G` acts by `R`-algebra automorphisms
  (`TauCeti.additive_fullsubcategory_actionCategoryTwist_map`,
  `TauCeti.linear_fullsubcategory_actionCategoryTwist_map`). At a point `x` fixed by the image of a
  homomorphism `φ : K →* G`, the family restricts to the twisting action of `K` through `a ∘ φ` on
  the modules with `P x`
  (`TauCeti.monoidalLeftAction_comp_fullsubcategory_actionCategoryTwist`).

## Implementation notes

The action is built directly from `ModuleCat.restrictScalars` and its comparison isomorphisms,
rather than by composing Mathlib's `RingCat.moduleCatRestrictScalarsPseudofunctor` with a functor
out of `SingleObj H`: along that route the action would live on a `Cat` object and its associator
would pick up the composition comparisons of the functor `SingleObj H ⥤ RingCatᵒᵖ`, so that it
would not be `ModuleCat.restrictScalarsComp'App` on the nose. The morphisms of `Discrete H` act
by identity maps, rather than by `eqToHom`, so that every coherence condition is an equality of
identity maps.

## References

Twisting categories of modules over completed enveloping algebras by automorphisms is the
categorical action of loop groups in

* Edward Frenkel, [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  §1.3.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace MonoidHom

variable {H : Type*} [Monoid H] {A : Type u} [Ring A] (a : H →* RingAut A)

/-- The left action of a monoid `H` on `ModuleCat A` by twisting along a homomorphism
`a : H →* RingAut A`: an element `h` acts by restricting scalars along `(a h)⁻¹`. The associator
`(g * h) ⊙ₗ M ≅ g ⊙ₗ h ⊙ₗ M` and the unitor `1 ⊙ₗ M ≅ M` are the comparison isomorphisms
of restriction of scalars, with identity underlying linear maps. -/
-- The body is exposed: the twisted module `h ⊙ₗ M` must be definitionally the restriction of
-- scalars of `M`, so that the lemmas below can state the comparison isomorphisms and the
-- underlying maps in terms of `ModuleCat.restrictScalars` and of elements of `M`.
@[instance_reducible, expose]
noncomputable def restrictScalarsMonoidalLeftAction :
    MonoidalLeftAction (Discrete H) (ModuleCat.{v} A) where
  actionObj h M := (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).obj M
  actionHomLeft {c c'} f M := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars ((a c.as).symm : A →+* A)).obj M)
    (Y := (ModuleCat.restrictScalars ((a c'.as).symm : A →+* A)).obj M)
    { toFun := fun x => x
      map_add' _ _ := rfl
      map_smul' _ _ := by
        obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
        rfl }
  actionHomRight h _ _ f := (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).map f
  actionAssocIso g h M := ModuleCat.restrictScalarsComp'App _ _ _
    (by ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply]) M
  actionUnitIso M := ModuleCat.restrictScalarsId'App _
    (by ext; simp [RingAut.one_eq_refl]) M
  actionHom_def _ _ := by ext; rfl
  actionHomRight_id _ _ := by ext; rfl
  id_actionHomLeft _ _ := by ext; rfl
  actionHom_comp _ _ _ _ := by ext; rfl
  actionAssocIso_hom_naturality _ _ _ := by ext; rfl
  actionUnitIso_hom_naturality _ := by ext; rfl
  whiskerLeft_actionHomLeft _ _ _ _ _ := by ext; rfl
  whiskerRight_actionHomLeft _ _ _ := by ext; rfl
  associator_actionHom _ _ _ _ := by ext; rfl
  leftUnitor_actionHom _ _ := by ext; rfl
  rightUnitor_actionHom _ _ := by ext; rfl

/-- An element `h` acts on `ModuleCat A` by restricting scalars along `(a h)⁻¹`. -/
lemma restrictScalarsMonoidalLeftAction_actionObj (h : Discrete H) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    h ⊙ₗ M = (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).obj M :=
  (rfl)

/-- The twist of a morphism of modules is the same map of the underlying abelian groups. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionHomRight_hom_apply (h : Discrete H)
    {M N : ModuleCat.{v} A} (f : M ⟶ N) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (h ⊴ₗ f) x = f x :=
  (rfl)

/-- The action of a morphism of `Discrete H` on a twisted module is the identity map of the
underlying abelian group. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionHomLeft_hom_apply {c c' : Discrete H} (f : c ⟶ c')
    (M : ModuleCat.{v} A) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (f ⊵ₗ M).hom x = x :=
  (rfl)

/-- The associator of the twisting action is the identity map of the underlying abelian group. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionAssocIso_hom_apply (g h : Discrete H)
    (M : ModuleCat.{v} A) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (αₗ g h M).hom x = x :=
  (rfl)

/-- The inverse of the associator of the twisting action is the identity map of the underlying
abelian group. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionAssocIso_inv_apply (g h : Discrete H)
    (M : ModuleCat.{v} A) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (αₗ g h M).inv x = x :=
  (rfl)

/-- The unitor of the twisting action is the identity map of the underlying abelian group. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionUnitIso_hom_apply (M : ModuleCat.{v} A) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (λₗ[Discrete H] M).hom x = x :=
  (rfl)

/-- The inverse of the unitor of the twisting action is the identity map of the underlying
abelian group. -/
@[simp]
lemma restrictScalarsMonoidalLeftAction_actionUnitIso_inv_apply (M : ModuleCat.{v} A) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (λₗ[Discrete H] M).inv x = x :=
  (rfl)

/-- The unit comparison of the twisting action, as a natural isomorphism of action functors, is
`ModuleCat.restrictScalarsId'`. -/
lemma actionUnitNatIso_restrictScalarsMonoidalLeftAction :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    actionUnitNatIso (Discrete H) (ModuleCat.{v} A) =
      ModuleCat.restrictScalarsId' ((a 1).symm : A →+* A) (by ext; simp [RingAut.one_eq_refl]) :=
  (rfl)

/-- The product comparison `T_(g * h) ≅ T_h ⋙ T_g` of the twisting action, as a natural
isomorphism of action functors, is `ModuleCat.restrictScalarsComp'` for the factorization
`(a (g * h))⁻¹ = (a h)⁻¹ ∘ (a g)⁻¹`. -/
lemma actionLeftTensorIso_restrictScalarsMonoidalLeftAction (g h : H) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    actionLeftTensorIso (ModuleCat.{v} A) (Discrete.mk g) (Discrete.mk h) =
      ModuleCat.restrictScalarsComp' ((a g).symm : A →+* A) ((a h).symm : A →+* A)
        ((a (g * h)).symm : A →+* A)
        (by ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply]) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  -- Both components are `ModuleCat.restrictScalarsComp'App`, the associator of the action.
  Iso.ext <| NatTrans.ext <| funext fun M => (actionLeftTensorIso_hom_app _ _ _ M).trans (rfl)

/-- The twisting action functors are additive. -/
instance additive_actionLeft_restrictScalarsMonoidalLeftAction (c : Discrete H) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (actionLeft (ModuleCat.{v} A) c).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars ((a c.as).symm : A →+* A)).Additive

/-- The twisting action functors are equivalences, since they restrict scalars along ring
isomorphisms. -/
instance isEquivalence_actionLeft_restrictScalarsMonoidalLeftAction (c : Discrete H) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (actionLeft (ModuleCat.{v} A) c).IsEquivalence :=
  inferInstanceAs (ModuleCat.restrictScalars (a c.as).symm.toRingHom).IsEquivalence

open ModuleCat.Algebra in
/-- If `A` is an `R`-algebra and `H` acts by `R`-algebra automorphisms, the twisting action
functors are `R`-linear. -/
lemma linear_actionLeft_restrictScalarsMonoidalLeftAction (R : Type*) [CommSemiring R]
    [Algebra R A] (ha : ∀ h r, a h (algebraMap R A r) = algebraMap R A r) (c : Discrete H) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (actionLeft (ModuleCat.{v} A) c).Linear R :=
  let e : A ≃ₐ[R] A := AlgEquiv.ofCommutes (e := (a c.as).symm) fun r => by
    rw [RingEquiv.symm_apply_eq, ha]
  inferInstanceAs ((ModuleCat.restrictScalars e.toAlgHom.toRingHom).Linear R)

section TwistElem

/-- An element of an `A`-module `X`, viewed in its twist `c ⊙ₗ X`. The twist has the same
underlying abelian group, so this is the identity; it records the twisted type, so that rewriting
lemmas about elements of twists stay type-correct. -/
-- The body is exposed: a twisted element must be definitionally the element itself, so that maps
-- between twists that are identities of the underlying abelian groups can be computed by `rfl`.
@[expose]
def twistElem (c : Discrete H) {X : ModuleCat.{v} A} (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ↑(c ⊙ₗ X : ModuleCat.{v} A) :=
  x

/-- Viewing elements in a twist preserves zero. -/
@[simp]
lemma twistElem_zero (c : Discrete H) {X : ModuleCat.{v} A} : a.twistElem c (0 : X) = 0 :=
  (rfl)

/-- Viewing elements in a twist is additive. -/
@[simp]
lemma twistElem_add (c : Discrete H) {X : ModuleCat.{v} A} (x y : X) :
    a.twistElem c (x + y) = a.twistElem c x + a.twistElem c y :=
  (rfl)

/-- Every element of a twist is a twisted element. -/
lemma exists_twistElem_eq (c : Discrete H) {X : ModuleCat.{v} A}
    (x : letI := a.restrictScalarsMonoidalLeftAction.{v}; ↑(c ⊙ₗ X : ModuleCat.{v} A)) :
    ∃ y : X, a.twistElem c y = x :=
  ⟨x, rfl⟩

/-- An element `t` acts on the twist by `c` as `(a c)⁻¹ t` acts on the module. -/
lemma smul_twistElem (c : Discrete H) {X : ModuleCat.{v} A} (t : A) (x : X) :
    t • a.twistElem c x = a.twistElem c ((a c.as).symm t • x) :=
  ModuleCat.restrictScalars.smul_def ((a c.as).symm : A →+* A) t x

/-- A morphism out of the twist by `c` is semilinear for the automorphism `a c.as`
on the original module. -/
lemma hom_twistElem_smul (c : Discrete H) {X Y : ModuleCat.{v} A} :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ (u : c ⊙ₗ X ⟶ Y) (t : A) (x : X),
      u.hom (a.twistElem c (t • x)) = a c.as t • u.hom (a.twistElem c x) := by
  intro u t x
  rw [← map_smul, smul_twistElem, RingEquiv.symm_apply_apply]

/-- The twist of a morphism acts on twisted elements as the morphism. -/
@[simp]
lemma actionHomRight_hom_twistElem (c : Discrete H) {X Y : ModuleCat.{v} A} (g : X ⟶ Y)
    (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (c ⊴ₗ g).hom (a.twistElem c x) = a.twistElem c (g.hom x) :=
  (rfl)

/-- **Equivariance can be checked on twisted elements.** Let `H` act on a category `C`, and let `F`
and `G` be functors from `C` to `A`-modules which are lax equivariant for the twisting action on
`A`-modules. A natural transformation from `F` to `G` is equivariant if it commutes with the
lineators on the elements `a.twistElem c x`. -/
lemma isLeftLinear_of_twistElem {C : Type*} [Category* C] [MonoidalLeftAction (Discrete H) C] :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ {F G : C ⥤ ModuleCat.{v} A} [F.LaxLeftLinear (Discrete H)]
      [G.LaxLeftLinear (Discrete H)] (τ : F ⟶ G),
      (∀ (c : Discrete H) (M : C) (x : F.obj M),
        (τ.app (c ⊙ₗ M)).hom ((Functor.LaxLeftLinear.μₗ F c M).hom (a.twistElem c x)) =
          (Functor.LaxLeftLinear.μₗ G c M).hom (a.twistElem c ((τ.app M).hom x))) →
      NatTrans.IsLeftLinear τ (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  intro F G _ _ τ h
  refine ⟨fun c M ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := a.exists_twistElem_eq c y
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, actionHomRight_hom_twistElem]
  exact h c M x

/-- The associator of the twisting action is the identity on twisted elements. -/
@[simp]
lemma actionAssocIso_hom_twistElem (c c' : Discrete H) {X : ModuleCat.{v} A} (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (αₗ c c' X).hom.hom (a.twistElem (c ⊗ c') x) = a.twistElem c (a.twistElem c' x) :=
  (rfl)

/-- The inverse of the associator of the twisting action is the identity on twisted elements. -/
@[simp]
lemma actionAssocIso_inv_twistElem (c c' : Discrete H) {X : ModuleCat.{v} A} (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (αₗ c c' X).inv.hom (a.twistElem c (a.twistElem c' x)) = a.twistElem (c ⊗ c') x :=
  (rfl)

/-- The unitor of the twisting action is the identity on twisted elements. -/
@[simp]
lemma actionUnitIso_hom_twistElem {X : ModuleCat.{v} A} (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (λₗ[Discrete H] X).hom.hom (a.twistElem (𝟙_ (Discrete H)) x) = x :=
  (rfl)

/-- The inverse of the unitor of the twisting action is the identity on twisted elements. -/
lemma actionUnitIso_inv_twistElem {X : ModuleCat.{v} A} (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (λₗ[Discrete H] X).inv.hom x = a.twistElem (𝟙_ (Discrete H)) x :=
  (rfl)

open ModuleCat.Algebra in
/-- If `A` is an `R`-algebra and `H` acts by `R`-algebra automorphisms, an `A`-module and its
twist are the same `R`-module. -/
def twistLinearEquiv (R : Type*) [CommSemiring R] [Algebra R A]
    (ha : ∀ h r, a h (algebraMap R A r) = algebraMap R A r) (c : Discrete H)
    (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    M ≃ₗ[R] ↑(c ⊙ₗ M : ModuleCat.{v} A) :=
  -- `c ⊙ₗ M` is the restriction of scalars of `M` along `(a c.as).symm`, by definition.
  ((a c.as).symm : A →+* A).restrictScalarsLinearEquiv
    (fun r => (RingEquiv.symm_apply_eq _).2 (ha c.as r).symm) M

open ModuleCat.Algebra in
@[simp]
lemma twistLinearEquiv_apply (R : Type*) [CommSemiring R] [Algebra R A]
    (ha : ∀ h r, a h (algebraMap R A r) = algebraMap R A r) (c : Discrete H)
    {M : ModuleCat.{v} A} (x : M) :
    a.twistLinearEquiv R ha c M x = a.twistElem c x :=
  -- `a.twistElem c x` is `x`, viewed in the restriction of scalars.
  RingHom.restrictScalarsLinearEquiv_apply _ _ M x

open ModuleCat.Algebra in
@[simp]
lemma twistLinearEquiv_symm_apply (R : Type*) [CommSemiring R] [Algebra R A]
    (ha : ∀ h r, a h (algebraMap R A r) = algebraMap R A r) (c : Discrete H)
    {M : ModuleCat.{v} A} (x : M) :
    (a.twistLinearEquiv R ha c M).symm (a.twistElem c x) = x := by
  rw [LinearEquiv.symm_apply_eq, twistLinearEquiv_apply]

open ModuleCat.Algebra in
/-- If `H` acts by `R`-algebra automorphisms, twisting commutes with the action of `R`. -/
lemma twistElem_smul {R : Type*} [CommSemiring R] [Algebra R A]
    (ha : ∀ h r, a h (algebraMap R A r) = algebraMap R A r) (c : Discrete H)
    {M : ModuleCat.{v} A} (r : R) (x : M) :
    a.twistElem c (r • x) = r • a.twistElem c x := by
  rw [← a.twistLinearEquiv_apply R ha, map_smul, twistLinearEquiv_apply]

/-- An additive equivalence `e : X ≃ Y` with `e (t x) = (a c t) (e x)` for `t : A`, viewed as an
isomorphism from the twist of `X` by `c` to `Y`. -/
noncomputable def twistIso (c : Discrete H) {X Y : ModuleCat.{v} A} (e : X ≃+ Y)
    (he : ∀ (t : A) (x : X), e (t • x) = a c.as t • e x) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (c ⊙ₗ X : ModuleCat.{v} A) ≅ Y :=
  -- The twist is restriction of scalars along `(a c.as).symm`, by definition.
  ((a c.as).symm : A →+* A).restrictScalarsIsoOfAddEquiv e fun t x ↦
    (he _ x).trans (congrArg (· • e x) ((a c.as).apply_symm_apply t))

@[simp]
lemma twistIso_hom_twistElem (c : Discrete H) {X Y : ModuleCat.{v} A} (e : X ≃+ Y)
    (he : ∀ (t : A) (x : X), e (t • x) = a c.as t • e x) (x : X) :
    (a.twistIso c e he).hom.hom (a.twistElem c x) = e x :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ x

@[simp]
lemma twistIso_inv_apply (c : Discrete H) {X Y : ModuleCat.{v} A} (e : X ≃+ Y)
    (he : ∀ (t : A) (x : X), e (t • x) = a c.as t • e x) (y : Y) :
    (a.twistIso c e he).inv.hom y = a.twistElem c (e.symm y) :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ y

end TwistElem

/-- A property of `A`-modules is stable under the twisting action if and only if it is preserved
by restriction of scalars along each `(a h)⁻¹`. -/
lemma isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff {a : H →* RingAut A}
    {P : ObjectProperty (ModuleCat.{v} A)} :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    P.IsStableUnderLeftAction (Discrete H) ↔
      ∀ (h : H) (M : ModuleCat.{v} A), P M →
        P ((ModuleCat.restrictScalars ((a h).symm : A →+* A)).obj M) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  ⟨fun hP h M hM => hP.prop_actionObj (Discrete.mk h) M hM, fun hP => ⟨fun c M hM => hP c.as M hM⟩⟩

/-- The twisting action preserves the finitely generated modules, so it restricts to the full
subcategory of finitely generated `A`-modules. -/
instance isStableUnderLeftAction_isFG (a : H →* RingAut A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.isFG.{v} A).IsStableUnderLeftAction (Discrete H) :=
  isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h M hM ↦
    (RingHom.isFG_restrictScalars_iff _ (a h).symm.surjective M).2 hM

/-- When `H` acts on a topological ring `A` by homeomorphisms, the twisting action preserves the
discrete modules, so it restricts to the full subcategory of discrete `A`-modules. -/
lemma isStableUnderLeftAction_discreteModules [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (TauCeti.discreteModules.{v} A).IsStableUnderLeftAction (Discrete H) :=
  isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h _ hM =>
    TauCeti.discreteModules_restrictScalars (ha h) hM

/-- When each twist pulls every left ideal of the family `J` back to a superset of some member of
`J`, the twisting action preserves the modules that are smooth for `J`, so it restricts to the
full subcategory of smooth modules. -/
lemma isStableUnderLeftAction_smoothModules {ι : Type*} (J : ι → Submodule A A)
    (hJ : ∀ h i, ∃ i', J i' ≤ Ideal.comap (a h).symm (J i)) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (TauCeti.smoothModules.{v} J).IsStableUnderLeftAction (Discrete H) :=
  isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h _ hM =>
    TauCeti.smoothModules_restrictScalars _ (hJ h) hM

/-- The twisting action of `H` on the discrete modules of a topological ring `A`, when `H` acts by
homeomorphisms: the restriction of `MonoidHom.restrictScalarsMonoidalLeftAction a` to the full
subcategory `TauCeti.discreteModules A`. -/
-- Exposed so that the action is definitionally the restriction of the twisting action on all
-- modules, as needed to compare it with twisting actions on other full subcategories.
@[expose, instance_reducible]
noncomputable def discreteModulesMonoidalLeftAction [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) :
    MonoidalLeftAction (Discrete H) (TauCeti.discreteModules.{v} A).FullSubcategory :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_discreteModules.{v} ha
  inferInstance

/-- An element `h` twists a discrete module by restricting its scalars along `(a h)⁻¹`. -/
lemma discreteModulesMonoidalLeftAction_actionObj_obj [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) (h : Discrete H)
    (M : (TauCeti.discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction ha
    (h ⊙ₗ M).obj = (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).obj M.obj :=
  (rfl)

/-- An element `h` twists a morphism of discrete modules by restricting its scalars along
`(a h)⁻¹`. -/
lemma discreteModulesMonoidalLeftAction_actionHomRight_hom [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) (h : Discrete H)
    {M N : (TauCeti.discreteModules.{v} A).FullSubcategory} (f : M ⟶ N) :
    letI := a.discreteModulesMonoidalLeftAction ha
    (h ⊴ₗ f).hom = (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).map f.hom :=
  (rfl)

/-- The twisting action functors on discrete modules are additive. -/
instance additive_actionLeft_discreteModulesMonoidalLeftAction [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) (c : Discrete H) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    (actionLeft (TauCeti.discreteModules.{v} A).FullSubcategory c).Additive :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_discreteModules.{v} ha
  inferInstance

/-- The twisting action functors on discrete modules preserve finite limits. -/
instance preservesFiniteLimits_actionLeft_discreteModulesMonoidalLeftAction [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) (c : Discrete H) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    PreservesFiniteLimits (actionLeft (TauCeti.discreteModules.{v} A).FullSubcategory c) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_discreteModules.{v} ha
  inferInstance

/-- The twisting action functors on discrete modules preserve finite colimits. -/
instance preservesFiniteColimits_actionLeft_discreteModulesMonoidalLeftAction [TopologicalSpace A]
    (ha : ∀ h, Continuous (a h).symm) (c : Discrete H) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    PreservesFiniteColimits (actionLeft (TauCeti.discreteModules.{v} A).FullSubcategory c) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_discreteModules.{v} ha
  inferInstance

/-- The twisting action of `H` on the modules that are smooth for a family `J` of left ideals,
when each twist preserves the family up to cofinality: the restriction of
`MonoidHom.restrictScalarsMonoidalLeftAction a` to the full subcategory `TauCeti.smoothModules J`.
-/
-- Exposed so that the action is definitionally the restriction of the twisting action on all
-- modules, as needed to compare it with twisting actions on other full subcategories.
@[expose, instance_reducible]
noncomputable def smoothModulesMonoidalLeftAction {ι : Type*} (J : ι → Submodule A A)
    (hJ : ∀ h i, ∃ i', J i' ≤ Ideal.comap (a h).symm (J i)) :
    MonoidalLeftAction (Discrete H) (TauCeti.smoothModules.{v} J).FullSubcategory :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_smoothModules.{v} J hJ
  inferInstance

/-- An element `h` twists a smooth module by restricting its scalars along `(a h)⁻¹`. -/
lemma smoothModulesMonoidalLeftAction_actionObj_obj {ι : Type*} (J : ι → Submodule A A)
    (hJ : ∀ h i, ∃ i', J i' ≤ Ideal.comap (a h).symm (J i)) (h : Discrete H)
    (M : (TauCeti.smoothModules.{v} J).FullSubcategory) :
    letI := a.smoothModulesMonoidalLeftAction J hJ
    (h ⊙ₗ M).obj = (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).obj M.obj :=
  (rfl)

/-- An element `h` twists a morphism of smooth modules by restricting its scalars along
`(a h)⁻¹`. -/
lemma smoothModulesMonoidalLeftAction_actionHomRight_hom {ι : Type*} (J : ι → Submodule A A)
    (hJ : ∀ h i, ∃ i', J i' ≤ Ideal.comap (a h).symm (J i)) (h : Discrete H)
    {M N : (TauCeti.smoothModules.{v} J).FullSubcategory} (f : M ⟶ N) :
    letI := a.smoothModulesMonoidalLeftAction J hJ
    (h ⊴ₗ f).hom = (ModuleCat.restrictScalars ((a h.as).symm : A →+* A)).map f.hom :=
  (rfl)

end MonoidHom

namespace RingHom

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {H : Type*} [Monoid H] {A : Type u} [Ring A] {B : Type*} [Ring B] (f : A →+* B)
  {a : H →* RingAut A} {b : H →* RingAut B} (hf : ∀ h x, f (a h x) = b h (f x))

include hf in
/-- If a ring homomorphism `f : A →+* B` intertwines actions `a` and `b` of `H` by ring
automorphisms, then restriction of scalars along `f` is equivariant for the twisting actions.
Twisting the restriction of a `B`-module by `h` and restricting its twist are both restriction
of scalars along `f ∘ (a h)⁻¹ = (b h)⁻¹ ∘ f`, and the lineators are the identity maps of the
underlying abelian group. -/
@[instance_reducible]
noncomputable def leftLinearRestrictScalars :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} f).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  have hsymm (h : H) (x : A) : f ((a h).symm x) = (b h).symm (f x) := by
    rw [RingEquiv.eq_symm_apply, ← hf, RingEquiv.apply_symm_apply]
  -- Both lineators are the identity on the carrier of `M`. By
  -- `ModuleCat.restrictScalars.smul_def`, `r : A` acts on that carrier by `f ((a c).symm r)`
  -- through the twisted restriction and by `(b c).symm (f r)` through the restricted twist; these
  -- agree by `hsymm`. The ascription `show M from x` views `x` in `M`, so that both sides are the
  -- action of `B` on `M` and differ only in the scalar.
  { μₗ c M := ModuleCat.ofHom
      (X := (c ⊙ₗ (ModuleCat.restrictScalars f).obj M : ModuleCat.{v} A))
      (Y := (ModuleCat.restrictScalars f).obj (c ⊙ₗ M : ModuleCat.{v} B))
      { toFun := fun x => x
        map_add' _ _ := rfl
        map_smul' r x := congrArg (· • (show M from x)) (hsymm c.as r) }
    δₗ c M := ModuleCat.ofHom
      (X := (ModuleCat.restrictScalars f).obj (c ⊙ₗ M : ModuleCat.{v} B))
      (Y := (c ⊙ₗ (ModuleCat.restrictScalars f).obj M : ModuleCat.{v} A))
      { toFun := fun x => x
        map_add' _ _ := rfl
        map_smul' r x :=
          (congrArg (· • (show M from x)) (hsymm c.as r)).symm }
    μₗ_naturality_left _ _ := by ext; rfl
    μₗ_naturality_right _ _ _ _ := by ext; rfl
    μₗ_associativity _ _ _ := by ext; rfl
    μₗ_unitality _ := by ext; rfl
    δₗ_naturality_left _ _ := by ext; rfl
    δₗ_naturality_right _ _ _ _ := by ext; rfl
    δₗ_associativity _ _ _ := by ext; rfl
    δₗ_unitality_inv _ := by ext; rfl
    μₗ_comp_δₗ _ _ := by ext; rfl
    δₗ_comp_μₗ _ _ := by ext; rfl }

/-- The lax lineators of `RingHom.leftLinearRestrictScalars` are identity maps. -/
@[simp]
lemma leftLinearRestrictScalars_μₗ_apply (c : Discrete H) (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalars hf
    μₗ (ModuleCat.restrictScalars.{v} f) c M x = x :=
  (rfl)

/-- The oplax lineators of `RingHom.leftLinearRestrictScalars` are identity maps. -/
@[simp]
lemma leftLinearRestrictScalars_δₗ_apply (c : Discrete H) (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalars hf
    δₗ (ModuleCat.restrictScalars.{v} f) c M x = x :=
  (rfl)

section UnitCocycle

/-- **Restriction of scalars commutes with a twist up to a unit.** Suppose that a ring homomorphism
`f : A →+* B` intertwines the automorphisms `a h` and `b h` up to conjugation by a unit `u` of `B`.
Then the twist by `h` of the restriction of a `B`-module `M` is isomorphic to the restriction of the
twist of `M`, by multiplication by `(b h)⁻¹ u` on `M`. -/
noncomputable def restrictScalarsTwistIso {c : Discrete H} {u : Bˣ}
    (hu : ∀ x, ↑u * b c.as (f x) = f (a c.as x) * ↑u) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    ModuleCat.restrictScalars.{v} f ⋙ actionLeft (ModuleCat.{v} A) c ≅
      actionLeft (ModuleCat.{v} B) c ⋙ ModuleCat.restrictScalars.{v} f :=
  -- Both composites are by definition restrictions of scalars along composite homomorphisms.
  restrictScalarsIsoOfUnit (f.comp ((a c.as).symm : A →+* A))
    (((b c.as).symm : B →+* B).comp f) (Units.map ((b c.as).symm : B →* B) u) fun x ↦ by
      apply (b c.as).injective
      simpa using hu ((a c.as).symm x)

/-- The comparison `RingHom.restrictScalarsTwistIso` multiplies the elements of `M` by
`(b h)⁻¹ u`. -/
@[simp↓]
lemma restrictScalarsTwistIso_hom_app_twistElem {c : Discrete H} {u : Bˣ}
    (hu : ∀ x, ↑u * b c.as (f x) = f (a c.as x) * ↑u) (M : ModuleCat.{v} B) (x : M) :
    ((f.restrictScalarsTwistIso hu).hom.app M).hom
        (a.twistElem c (X := (ModuleCat.restrictScalars f).obj M) x) =
      b.twistElem c ((b c.as).symm ↑u • x) :=
  -- By definition the comparison is `restrictScalarsIsoOfUnit` for the unit `(b h)⁻¹ u`, and
  -- `twistElem` is the identity map on elements.
  restrictScalarsIsoOfUnit_hom_app_apply _ _ _ _ M x

/-- The inverse of `RingHom.restrictScalarsTwistIso` multiplies the elements of `M` by
`(b h)⁻¹ u⁻¹`. -/
@[simp↓]
lemma restrictScalarsTwistIso_inv_app_twistElem {c : Discrete H} {u : Bˣ}
    (hu : ∀ x, ↑u * b c.as (f x) = f (a c.as x) * ↑u) (M : ModuleCat.{v} B) (x : M) :
    ((f.restrictScalarsTwistIso hu).inv.app M).hom (b.twistElem c x) =
      a.twistElem c (X := (ModuleCat.restrictScalars f).obj M) ((b c.as).symm ↑u⁻¹ • x) :=
  -- By definition the comparison is `restrictScalarsIsoOfUnit` for the unit `(b h)⁻¹ u`, and
  -- `twistElem` is the identity map on elements.
  restrictScalarsIsoOfUnit_inv_app_apply _ _ _ _ M x

variable {u : H → Bˣ} (hu : ∀ h x, ↑(u h) * b h (f x) = f (a h x) * ↑(u h))
  (hmul : ∀ g h, (u (g * h) : B) = u g * b g (u h))

/-- The lax equivariant structure underlying `RingHom.leftLinearRestrictScalarsOfUnits`. Its
lineators are isomorphisms. -/
@[instance_reducible]
private noncomputable def laxLeftLinearRestrictScalarsOfUnits :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} f).LaxLeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  { μₗ c M := (f.restrictScalarsTwistIso (hu c.as)).hom.app M
    μₗ_naturality_left := by
      rintro c c' p M
      obtain rfl := Discrete.ext (Discrete.eq_of_hom p)
      obtain rfl : p = 𝟙 _ := Subsingleton.elim _ _
      rw [id_actionHomLeft, id_actionHomLeft, CategoryTheory.Functor.map_id]
      -- `rw` does not identify the values of the composite functors with the twisted modules.
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    μₗ_naturality_right c _ _ g := (f.restrictScalarsTwistIso (hu c.as)).hom.naturality g
    μₗ_associativity c c' M := by
      refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
      have key : (b (c.as * c'.as)).symm (u (c.as * c'.as) : B) =
          (b c'.as).symm ((b c.as).symm (u c.as)) * (b c'.as).symm (u c'.as) := by
        rw [hmul, RingEquiv.symm_apply_eq, map_mul b, RingAut.mul_apply]
        simp
      have hx : b.twistElem c' ((b (c.as * c'.as)).symm (u (c.as * c'.as) : B) • x) =
          (b c.as).symm (u c.as : B) • b.twistElem c' ((b c'.as).symm (u c'.as : B) • x) := by
        rw [b.smul_twistElem, smul_smul, key]
      -- Evaluate both composites at `x`. The lemmas are applied as terms, since `rw` does not
      -- identify the underlying types of a module and of its restriction of scalars. Restriction
      -- of scalars does not change the underlying map of the associator.
      exact (congrArg (αₗ c c' M).hom.hom <|
        f.restrictScalarsTwistIso_hom_app_twistElem (hu (c.as * c'.as)) M x).trans <|
          (b.actionAssocIso_hom_twistElem c c' _).trans <| (congrArg (b.twistElem c) hx).trans <|
          .symm <| (congrArg ((f.restrictScalarsTwistIso (hu c.as)).hom.app (c' ⊙ₗ M)).hom <|
            (congrArg (c ⊴ₗ (f.restrictScalarsTwistIso (hu c'.as)).hom.app M).hom <|
              a.actionAssocIso_hom_twistElem c c' (X := (ModuleCat.restrictScalars f).obj M)
                x).trans <|
            (a.actionHomRight_hom_twistElem c ((f.restrictScalarsTwistIso (hu c'.as)).hom.app M)
              (a.twistElem c' (X := (ModuleCat.restrictScalars f).obj M) x)).trans <|
            congrArg (a.twistElem c) <|
              f.restrictScalarsTwistIso_hom_app_twistElem (hu c'.as) M x).trans <|
            f.restrictScalarsTwistIso_hom_app_twistElem (hu c.as) (c' ⊙ₗ M) _
    μₗ_unitality M := by
      refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
      have h1 : u 1 = 1 := mul_eq_left.1 <| Units.ext <| by simpa using (hmul 1 1).symm
      have hx : b.twistElem (𝟙_ (Discrete H)) ((b 1).symm (u 1 : B) • x) =
          b.twistElem (𝟙_ (Discrete H)) x := by
        rw [h1, Units.val_one, map_one, one_smul]
      -- Restriction of scalars does not change the underlying map of the unitor.
      exact (a.actionUnitIso_hom_twistElem (X := (ModuleCat.restrictScalars f).obj M) x).trans <|
        .symm <| (congrArg (λₗ M).hom.hom <|
          (f.restrictScalarsTwistIso_hom_app_twistElem (hu 1) M x).trans hx).trans <|
          b.actionUnitIso_hom_twistElem x }

/-- The lineators of `RingHom.laxLeftLinearRestrictScalarsOfUnits` are isomorphisms. -/
private lemma isIso_μₗ_restrictScalarsOfUnits (c : Discrete H) (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.laxLeftLinearRestrictScalarsOfUnits.{v} hu hmul
    IsIso (μₗ (ModuleCat.restrictScalars.{v} f) c M) :=
  -- The lineator is by definition a component of the natural isomorphism.
  ((f.restrictScalarsTwistIso (hu c.as)).app M).isIso_hom

/-- **Restriction of scalars is equivariant up to a cocycle of units.** Suppose that a ring
homomorphism `f : A →+* B` intertwines actions `a` and `b` of `H` by ring automorphisms up to
conjugation by units `u h` of `B`, and that `u (g * h) = u g * b g (u h)`. Then restriction of
scalars along `f` is equivariant for the twisting actions, with lineators
`RingHom.restrictScalarsTwistIso`. If `f` intertwines the two actions strictly,
`RingHom.leftLinearRestrictScalars` gives a structure whose lineators are identity maps. -/
@[instance_reducible]
noncomputable def leftLinearRestrictScalarsOfUnits :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} f).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  letI := f.laxLeftLinearRestrictScalarsOfUnits.{v} hu hmul
  haveI := f.isIso_μₗ_restrictScalarsOfUnits.{v} hu hmul
  .ofLaxLeftLinear _

/-- The lax lineators of `RingHom.leftLinearRestrictScalarsOfUnits` are the comparisons
`RingHom.restrictScalarsTwistIso`. -/
@[simp]
lemma leftLinearRestrictScalarsOfUnits_μₗ (c : Discrete H) (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
    μₗ (ModuleCat.restrictScalars.{v} f) c M = (f.restrictScalarsTwistIso (hu c.as)).hom.app M :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  letI := f.laxLeftLinearRestrictScalarsOfUnits.{v} hu hmul
  haveI := f.isIso_μₗ_restrictScalarsOfUnits.{v} hu hmul
  Functor.LeftLinear.ofLaxLeftLinear_μₗ _ c M

/-- The oplax lineators of `RingHom.leftLinearRestrictScalarsOfUnits` are the inverses of the
comparisons `RingHom.restrictScalarsTwistIso`. -/
@[simp]
lemma leftLinearRestrictScalarsOfUnits_δₗ (c : Discrete H) (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
    δₗ (ModuleCat.restrictScalars.{v} f) c M = (f.restrictScalarsTwistIso (hu c.as)).inv.app M :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  letI := f.laxLeftLinearRestrictScalarsOfUnits.{v} hu hmul
  haveI := f.isIso_μₗ_restrictScalarsOfUnits.{v} hu hmul
  -- The lax lineator is by definition a component of the natural isomorphism.
  (Functor.LeftLinear.ofLaxLeftLinear_δₗ _ c M).trans
    (IsIso.Iso.inv_hom ((f.restrictScalarsTwistIso (hu c.as)).app M))

/-- **Comparisons by units are equivariant.** Let `w` be a unit of `B` with `w * f x = g x * w`, and
let `u` and `u'` be cocycles of units for `f` and `g`. If `u' h * b h w = w * u h` for all `h`, then
the isomorphism `RingHom.restrictScalarsIsoOfUnit` between the restrictions along `f` and `g` is
compatible with the equivariant structures given by `u` and `u'`. -/
lemma isLeftLinear_restrictScalarsIsoOfUnit_hom {g : A →+* B} {u' : H → Bˣ}
    (hu' : ∀ h x, ↑(u' h) * b h (g x) = g (a h x) * ↑(u' h))
    (hmul' : ∀ g h, (u' (g * h) : B) = u' g * b g (u' h))
    (w : Bˣ) (hw : ∀ x, ↑w * f x = g x * ↑w) (hwu : ∀ h, (u' h : B) * b h w = w * u h) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
    letI := g.leftLinearRestrictScalarsOfUnits.{v} hu' hmul'
    NatTrans.IsLeftLinear (f.restrictScalarsIsoOfUnit.{v} g w hw).hom (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := b.restrictScalarsMonoidalLeftAction.{v}
  let := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
  let := g.leftLinearRestrictScalarsOfUnits.{v} hu' hmul'
  refine a.isLeftLinear_of_twistElem _ fun c M (x : M) ↦ ?_
  rw [leftLinearRestrictScalarsOfUnits_μₗ, leftLinearRestrictScalarsOfUnits_μₗ]
  have key : (b c.as).symm (w : B) * (b c.as).symm (u c.as : B) =
      (b c.as).symm (u' c.as : B) * w := by
    rw [← map_mul, ← hwu, map_mul, RingEquiv.symm_apply_apply]
  -- Evaluate both composites at `x`. The lemmas are applied as terms, since `rw` does not
  -- identify the underlying types of a module and of its restriction of scalars.
  refine (congrArg ((f.restrictScalarsIsoOfUnit g w hw).hom.app (c ⊙ₗ M)).hom
    (f.restrictScalarsTwistIso_hom_app_twistElem (hu c.as) M x)).trans <|
    (f.restrictScalarsIsoOfUnit_hom_app_apply g w hw (c ⊙ₗ M) _).trans <| .trans ?_ <| .symm <|
    (congrArg ((g.restrictScalarsTwistIso (hu' c.as)).hom.app M).hom <|
      (a.actionHomRight_hom_twistElem c ((f.restrictScalarsIsoOfUnit g w hw).hom.app M) x).trans <|
        congrArg (a.twistElem c) (f.restrictScalarsIsoOfUnit_hom_app_apply g w hw M x)).trans
        (g.restrictScalarsTwistIso_hom_app_twistElem (hu' c.as) M ((w : B) • x))
  rw [b.smul_twistElem, smul_smul, smul_smul, key]

/-- **The unit comparison is equivariant for the trivial cocycle.** If `f` is the identity of `A`,
the comparison `ModuleCat.restrictScalarsId'` between restriction of scalars along `f` and the
identity functor is compatible with the equivariant structure given by the units `u h = 1`. -/
lemma isLeftLinear_restrictScalarsId'_hom {f : A →+* A} (hf : f = .id A)
    {u : H → Aˣ} (hu : ∀ h x, ↑(u h) * a h (f x) = f (a h x) * ↑(u h))
    (hmul : ∀ g h, (u (g * h) : A) = u g * a g (u h)) (hu1 : ∀ h, u h = 1) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
    NatTrans.IsLeftLinear (ModuleCat.restrictScalarsId'.{v} f hf).hom (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := f.leftLinearRestrictScalarsOfUnits.{v} hu hmul
  refine ⟨fun c M ↦ ?_⟩
  rw [leftLinearRestrictScalarsOfUnits_μₗ, Functor.LaxLeftLinear.id_μₗ]
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
  -- The lemma is applied as a term, since `rw` does not identify the underlying types of a module
  -- and of its restriction of scalars.
  refine (f.restrictScalarsTwistIso_hom_app_twistElem (hu c.as) M x).trans ?_
  rw [hu1, Units.val_one, map_one, one_smul]
  -- What remains is that `ModuleCat.restrictScalarsId'` and its twist are the identity on elements.
  rfl

/-- **The composition comparison is equivariant for the product of the cocycles.** Let `u` and `v`
be cocycles of units for `f : A →+* B` and `g : B →+* C`. For the cocycle `w h = g (u h) * v h` of
the composite `g ∘ f`, the comparison `ModuleCat.restrictScalarsComp'` between restriction of
scalars along `g ∘ f` and restriction along `g` followed by restriction along `f` is compatible with
the equivariant structures. -/
lemma isLeftLinear_restrictScalarsComp'_hom {C : Type*} [Ring C] {a : H →* RingAut A}
    {b : H →* RingAut B} {c : H →* RingAut C} {f : A →+* B} {g : B →+* C} {gf : A →+* C}
    (hgf : gf = g.comp f) {u : H → Bˣ} {v : H → Cˣ} {w : H → Cˣ}
    (hu : ∀ h x, ↑(u h) * b h (f x) = f (a h x) * ↑(u h))
    (humul : ∀ g h, (u (g * h) : B) = u g * b g (u h))
    (hv : ∀ h x, ↑(v h) * c h (g x) = g (b h x) * ↑(v h))
    (hvmul : ∀ g h, (v (g * h) : C) = v g * c g (v h))
    (hw : ∀ h x, ↑(w h) * c h (gf x) = gf (a h x) * ↑(w h))
    (hwmul : ∀ g h, (w (g * h) : C) = w g * c g (w h))
    (huvw : ∀ h, (w h : C) = g (u h) * v h) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := b.restrictScalarsMonoidalLeftAction.{v}
    letI := c.restrictScalarsMonoidalLeftAction.{v}
    letI := f.leftLinearRestrictScalarsOfUnits.{v} hu humul
    letI := g.leftLinearRestrictScalarsOfUnits.{v} hv hvmul
    letI := gf.leftLinearRestrictScalarsOfUnits.{v} hw hwmul
    NatTrans.IsLeftLinear (ModuleCat.restrictScalarsComp'.{v} f g gf hgf).hom (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := b.restrictScalarsMonoidalLeftAction.{v}
  let := c.restrictScalarsMonoidalLeftAction.{v}
  let := f.leftLinearRestrictScalarsOfUnits.{v} hu humul
  let := g.leftLinearRestrictScalarsOfUnits.{v} hv hvmul
  let := gf.leftLinearRestrictScalarsOfUnits.{v} hw hwmul
  refine ⟨fun d M ↦ ?_⟩
  rw [Functor.LaxLeftLinear.comp_μₗ, leftLinearRestrictScalarsOfUnits_μₗ,
    leftLinearRestrictScalarsOfUnits_μₗ, leftLinearRestrictScalarsOfUnits_μₗ]
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
  have key : (c d.as).symm (w d.as : C) =
      (c d.as).symm (v d.as : C) * g ((b d.as).symm (u d.as : B)) := by
    rw [RingEquiv.symm_apply_eq, map_mul, RingEquiv.apply_symm_apply, hv,
      RingEquiv.apply_symm_apply, huvw]
  -- Evaluate both composites at `x`. The lemmas are applied as terms, since `rw` does not
  -- identify the underlying types of a module and of its restriction of scalars. The comparison
  -- `restrictScalarsComp'` is the identity on elements.
  refine (gf.restrictScalarsTwistIso_hom_app_twistElem (hw d.as) M x).trans <| .trans ?_ <| .symm <|
    (congrArg ((g.restrictScalarsTwistIso (hv d.as)).hom.app M).hom
      (f.restrictScalarsTwistIso_hom_app_twistElem (hu d.as) ((ModuleCat.restrictScalars g).obj M)
        x)).trans
      (g.restrictScalarsTwistIso_hom_app_twistElem (hv d.as) M
        (g ((b d.as).symm (u d.as : B)) • x))
  rw [key, mul_smul]

end UnitCocycle

end RingHom

namespace TauCeti

open Bicategory

variable {G : Type*} [Monoid G] (X : Type*) [MulAction G X] {A : Type u} [Ring A]
  (a : G →* RingAut A)

/-- The twisting action of `G` on `ModuleCat A`, as a pseudofunctor out of the action category
`G ⋉ X` (an action groupoid when `G` is a group): an arrow labelled `g` acts by restricting
scalars along `(a g)⁻¹`. It is the classifying pseudofunctor of
`MonoidHom.restrictScalarsMonoidalLeftAction` composed with the label functor
`ActionCategory.π G X`. -/
-- The body is exposed: the transport functors must be definitionally restrictions of scalars, so
-- that full subcategories of this family can be stated and computed in terms of
-- `ModuleCat.restrictScalars`.
@[expose]
noncomputable def actionCategoryTwist :
    LocallyDiscrete (ActionCategory G X) ⥤ᵖ Cat.{v, max u (v + 1)} :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (ActionCategory.π G X).toPseudofunctor.comp
    (MonoidalLeftAction.pseudofunctor G (ModuleCat.{v} A))

variable {X a}

@[simp]
lemma actionCategoryTwist_obj (x : LocallyDiscrete (ActionCategory G X)) :
    (actionCategoryTwist.{v} X a).obj x = Cat.of (ModuleCat.{v} A) :=
  rfl

/-- The transport functor of `actionCategoryTwist X a` along an arrow labelled `g` is restriction
of scalars along `(a g)⁻¹`. -/
lemma actionCategoryTwist_map_toFunctor {x y : LocallyDiscrete (ActionCategory G X)}
    (f : x ⟶ y) :
    ((actionCategoryTwist.{v} X a).map f).toFunctor =
      ModuleCat.restrictScalars ((a f.as.hom).symm : A →+* A) :=
  rfl

/-- The unit comparison of `actionCategoryTwist X a` is `ModuleCat.restrictScalarsId'App`. -/
lemma actionCategoryTwist_mapId_app (x : LocallyDiscrete (ActionCategory G X))
    (M : ModuleCat.{v} A) :
    (Cat.Hom.toNatIso ((actionCategoryTwist.{v} X a).mapId x)).app M =
      ModuleCat.restrictScalarsId'App ((a 1).symm : A →+* A)
        (by ext; simp [RingAut.one_eq_refl]) M :=
  Iso.ext rfl

/-- The composition comparison of `actionCategoryTwist X a` at `f ≫ g`, an arrow labelled by the
product `g.hom * f.hom`, is `ModuleCat.restrictScalarsComp'App` for the factorization
`(a (g.hom * f.hom))⁻¹ = (a f.hom)⁻¹ ∘ (a g.hom)⁻¹`. -/
lemma actionCategoryTwist_mapComp_app {x y z : LocallyDiscrete (ActionCategory G X)}
    (f : x ⟶ y) (g : y ⟶ z) (M : ModuleCat.{v} A) :
    (Cat.Hom.toNatIso ((actionCategoryTwist.{v} X a).mapComp f g)).app M =
      ModuleCat.restrictScalarsComp'App ((a g.as.hom).symm : A →+* A)
        ((a f.as.hom).symm : A →+* A) ((a (g.as.hom * f.as.hom)).symm : A →+* A)
        (by ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply]) M :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  -- The composition comparison of the composite pseudofunctor is that of the classifying
  -- pseudofunctor, preceded by the image of an identity `2`-morphism of `SingleObj G`.
  Iso.ext <| (Category.id_comp _).trans
    ((MonoidalLeftAction.pseudofunctor_mapComp_hom_toNatTrans_app _ _ M).trans rfl)

section RestrictScalars

variable (X) {B : Type u} [Ring B] {b : G →* RingAut B} (f : A →+* B)
  (hf : ∀ g x, f (a g x) = b g (f x))

/-- **Restriction of scalars commutes with the twists over an action category.** If a ring
homomorphism `f : A →+* B` intertwines actions `a` and `b` of `G` by ring automorphisms, then
restriction of scalars along `f` is a strong transformation from `actionCategoryTwist X b` to
`actionCategoryTwist X a`. It is the equivariant functor `RingHom.leftLinearRestrictScalars` between
the twisting actions, pulled back along the label functor `ActionCategory.π G X`. -/
-- The body is exposed: the component functors must be definitionally `ModuleCat.restrictScalars f`,
-- so that the transformation can be restricted to full subcategories of modules.
@[expose]
noncomputable def actionCategoryTwistRestrictScalars :
    Pseudofunctor.StrongTrans (actionCategoryTwist.{v} X b) (actionCategoryTwist.{v} X a) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := b.restrictScalarsMonoidalLeftAction.{v}
  letI := f.leftLinearRestrictScalars.{v} hf
  (ActionCategory.π G X).toPseudofunctor.whiskerLeft
    (MonoidalLeftAction.strongTrans G (ModuleCat.restrictScalars.{v} f))

variable {X}

/-- The components of `actionCategoryTwistRestrictScalars` are restriction of scalars. -/
@[simp]
lemma actionCategoryTwistRestrictScalars_app_toFunctor
    (x : LocallyDiscrete (ActionCategory G X)) :
    ((actionCategoryTwistRestrictScalars.{v} X f hf).app x).toFunctor =
      ModuleCat.restrictScalars f :=
  rfl

/-- The naturality isomorphisms of `actionCategoryTwistRestrictScalars` are identity maps of the
underlying abelian groups. -/
@[simp]
lemma actionCategoryTwistRestrictScalars_naturality_hom_app_hom_apply
    {x y : LocallyDiscrete (ActionCategory G X)} (p : x ⟶ y) (M : ModuleCat.{v} B) (m : M) :
    (((actionCategoryTwistRestrictScalars.{v} X f hf).naturality p).hom.toNatTrans.app M).hom m =
      m := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := b.restrictScalarsMonoidalLeftAction.{v}
  let := f.leftLinearRestrictScalars.{v} hf
  -- By definition of the whiskering, this is the naturality isomorphism of
  -- `MonoidalLeftAction.strongTrans` at the label of `p`, whose components are the lineators.
  exact (congrArg (fun φ ↦ φ.hom m) (strongTrans_naturality_hom_toNatTrans_app G
    (ModuleCat.restrictScalars.{v} f) (a := ⟨SingleObj.star G⟩) (b := ⟨SingleObj.star G⟩)
    ⟨p.as.hom⟩ M)).trans (f.leftLinearRestrictScalars_δₗ_apply hf ⟨p.as.hom⟩ M m)

/-- The inverses of the naturality isomorphisms of `actionCategoryTwistRestrictScalars` are identity
maps of the underlying abelian groups. -/
@[simp]
lemma actionCategoryTwistRestrictScalars_naturality_inv_app_hom_apply
    {x y : LocallyDiscrete (ActionCategory G X)} (p : x ⟶ y) (M : ModuleCat.{v} B) (m : M) :
    (((actionCategoryTwistRestrictScalars.{v} X f hf).naturality p).inv.toNatTrans.app M).hom m =
      m := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := b.restrictScalarsMonoidalLeftAction.{v}
  let := f.leftLinearRestrictScalars.{v} hf
  -- By definition of the whiskering, this is the inverse naturality isomorphism of
  -- `MonoidalLeftAction.strongTrans` at the label of `p`, whose components are the lineators.
  exact (congrArg (fun φ ↦ φ.hom m) (strongTrans_naturality_inv_toNatTrans_app G
    (ModuleCat.restrictScalars.{v} f) (a := ⟨SingleObj.star G⟩) (b := ⟨SingleObj.star G⟩)
    ⟨p.as.hom⟩ M)).trans (f.leftLinearRestrictScalars_μₗ_apply hf ⟨p.as.hom⟩ M m)

end RestrictScalars

/-! ### Families of full subcategories -/

section FullSubcategory

variable (P : (actionCategoryTwist.{v} X a).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The composition comparison of a family of full subcategories of modules at a factorization
`f ≫ g = fg` is the restriction of `ModuleCat.restrictScalarsComp'App` for
`(a fg.hom)⁻¹ = (a f.hom)⁻¹ ∘ (a g.hom)⁻¹`. The composite `fg` need not be syntactically
`f ≫ g`. -/
lemma fullsubcategory_actionCategoryTwist_mapComp'_app
    {x y z : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z)
    (h : f ≫ g = fg) (M : P.Obj x) :
    (P.prop z).ι.mapIso ((Cat.Hom.toNatIso (P.fullsubcategory.mapComp' f g fg h)).app M) =
      ModuleCat.restrictScalarsComp'App ((a g.as.hom).symm : A →+* A)
        ((a f.as.hom).symm : A →+* A) ((a fg.as.hom).symm : A →+* A)
        (by subst h; ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply]) M.obj := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact Iso.ext (congrArg Iso.hom (actionCategoryTwist_mapComp_app f g M.obj))

/-- The unit comparison of a family of full subcategories of modules at an arrow `f = 𝟙 x` is the
restriction of `ModuleCat.restrictScalarsId'App` for `(a f.hom)⁻¹ = id`. The arrow `f` need not be
syntactically `𝟙 x`. -/
lemma fullsubcategory_actionCategoryTwist_mapId'_app {x : LocallyDiscrete (ActionCategory G X)}
    (f : x ⟶ x) (hf : f = 𝟙 x) (M : P.Obj x) :
    (P.prop x).ι.mapIso ((Cat.Hom.toNatIso (P.fullsubcategory.mapId' f hf)).app M) =
      ModuleCat.restrictScalarsId'App ((a f.as.hom).symm : A →+* A)
        (by subst hf; ext; simp [RingAut.one_eq_refl]) M.obj := by
  subst hf
  rw [Pseudofunctor.mapId'_eq_mapId]
  exact Iso.ext (congrArg Iso.hom (actionCategoryTwist_mapId_app x M.obj))

/-- For a commutative square `t ≫ r = l ≫ b` of the action category, the comparison
`F t ≫ F r ≅ F l ≫ F b` of a family `F` of full subcategories of modules is the inverse of the
composition comparison of `ModuleCat.restrictScalars` at `t ≫ r` followed by the one at `l ≫ b`. In
particular its underlying linear maps are identities. -/
lemma fullsubcategory_actionCategoryTwist_isoMapOfCommSq_app
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b) (M : P.Obj x₁) :
    (P.prop y₂).ι.mapIso
        ((Cat.Hom.toNatIso (P.fullsubcategory.isoMapOfCommSq sq)).app M) =
      (ModuleCat.restrictScalarsComp'App ((a r.as.hom).symm : A →+* A)
        ((a t.as.hom).symm : A →+* A) ((a (t ≫ r).as.hom).symm : A →+* A)
        (by ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply]) M.obj).symm ≪≫
      ModuleCat.restrictScalarsComp'App ((a b.as.hom).symm : A →+* A)
        ((a l.as.hom).symm : A →+* A) ((a (t ≫ r).as.hom).symm : A →+* A)
        (by rw [sq.w]; ext; simp [← RingAut.inv_apply, mul_inv_rev, RingAut.mul_apply])
        M.obj := by
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ (t ≫ r) rfl]
  -- The component of a composite of isomorphisms of `Cat` is the composite of the components.
  exact Iso.ext (((P.prop y₂).ι.map_comp _ _).trans (congrArg₂ (· ≫ ·)
    (congrArg Iso.inv (fullsubcategory_actionCategoryTwist_mapComp'_app P t r _ rfl M))
    (congrArg Iso.hom (fullsubcategory_actionCategoryTwist_mapComp'_app P l b _ sq.w.symm M))))

/-- The comparison of the two sides of a commutative square, for a family of full subcategories of
modules, is the identity map of the underlying abelian groups. -/
-- Not `simp`: the types in the left-hand side are not in simp normal form, since simp rewrites
-- `actionCategoryTwist_obj` and the composites of transport functors in them.
lemma fullsubcategory_actionCategoryTwist_isoMapOfCommSq_hom_app_hom_hom_apply
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b)
    (M : ObjectProperty.FullSubcategory (C := ModuleCat.{v} A) (P.prop x₁)) (m : M.obj) :
    ((P.fullsubcategory.isoMapOfCommSq sq).hom.toNatTrans.app M).hom.hom m = m :=
  ConcreteCategory.congr_hom (C := ModuleCat.{v} A) (congrArg Iso.hom
    (fullsubcategory_actionCategoryTwist_isoMapOfCommSq_app P sq M)) m

/-- The inverse of the comparison of the two sides of a commutative square, for a family of full
subcategories of modules, is the identity map of the underlying abelian groups. -/
-- Not `simp`, as for the forward direction.
lemma fullsubcategory_actionCategoryTwist_isoMapOfCommSq_inv_app_hom_hom_apply
    {x₁ x₂ y₁ y₂ : LocallyDiscrete (ActionCategory G X)} {t : x₁ ⟶ y₁} {l : x₁ ⟶ x₂}
    {r : y₁ ⟶ y₂} {b : x₂ ⟶ y₂} (sq : CommSq t l r b)
    (M : ObjectProperty.FullSubcategory (C := ModuleCat.{v} A) (P.prop x₁)) (m : M.obj) :
    ((P.fullsubcategory.isoMapOfCommSq sq).inv.toNatTrans.app M).hom.hom m = m :=
  ConcreteCategory.congr_hom (C := ModuleCat.{v} A) (congrArg Iso.inv
    (fullsubcategory_actionCategoryTwist_isoMapOfCommSq_app P sq M)) m

/-- The transport functors of a family of full subcategories of modules are additive. The
preadditive structure on the values of `actionCategoryTwist` is given explicitly: they are only
definitionally `ModuleCat A`, so instance search does not find it. -/
lemma additive_fullsubcategory_actionCategoryTwist_map
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    letI : ∀ z, Preadditive ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
      (inferInstance : Preadditive (ModuleCat.{v} A))
    (P.map f).Additive :=
  letI : ∀ z, Preadditive ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
    (inferInstance : Preadditive (ModuleCat.{v} A))
  haveI : ((actionCategoryTwist.{v} X a).map f).toFunctor.Additive :=
    inferInstanceAs (ModuleCat.restrictScalars ((a f.as.hom).symm : A →+* A)).Additive
  -- The transport functor is defined as this `ObjectProperty.lift`.
  inferInstanceAs ((P.prop y).lift
    ((P.prop x).ι ⋙ ((actionCategoryTwist.{v} X a).map f).toFunctor) _).Additive

open ModuleCat.Algebra in
/-- If `A` is an `R`-algebra and `G` acts by `R`-algebra automorphisms, the transport functors of a
family of full subcategories of modules are `R`-linear. As for
`additive_fullsubcategory_actionCategoryTwist_map`, the linear structure on the values of
`actionCategoryTwist` is given explicitly. -/
lemma linear_fullsubcategory_actionCategoryTwist_map (R : Type*) [CommSemiring R] [Algebra R A]
    (ha : ∀ g r, a g (algebraMap R A r) = algebraMap R A r)
    {x y : LocallyDiscrete (ActionCategory G X)} (f : x ⟶ y) :
    letI : ∀ z, Preadditive ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
      (inferInstance : Preadditive (ModuleCat.{v} A))
    letI : ∀ z, Linear R ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
      (inferInstance : Linear R (ModuleCat.{v} A))
    (P.map f).Linear R :=
  letI : ∀ z, Preadditive ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
    (inferInstance : Preadditive (ModuleCat.{v} A))
  letI : ∀ z, Linear R ((actionCategoryTwist.{v} X a).obj z) := fun _ ↦
    (inferInstance : Linear R (ModuleCat.{v} A))
  haveI : ((actionCategoryTwist.{v} X a).map f).toFunctor.Linear R :=
    -- The transport functor along `f` is by definition the action functor of its label.
    a.linear_actionLeft_restrictScalarsMonoidalLeftAction.{v} R ha ⟨f.as.hom⟩
  -- The transport functor is defined as this `ObjectProperty.lift`.
  inferInstanceAs (((P.prop y).lift
    ((P.prop x).ι ⋙ ((actionCategoryTwist.{v} X a).map f).toFunctor) _).Linear R)

variable {K : Type*} [Monoid K] (φ : K →* G) (x : X) (hx : ∀ k, φ k • x = x)

include hx in
/-- At a point `x` fixed by the image of `φ : K →* G`, the modules with the property at `x` are
stable under the twisting action of `K` through `a ∘ φ`. -/
lemma isStableUnderLeftAction_prop_actionCategoryTwist :
    letI := (a.comp φ).restrictScalarsMonoidalLeftAction.{v}
    ObjectProperty.IsStableUnderLeftAction (D := ModuleCat.{v} A) (Discrete K)
      (P.prop ⟨ActionCategory.objEquiv G X x⟩) :=
  letI := (a.comp φ).restrictScalarsMonoidalLeftAction.{v}
  ⟨fun k _ hM ↦ P.map_obj hM ((ActionCategory.singleObjFunctor φ x hx).toPseudofunctor.map
    (X := ⟨SingleObj.star K⟩) (Y := ⟨SingleObj.star K⟩) ⟨k.as⟩)⟩

/-- **A family of full subcategories of modules restricts to twisting actions at fixed points.** At
a point `x` fixed by the image of `φ : K →* G`, the restriction of the family along
`CategoryTheory.ActionCategory.singleObjFunctor` is the twisting action of `K` through `a ∘ φ` on
the modules with the property at `x`. The two actions agree in all their data: action functors,
associators and unitors. -/
theorem monoidalLeftAction_comp_fullsubcategory_actionCategoryTwist :
    letI := (a.comp φ).restrictScalarsMonoidalLeftAction.{v}
    haveI := isStableUnderLeftAction_prop_actionCategoryTwist P φ x hx
    ((ActionCategory.singleObjFunctor φ x hx).toPseudofunctor.comp
        P.fullsubcategory).monoidalLeftAction =
      ObjectProperty.fullSubcategoryMonoidalLeftAction (D := ModuleCat.{v} A) (C := Discrete K)
        (P.prop ⟨ActionCategory.objEquiv G X x⟩) := by
  unfold Pseudofunctor.monoidalLeftAction
  -- The action functors and the unitors agree definitionally. The remaining fields are the
  -- actions of the morphisms of `Discrete K`, which are identities, and the associators.
  congr
  case e_actionHomLeft =>
    funext c c' f M
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    rfl
  case e_actionHom =>
    funext c c' M N f g
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    rfl
  case e_actionAssocIso =>
    funext c c' M
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    refine Iso.ext ((P.prop _).ι.map_injective ?_)
    -- Both associators are restrictions of `ModuleCat.restrictScalarsComp'App` along the
    -- same ring isomorphisms `(a (φ c))⁻¹` and `(a (φ c'))⁻¹`.
    exact congrArg Iso.hom (fullsubcategory_actionCategoryTwist_mapComp'_app P _ _ _
      (obj_ext_of_isDiscrete
        ((ActionCategory.singleObjFunctor φ x hx).toPseudofunctor.mapComp c' c).hom).symm M)
  case e_actionUnitIso =>
    funext M
    rw [Pseudofunctor.comp_mapId_eq_mapId']
    refine Iso.ext ((P.prop _).ι.map_injective ?_)
    -- Both unitors are restrictions of `ModuleCat.restrictScalarsId'App` along `(a (φ 1))⁻¹`.
    exact congrArg Iso.hom (fullsubcategory_actionCategoryTwist_mapId'_app P _
      (obj_ext_of_isDiscrete
        ((ActionCategory.singleObjFunctor φ x hx).toPseudofunctor.mapId _).hom) M)

end FullSubcategory

end TauCeti
