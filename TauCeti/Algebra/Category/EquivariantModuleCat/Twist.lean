/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic

/-!
# Equivariant modules are the equivariant objects of the twisting action

Let a group `Γ` act on a ring `A` by ring automorphisms, through a homomorphism
`a : Γ →* RingAut A`. Then `Γ` acts on the category of `A`-modules by twisting: `T_g M` is `M` with
`t : A` acting as `(a g)⁻¹ t` (`MonoidHom.restrictScalarsMonoidalLeftAction`). An equivariant object
of this action (`TauCeti.EquivariantObject`) is a module `M` with isomorphisms `φ_g : T_g M ≅ M`
compatible with products.

As a map of the underlying abelian group of `M`, the isomorphism `φ_g` satisfies
`φ_g (t • x) = (g • t) • φ_g x`, and the compatibility with products is `φ_(g h) = φ_g ∘ φ_h`. So
the equivariant objects are the `A`-modules with a semilinear action of `Γ`, the objects of
`TauCeti.EquivariantModuleCat A Γ`. This file proves that the two categories are equivalent, by
functors that do not change the underlying modules
(`TauCeti.EquivariantModuleCat.equivalenceEquivariantObject`).

This gives equivariant objects of the twisting action from semilinear actions. In particular, for a
left ideal `J` of `A` stable under `Γ` the quotient `A ⧸ J` is an equivariant object
(`MonoidHom.quotientEquivariantObject`), and so are the direct sums of such quotients
(`MonoidHom.directSumQuotientEquivariantObject`).

## Implementation notes

The homomorphism `a` and the action of `Γ` on `A` are separate arguments, related by the hypothesis
`a g x = g • x`: the twisting action is defined for a homomorphism, equivariant modules for an
action, and either can be the one that is given.

## References

* E. Frenkel and D. Gaitsgory,
  [*Local geometric Langlands correspondence and affine Kac–Moody
  algebras*](https://arxiv.org/abs/math/0508382), §20, for weakly equivariant objects of the
  category of discrete modules over an algebra with a group action.
-/

public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.EquivariantModuleCat

variable {A : Type u} [Ring A] {Γ : Type w} [Group Γ] [MulSemiringAction Γ A]
  (a : Γ →* RingAut A) (ha : ∀ g x, a g x = g • x)

include ha in
private theorem symm_apply_eq (g : Γ) (x : A) : (a g).symm x = g⁻¹ • x := by
  rw [RingEquiv.symm_apply_eq, ha, smul_inv_smul]

/-- The action of `c : Γ` on an equivariant module `X`, as an `A`-linear equivalence from the twist
of `X` by `c`, on which `t : A` acts as `c⁻¹ • t`, to `X`. -/
def twistLinearEquiv (X : EquivariantModuleCat.{v} A Γ) (c : Discrete Γ) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ↑(c ⊙ₗ ModuleCat.of A X : ModuleCat.{v} A) ≃ₗ[A] X :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { DistribMulAction.toAddEquiv X c.as with
    map_smul' t x := by
      obtain ⟨x, rfl⟩ := a.exists_twistElem_eq c (X := ModuleCat.of A X) x
      rw [a.smul_twistElem, symm_apply_eq a ha]
      -- Both sides are computed in `X`, whose elements are those of its twist.
      exact (smul_distrib_smul c.as (c.as⁻¹ • t) (show X from x)).trans
        (by rw [smul_inv_smul]; rfl) }

@[simp]
theorem twistLinearEquiv_twistElem (X : EquivariantModuleCat.{v} A Γ) (c : Discrete Γ) (x : X) :
    twistLinearEquiv a ha X c (a.twistElem c (X := ModuleCat.of A X) x) = c.as • x :=
  (rfl)

/-- An equivariant module as an equivariant object of the twisting action: the isomorphism from the
twist of the module by `c` to the module is the action of `c`. -/
-- Exposed so that the underlying module is definitionally the given one.
@[expose]
def toEquivariantObject :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    EquivariantModuleCat.{v} A Γ ⥤ EquivariantObject Γ (ModuleCat.{v} A) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { obj X :=
      { obj := ModuleCat.of A X
        iso c := (twistLinearEquiv a ha X c).toModuleIso
        iso_tensor c c' := by
          ext x
          -- The associator is the identity map, so both sides are computed in `X`.
          exact mul_smul c.as c'.as (show X from x) }
    map f :=
      { hom := ModuleCat.ofHom f.hom
        comm c := by
          ext x
          -- The twist of a morphism is the same map, so both sides are computed in `X`.
          exact (f.comm c.as x).symm } }

@[simp]
theorem toEquivariantObject_obj_obj (X : EquivariantModuleCat.{v} A Γ) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((toEquivariantObject a ha).obj X).obj = ModuleCat.of A X :=
  (rfl)

@[simp]
theorem toEquivariantObject_obj_iso_hom_twistElem (X : EquivariantModuleCat.{v} A Γ)
    (c : Discrete Γ) (x : X) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (((toEquivariantObject a ha).obj X).iso c).hom (a.twistElem c (X := ModuleCat.of A X) x) =
      c.as • x :=
  (rfl)

@[simp]
theorem toEquivariantObject_map_hom {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((toEquivariantObject a ha).map f).hom = ModuleCat.ofHom f.hom :=
  (rfl)

/-- The semilinear action of `Γ` on the module underlying an equivariant object of the twisting
action: `g` acts by the isomorphism from the twist by `g`. -/
@[expose, implicit_reducible]
def distribMulActionOfEquivariantObject :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ X : EquivariantObject Γ (ModuleCat.{v} A), DistribMulAction Γ X.obj :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  fun X ↦
  { smul g x := (X.iso ⟨g⟩).hom (a.twistElem ⟨g⟩ x)
    -- The unitor and the associator are identity maps of the underlying abelian groups.
    one_smul x := congr($(X.iso_unit).hom (a.twistElem _ x))
    mul_smul g h x := congr($(X.iso_tensor ⟨g⟩ ⟨h⟩) (a.twistElem _ x))
    smul_zero g := map_zero (X.iso ⟨g⟩).hom.hom
    smul_add g := map_add (X.iso ⟨g⟩).hom.hom }

/-- An equivariant object of the twisting action as an equivariant module, on which `g` acts by the
isomorphism from the twist by `g`. -/
-- Exposed so that the underlying module is definitionally the given one.
@[expose]
def ofEquivariantObject :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    EquivariantObject Γ (ModuleCat.{v} A) ⥤ EquivariantModuleCat.{v} A Γ :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { obj X :=
      letI := distribMulActionOfEquivariantObject a X
      haveI : SMulDistribClass Γ A X.obj := ⟨fun g t x ↦ by
        have h := map_smul (X.iso ⟨g⟩).hom.hom (g • t) (a.twistElem ⟨g⟩ x)
        rwa [a.smul_twistElem, symm_apply_eq a ha, inv_smul_smul] at h⟩
      of A Γ X.obj
    map f := homMk f.hom.hom fun g x ↦ congr($((f.comm ⟨g⟩).symm) (a.twistElem ⟨g⟩ x)) }

/-- On the equivariant module of an equivariant object, `g` acts by the isomorphism from the twist
by `g`. -/
@[simp]
theorem ofEquivariantObject_obj_smul :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ (X : EquivariantObject Γ (ModuleCat.{v} A)) (g : Γ)
      (x : (ofEquivariantObject a ha).obj X),
      g • x = (X.iso ⟨g⟩).hom (a.twistElem ⟨g⟩ (X := X.obj) x) :=
  fun _ _ _ ↦ (rfl)

@[simp]
theorem ofEquivariantObject_map_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ {X Y : EquivariantObject Γ (ModuleCat.{v} A)} (f : X ⟶ Y),
      ((ofEquivariantObject a ha).map f).hom = f.hom.hom :=
  fun _ ↦ (rfl)

/-- An equivariant module is isomorphic, by the identity map, to the one obtained from its
equivariant object. -/
def equivariantObjectUnitIso :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    𝟭 (EquivariantModuleCat.{v} A Γ) ≅ toEquivariantObject a ha ⋙ ofEquivariantObject a ha :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { hom := { app X := homMk (LinearMap.id : X →ₗ[A] X) fun _ _ ↦ rfl }
    inv := { app X := homMk (LinearMap.id : X →ₗ[A] X) fun _ _ ↦ rfl } }

/-- The component of the unit isomorphism is the identity map of the underlying module. -/
@[simp]
theorem equivariantObjectUnitIso_hom_app_hom (X : EquivariantModuleCat.{v} A Γ) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((equivariantObjectUnitIso a ha).hom.app X).hom = (LinearMap.id : X →ₗ[A] X) :=
  (rfl)

/-- The component of the inverse of the unit isomorphism is the identity map of the underlying
module. -/
@[simp]
theorem equivariantObjectUnitIso_inv_app_hom (X : EquivariantModuleCat.{v} A Γ) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((equivariantObjectUnitIso a ha).inv.app X).hom = (LinearMap.id : X →ₗ[A] X) :=
  (rfl)

/-- An equivariant object of the twisting action is isomorphic, by the identity map, to the one
obtained from its equivariant module. -/
def equivariantObjectCounitIso :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ofEquivariantObject a ha ⋙ toEquivariantObject a ha ≅
      𝟭 (EquivariantObject Γ (ModuleCat.{v} A)) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  NatIso.ofComponents (fun X ↦ EquivariantObject.isoMk (Iso.refl X.obj) fun _ ↦ by ext; rfl)
    fun _ ↦ by ext; rfl

@[simp]
theorem equivariantObjectCounitIso_hom_app_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ X : EquivariantObject Γ (ModuleCat.{v} A),
      ((equivariantObjectCounitIso a ha).hom.app X).hom = 𝟙 X.obj :=
  fun _ ↦ (rfl)

@[simp]
theorem equivariantObjectCounitIso_inv_app_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ∀ X : EquivariantObject Γ (ModuleCat.{v} A),
      ((equivariantObjectCounitIso a ha).inv.app X).hom = 𝟙 X.obj :=
  fun _ ↦ (rfl)

/-- **Equivariant modules are the equivariant objects of the twisting action.** For a group `Γ`
acting on a ring `A`, the category of `A`-modules with a semilinear action of `Γ` is equivalent to
the category of equivariant objects of the action of `Γ` on `A`-modules by twisting. Both functors
keep the underlying module, and the unit and the counit are identity maps. -/
def equivalenceEquivariantObject :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    EquivariantModuleCat.{v} A Γ ≌ EquivariantObject Γ (ModuleCat.{v} A) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { functor := toEquivariantObject a ha
    inverse := ofEquivariantObject a ha
    unitIso := equivariantObjectUnitIso a ha
    counitIso := equivariantObjectCounitIso a ha
    functor_unitIso_comp X := EquivariantObject.hom_ext <| by ext; rfl }

@[simp]
theorem equivalenceEquivariantObject_functor :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (equivalenceEquivariantObject.{v} a ha).functor = toEquivariantObject a ha :=
  (rfl)

@[simp]
theorem equivalenceEquivariantObject_inverse :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (equivalenceEquivariantObject.{v} a ha).inverse = ofEquivariantObject a ha :=
  (rfl)

/-- The equivalence between equivariant modules and equivariant objects as an adjunction between the
named functors. -/
def adjunctionEquivariantObject :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    toEquivariantObject.{v} a ha ⊣ ofEquivariantObject.{v} a ha :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (equivalenceEquivariantObject.{v} a ha).toAdjunction

@[simp]
theorem adjunctionEquivariantObject_unit :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (adjunctionEquivariantObject.{v} a ha).unit = (equivariantObjectUnitIso a ha).hom :=
  (rfl)

@[simp]
theorem adjunctionEquivariantObject_counit :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (adjunctionEquivariantObject.{v} a ha).counit = (equivariantObjectCounitIso a ha).hom :=
  (rfl)

end TauCeti.EquivariantModuleCat

namespace MonoidHom

open TauCeti

variable {A : Type u} [Ring A] {Γ : Type w} [Group Γ] (a : Γ →* RingAut A)

/-- For a group `Γ` acting on a ring `A` and a left ideal `J` stable under `Γ`, the quotient `A ⧸ J`
is an equivariant object of the twisting action: the isomorphism from the twist of `A ⧸ J` by `c` to
`A ⧸ J` sends the class of `x` to the class of `a c x`. -/
-- Exposed so that the underlying module is definitionally `A ⧸ J`.
@[expose]
def quotientEquivariantObject (J : Submodule A A) (hJ : ∀ g, ∀ x ∈ J, a g x ∈ J) :
    letI := a.restrictScalarsMonoidalLeftAction.{u}
    EquivariantObject Γ (ModuleCat.{u} A) :=
  letI := MulSemiringAction.compHom A a
  (EquivariantModuleCat.toEquivariantObject a fun _ _ ↦ rfl).obj
    ((EquivariantModuleCat.of A Γ A).quotient J hJ)

@[simp]
theorem quotientEquivariantObject_obj (J : Submodule A A) (hJ : ∀ g, ∀ x ∈ J, a g x ∈ J) :
    letI := a.restrictScalarsMonoidalLeftAction.{u}
    (a.quotientEquivariantObject J hJ).obj = ModuleCat.of A (A ⧸ J) :=
  (rfl)

@[simp]
theorem quotientEquivariantObject_iso_hom_twistElem_mk (J : Submodule A A)
    (hJ : ∀ g, ∀ x ∈ J, a g x ∈ J) (c : Discrete Γ) (x : A) :
    letI := a.restrictScalarsMonoidalLeftAction.{u}
    ((a.quotientEquivariantObject J hJ).iso c).hom
        (a.twistElem c (X := ModuleCat.of A (A ⧸ J)) (Submodule.Quotient.mk x)) =
      (Submodule.Quotient.mk (a c.as x) : A ⧸ J) :=
  (rfl)

open DirectSum in
/-- For a group `Γ` acting on a ring `A` and a family of left ideals `J i` stable under `Γ`, the
direct sum of the quotients `A ⧸ J i` is an equivariant object of the twisting action, with the
isomorphisms of `MonoidHom.quotientEquivariantObject` on the summands. -/
-- Exposed so that the underlying module is definitionally the direct sum.
@[expose]
def directSumQuotientEquivariantObject {ι : Type v} (J : ι → Submodule A A)
    (hJ : ∀ i g, ∀ x ∈ J i, a g x ∈ J i) :
    letI := a.restrictScalarsMonoidalLeftAction.{max v u}
    EquivariantObject Γ (ModuleCat.{max v u} A) :=
  letI := MulSemiringAction.compHom A a
  (EquivariantModuleCat.toEquivariantObject a fun _ _ ↦ rfl).obj
    (EquivariantModuleCat.directSum fun i ↦ (EquivariantModuleCat.of A Γ A).quotient (J i) (hJ i))

open DirectSum in
@[simp]
theorem directSumQuotientEquivariantObject_obj {ι : Type v} (J : ι → Submodule A A)
    (hJ : ∀ i g, ∀ x ∈ J i, a g x ∈ J i) :
    letI := a.restrictScalarsMonoidalLeftAction.{max v u}
    (a.directSumQuotientEquivariantObject J hJ).obj = ModuleCat.of A (⨁ i, A ⧸ J i) :=
  (rfl)

open DirectSum in
@[simp]
theorem directSumQuotientEquivariantObject_iso_hom_twistElem_lof {ι : Type v} [DecidableEq ι]
    (J : ι → Submodule A A) (hJ : ∀ i g, ∀ x ∈ J i, a g x ∈ J i) (c : Discrete Γ) (i : ι) (x : A) :
    letI := a.restrictScalarsMonoidalLeftAction.{max v u}
    ((a.directSumQuotientEquivariantObject J hJ).iso c).hom
        (a.twistElem c (X := ModuleCat.of A (⨁ i, A ⧸ J i))
          (DirectSum.lof A ι (fun i ↦ A ⧸ J i) i (Submodule.Quotient.mk x))) =
      (DirectSum.lof A ι (fun i ↦ A ⧸ J i) i (Submodule.Quotient.mk (a c.as x)) :
        ⨁ i, A ⧸ J i) :=
  letI := MulSemiringAction.compHom A a
  EquivariantModuleCat.directSum_smul_lof
    (fun i ↦ (EquivariantModuleCat.of A Γ A).quotient (J i) (hJ i)) i c.as (Submodule.Quotient.mk x)

end MonoidHom
