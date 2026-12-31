/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom
public import TauCeti.CategoryTheory.Subobject.Basic
import TauCeti.CategoryTheory.Subobject.Functor

/-!
# The functor of quotients of the pullbacks of a sheaf of modules

Let `E` be a sheaf of modules on a scheme `X`. For `g : T ⟶ X` consider the quotients of `g^* E`,
that is, the epimorphisms `p : g^* E ⟶ M`, up to isomorphism under `g^* E`. If `h : T' ⟶ T` and
`h ≫ g = g'`, then pulling `p` back along `h` gives the quotient `g'^* E ≅ h^* g^* E ⟶ h^* M` of
`g'^* E`, since `h^*` is right exact. This file proves that pullback of quotients is compatible
with identities and composition, so that it makes the classes of quotients into a contravariant
functor on schemes over `X`.

The pullback of a representative is given by Chris Birkbeck’s `baseChangeHom` from
`TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom` (#19073).

As in `Mathlib.CategoryTheory.Subobject.Comma`, the classes of quotients of an object `M` are the
elements of `Subobject (op M)`, and the class of an epimorphism `p` is `Subobject.mk p.op`. Kernels
are not used to represent the classes, because pullback does not preserve monomorphisms.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient`: pullback of classes of quotients along
  `h`, that is, the map on subobjects of opposite objects induced by `h^*`, transported along
  `h^* g^* E ≅ g'^* E`.
* `AlgebraicGeometry.Scheme.Modules.pullbackQuotientsFunctor E`: the functor sending
  `g : T ⟶ X` to the classes of quotients of `g^* E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_mk`: the pullback of the class of an
  epimorphism `p` is the class of `AlgebraicGeometry.Scheme.Modules.baseChangeHom p h`, transported
  along `g' = h ≫ g`.
* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_id` and
  `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_pullbackQuotient`: pullback of classes of
  quotients along identities and composites.
* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_monotone`: pullback of classes of quotients
  preserves the order, in which a quotient lies below those through which it factors.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.3,
  where the quotients are locally free of a fixed rank.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X T T' T'' : Scheme.{u}} {E : X.Modules} {g : T ⟶ X} {g' : T' ⟶ X} {g'' : T'' ⟶ X}
  {h : T' ⟶ T} {h' : T'' ⟶ T'}

/-- The **pullback of a class of quotients** of `g^* E` along `h`, for `h ≫ g = g'`: the class of
`p : g^* E ⟶ M` goes to the class of `g'^* E ≅ h^* g^* E ⟶ h^* M`. -/
def pullbackQuotient (hg : h ≫ g = g') (x : Subobject (op ((pullback g).obj E))) :
    Subobject (op ((pullback g').obj E)) :=
  (Subobject.map ((pullbackCompIsoOfEq hg).inv.app E).op).obj ((pullback h).op.mapSubobject _ x)

/-- The pullback of the class of a quotient is the class of its pullback. -/
@[simp]
theorem pullbackQuotient_mk (hg : h ≫ g = g') {M : T.Modules} (p : (pullback g).obj E ⟶ M)
    [Epi p] : pullbackQuotient hg (Subobject.mk p.op) =
      Subobject.mk ((pullbackCongr hg.symm).hom.app E ≫ baseChangeHom p h).op := by
  subst hg
  rw [pullbackQuotient, Functor.mapSubobject_mk, Subobject.map_mk]
  simp [baseChangeHom_def]

/-- Pullback of classes of quotients preserves the order: if a quotient `p` factors through a
quotient `q`, then the pullback of `p` factors through the pullback of `q`. -/
theorem pullbackQuotient_monotone (hg : h ≫ g = g') :
    Monotone (pullbackQuotient (E := E) hg) :=
  (Subobject.map _).monotone.comp ((pullback h).op.mapSubobject _).monotone

/-- Pullback along the identity fixes every class of quotients. -/
@[simp]
theorem pullbackQuotient_id (x : Subobject (op ((pullback g).obj E))) :
    pullbackQuotient (Category.id_comp g) x = x := by
  obtain ⟨M, p, _, rfl⟩ := x.exists_mk_op_eq
  rw [pullbackQuotient, Functor.mapSubobject_mk, Subobject.map_mk]
  refine (Subobject.mk_op_eq_mk_op_iff _ _).mpr ⟨(pullbackId T).app M, ?_⟩
  simp [pullbackCongr_inv_app_comp_pullbackComp_inv_app_id_assoc]

/-- Pulling a class of quotients back along `h` and then along `h'` is pulling it back along
`h' ≫ h`. -/
@[simp]
theorem pullbackQuotient_pullbackQuotient (hg : h ≫ g = g') (hg' : h' ≫ g' = g'')
    (x : Subobject (op ((pullback g).obj E))) :
    pullbackQuotient hg' (pullbackQuotient hg x) =
      pullbackQuotient (h := h' ≫ h) (by rw [Category.assoc, hg, hg']) x := by
  obtain ⟨M, p, _, rfl⟩ := x.exists_mk_op_eq
  simp only [pullbackQuotient, Functor.mapSubobject_mk, Subobject.map_mk]
  refine (Subobject.mk_op_eq_mk_op_iff _ _).mpr ⟨(pullbackComp h' h).app M, ?_⟩
  have hp : (pullback h').map ((pullback h).map p) ≫ (pullbackComp h' h).hom.app M =
      (pullbackComp h' h).hom.app ((pullback g).obj E) ≫ (pullback (h' ≫ h)).map p :=
    (pullbackComp h' h).hom.naturality p
  simp [pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp_assoc hg' hg, hp]

variable (E) in
/-- The **functor of quotients of the pullbacks of `E`**. It sends a scheme `g : T ⟶ X` over `X` to
the classes of quotients of `g^* E` up to isomorphism under `g^* E`, and a morphism `T' ⟶ T` over
`X` to pullback from quotients on `T` to quotients on `T'`. -/
-- Expose the object type, so that classes of quotients can be used as elements of the functor.
@[expose, implicit_reducible]
def pullbackQuotientsFunctor : (Over X)ᵒᵖ ⥤ Type (u + 1) where
  obj T := Subobject (op ((pullback T.unop.hom).obj E))
  map φ := TypeCat.ofHom (pullbackQuotient (Over.w φ.unop))
  -- Both laws are checked on classes of quotients, where they are `pullbackQuotient_id` and
  -- `pullbackQuotient_pullbackQuotient`.
  map_id _ := ConcreteCategory.hom_ext _ _ pullbackQuotient_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x ↦
    (pullbackQuotient_pullbackQuotient (Over.w φ.unop) (Over.w ψ.unop) x).symm

/-- `pullbackQuotientsFunctor E` acts by pullback of classes of quotients. -/
@[simp]
theorem pullbackQuotientsFunctor_map_apply {T T' : (Over X)ᵒᵖ} (φ : T ⟶ T')
    (x : (pullbackQuotientsFunctor E).obj T) :
    (pullbackQuotientsFunctor E).map φ x = pullbackQuotient (Over.w φ.unop) x :=
  rfl

end AlgebraicGeometry.Scheme.Modules
