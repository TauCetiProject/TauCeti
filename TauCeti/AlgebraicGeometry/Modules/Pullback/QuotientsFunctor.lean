/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom
public import TauCeti.CategoryTheory.Subobject.Basic

/-!
# The functor of quotients of the pullbacks of a sheaf of modules

Let `E` be a sheaf of modules on a scheme `X`. For `g : T ⟶ X` consider the quotients of `g^* E`,
that is, the epimorphisms `p : g^* E ⟶ M`, up to isomorphism under `g^* E`. If `h : T' ⟶ T` and
`h ≫ g = g'`, then pulling `p` back along `h` gives the quotient `g'^* E ≅ h^* g^* E ⟶ h^* M` of
`g'^* E`, since `h^*` is right exact. This file proves that pullback of quotients is compatible
with identities and composition, so that it makes the classes of quotients into a contravariant
functor on schemes over `X`.

The map on representatives uses Chris Birkbeck’s `baseChangeHom` and its composition laws in
`TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom` (#19073).

As in `Mathlib.CategoryTheory.Subobject.Comma`, the classes of quotients of an object `M` are the
elements of `Subobject (op M)`, and the class of an epimorphism `p` is `Subobject.mk p.op`. Kernels
are not used to represent the classes, because pullback does not preserve monomorphisms.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient`: pullback of classes of quotients, given on
  representatives by `AlgebraicGeometry.Scheme.Modules.baseChangeHom` after transport.
* `AlgebraicGeometry.Scheme.Modules.pullbackQuotientsFunctor E`: the functor sending
  `g : T ⟶ X` to the classes of quotients of `g^* E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_id` and
  `AlgebraicGeometry.Scheme.Modules.pullbackQuotient_pullbackQuotient`: pullback of classes of
  quotients along identities and composites.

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
def pullbackQuotient (hg : h ≫ g = g') :
    Subobject (op ((pullback g).obj E)) → Subobject (op ((pullback g').obj E)) :=
  Subobject.lift (fun _ p _ ↦ Subobject.mk
      ((pullbackCongr hg.symm).hom.app E ≫ baseChangeHom p.unop h).op) fun _ _ p q _ _ i hi ↦
    (Subobject.mk_op_eq_mk_op_iff _ _).mpr ⟨(pullback h).mapIso i.unop.symm, by
      have hq : p.unop ≫ i.inv.unop = q.unop := by rw [← hi]; simp [← unop_comp]
      rw [Functor.mapIso_hom, Category.assoc, ← baseChangeHom_comp]
      simp [hq]⟩

/-- The pullback of the class of a quotient is the class of its pullback. -/
@[simp]
theorem pullbackQuotient_mk (hg : h ≫ g = g') {M : T.Modules} (p : (pullback g).obj E ⟶ M)
    [Epi p] : pullbackQuotient hg (Subobject.mk p.op) =
      Subobject.mk ((pullbackCongr hg.symm).hom.app E ≫ baseChangeHom p h).op := by
  rw [pullbackQuotient, Subobject.lift_mk]
  simp only [Quiver.Hom.unop_op]

/-- Pullback along the identity fixes every class of quotients. -/
@[simp]
theorem pullbackQuotient_id (x : Subobject (op ((pullback g).obj E))) :
    pullbackQuotient (Category.id_comp g) x = x := by
  obtain ⟨M, p, _, rfl⟩ := x.exists_mk_op_eq
  rw [pullbackQuotient_mk]
  refine (Subobject.mk_op_eq_mk_op_iff _ _).mpr ⟨(pullbackId T).app M, ?_⟩
  have hp : (pullback (𝟙 T)).map p ≫ (pullbackId T).hom.app M =
      (pullbackId T).hom.app ((pullback g).obj E) ≫ p :=
    (pullbackId T).hom.naturality p
  rw [Iso.app_hom, baseChangeHom_def, Category.assoc, Category.assoc, hp]
  rw [pseudofunctor_right_unitality_app_assoc]
  simp [pullbackCongr]

/-- Pulling a class of quotients back along `h` and then along `h'` is pulling it back along
`h' ≫ h`. -/
@[simp]
theorem pullbackQuotient_pullbackQuotient (hg : h ≫ g = g') (hg' : h' ≫ g' = g'')
    (x : Subobject (op ((pullback g).obj E))) :
    pullbackQuotient hg' (pullbackQuotient hg x) =
      pullbackQuotient (h := h' ≫ h) (by rw [Category.assoc, hg, hg']) x := by
  obtain ⟨M, p, _, rfl⟩ := x.exists_mk_op_eq
  simp only [pullbackQuotient_mk]
  refine (Subobject.mk_op_eq_mk_op_iff _ _).mpr ⟨(pullbackComp h' h).app M, ?_⟩
  subst hg hg'
  have hp := baseChangeHom_pullbackComp_inv_app_comp (f' := h) p (𝟙 _) h'
  simp only [Category.comp_id, baseChangeHom_def] at hp
  simp only [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Iso.app_hom, baseChangeHom_def]
  rw [hp, (pullback h').map_id]
  -- The comparison targets the composite functor at M, while map_id gives the iterated
  -- application of the two pullback functors.
  erw [Category.comp_id ((pullbackComp h' h).inv.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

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
