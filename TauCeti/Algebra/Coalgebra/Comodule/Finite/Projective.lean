/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Finite projective comodules

Let `C` be a bialgebra over a commutative semiring `R`. The finitely generated comodules over `C`
whose underlying module is projective form a monoidal full subcategory. Corestriction along a
homomorphism of bialgebras restricts to a monoidal functor between these categories. When `C` is the
coordinate ring of an affine group `G` over `R`, this is the category of representations of `G` on
finite projective modules, and corestriction is the restriction of representations along a
homomorphism of groups.

Over a field, each finitely generated comodule is projective. Over `ℤ_ℓ`, the projective ones are
the lattices. Fargues and Scholze use these representations of the powers of the dual group in the
definition of excursion data.

## Main definitions

* `TauCeti.FGComoduleCat.isProjective`: the property that the underlying module is projective. It is
  closed under isomorphisms, and it is monoidal over a bialgebra.
* `BialgHom.corestrictProjective`: corestriction of finite projective comodules.

## Main results

* `TauCeti.FGComoduleCat.isProjective_eq_top`: over a field the property always holds.
* `TauCeti.FGComoduleCat.isMonoidal_isProjective`: the unit is projective, and a tensor product of
  projective comodules is projective.
* Corestriction of finite projective comodules is a monoidal functor.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat

universe u v w x y

namespace TauCeti.FGComoduleCat

section Coalgebra

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The property of a finitely generated comodule that its underlying module is projective. The
definition is exposed, because corestriction keeps the underlying module by definition. -/
@[expose]
def isProjective : ObjectProperty (FGComoduleCat.{u, v, w} R C) :=
  fun M ↦ Module.Projective R M

variable {R C}

@[simp]
theorem isProjective_iff (M : FGComoduleCat.{u, v, w} R C) :
    isProjective R C M ↔ Module.Projective R M :=
  Iff.rfl

/-- The underlying module of an object of the full subcategory is projective. -/
instance projective_fullSubcategory_obj (M : (isProjective.{u, v, w} R C).FullSubcategory) :
    Module.Projective R M.obj :=
  M.property

instance isClosedUnderIsomorphisms_isProjective :
    (isProjective.{u, v, w} R C).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    have : Module.Projective R M := hM
    let e' : M ≃ₗ[R] N := ComoduleCat.isoToLinearEquiv (R := R) (C := C) (incl.mapIso e)
    exact Module.Projective.of_equiv e'

end Coalgebra

/-- Over a field, each finitely generated comodule is projective. -/
theorem isProjective_eq_top (k : Type u) [Field k] (C : Type v) [AddCommMonoid C] [Module k C]
    [Coalgebra k C] : isProjective.{u, v, w} k C = ⊤ :=
  top_unique fun _ _ ↦ (isProjective_iff _).mpr inferInstance

/-- Finite projective comodules over a bialgebra contain the unit and are closed under tensor
products. So they form a monoidal category. -/
instance isMonoidal_isProjective (R : Type u) [CommSemiring R] (C : Type v) [Semiring C]
    [Bialgebra R C] : (isProjective.{u, v, u} R C).IsMonoidal where
  prop_unit := inferInstanceAs (Module.Projective R R)
  prop_tensor M N hM hN := by
    have : Module.Projective R M := hM
    have : Module.Projective R N := hN
    exact inferInstanceAs (Module.Projective R (TensorProduct R M N))

end TauCeti.FGComoduleCat

namespace BialgHom

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} {E : Type x}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] [Semiring E] [Bialgebra R E]

/-- Corestriction along a homomorphism of bialgebras, as a functor between the categories of finite
projective comodules. The underlying module does not change. The definition is exposed, so that its
values on objects and morphisms reduce to those of `corestrict` in other statements. -/
@[expose]
def corestrictProjective (f : C →ₐc[R] D) :
    (isProjective.{u, v, u} R C).FullSubcategory ⥤ (isProjective.{u, w, u} R D).FullSubcategory :=
  (isProjective R D).lift ((isProjective R C).ι ⋙ corestrict f.toCoalgHom) fun M ↦ M.property

@[simp]
theorem corestrictProjective_obj_obj (f : C →ₐc[R] D)
    (M : (isProjective.{u, v, u} R C).FullSubcategory) :
    (f.corestrictProjective.obj M).obj = (corestrict f.toCoalgHom).obj M.obj :=
  (rfl)

@[simp]
theorem corestrictProjective_map_hom (f : C →ₐc[R] D)
    {M N : (isProjective.{u, v, u} R C).FullSubcategory} (g : M ⟶ N) :
    (f.corestrictProjective.map g).hom = (corestrict f.toCoalgHom).map g.hom :=
  (rfl)

/-- Corestriction of finite projective comodules is monoidal, with the tensor comparisons of
`corestrict`. -/
noncomputable instance monoidalCorestrictProjective (f : C →ₐc[R] D) :
    f.corestrictProjective.Monoidal :=
  (isProjective R D).monoidalLift ((isProjective R C).ι ⋙ corestrict f.toCoalgHom) _

end BialgHom
