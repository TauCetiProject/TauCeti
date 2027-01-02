/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.Biproducts

/-!
# Finite projective comodules

Let `C` be a bialgebra over a commutative semiring `R`. The finitely generated comodules over `C`
whose underlying module is projective form a monoidal full subcategory. Corestriction along a
homomorphism of bialgebras restricts to a monoidal functor between these categories. When `C` is the
coordinate ring of an affine group `G` over `R`, this is the category of representations of `G` on
finite projective modules, and corestriction is the restriction of representations along a
homomorphism of groups.

In this file, a projective comodule is a comodule whose underlying module is projective. This is
not projectivity as an object of the category of comodules, which can fail over a field. Over a
semisimple ring, for example a field, the underlying module of each finitely generated comodule is
projective. Over `ℤ_ℓ`, these comodules are the lattices. Fargues and Scholze use the
representations of the groups `(\hat G ⋊ Q)^I` on finite projective modules in the definition of
excursion data.

## Main definitions

* `TauCeti.FGComoduleCat.isProjective`: the property that the underlying module is projective. It is
  closed under isomorphisms and retracts, under finite products over a commutative ring, and it is
  monoidal over a bialgebra.
* `CoalgHom.corestrictProjective`: corestriction of finite projective comodules.

## Main results

* `TauCeti.FGComoduleCat.containsZero_isProjective`: the zero comodule is projective.
* `TauCeti.FGComoduleCat.isoClosure_ofObj_le_isProjective`: comodules isomorphic to a member of a
  family of projective comodules are projective.
* `TauCeti.FGComoduleCat.isProjective_eq_top`: over a semisimple ring the underlying module is
  always projective.
* `TauCeti.FGComoduleCat.isMonoidal_isProjective`: the underlying module of the unit is projective,
  and a tensor product of comodules with projective underlying modules has the same property.
* `TauCeti.FGComoduleCat.projective_tensorPow`: the tensor powers of a comodule with projective
  underlying module have the same property.
* `TauCeti.FGComoduleCat.isProjective_hom_ext`: a morphism is determined by its linear map.
* `BialgHom.corestrictProjective_ε_apply`, and the same for `η`, `μ`, `δ`: the structure maps of the
  corestriction are the identity on elements.
* `BialgHom.monoidalCorestrictProjective`: corestriction of finite projective comodules along a
  homomorphism of bialgebras is a monoidal functor.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

universe u v w x

namespace TauCeti.FGComoduleCat

section Coalgebra

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The property of a finitely generated comodule that its underlying module is projective.
This is not projectivity as an object of the category of comodules. -/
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
  (isProjective_iff _).mp M.property

/-- Two morphisms of finite projective comodules with the same linear map are equal. -/
theorem isProjective_hom_ext {M N : (isProjective.{u, v, w} R C).FullSubcategory} {f g : M ⟶ N}
    (h : f.hom.hom.toLinearMap = g.hom.hom.toLinearMap) : f = g :=
  ObjectProperty.hom_ext _ (hom_ext_toLinearMap h)

/-- The zero comodule is projective over the ring. -/
instance containsZero_isProjective : (isProjective.{u, v, w} R C).ContainsZero where
  exists_zero := by
    have := isZero_iff_subsingleton.mp (Limits.isZero_zero (FGComoduleCat.{u, v, w} R C))
    exact ⟨_, Limits.isZero_zero (FGComoduleCat.{u, v, w} R C),
      (isProjective_iff _).mpr inferInstance⟩

instance isClosedUnderIsomorphisms_isProjective :
    (isProjective.{u, v, w} R C).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    have : Module.Projective R M := hM
    let e' : M ≃ₗ[R] N := ComoduleCat.isoToLinearEquiv (R := R) (C := C) (incl.mapIso e)
    exact Module.Projective.of_equiv e'

/-- If the comodules `Θ i` are projective over the ring, then so is every comodule isomorphic to one
of them. -/
theorem isoClosure_ofObj_le_isProjective {ι : Type*} {Θ : ι → FGComoduleCat.{u, v, w} R C}
    [∀ i, Module.Projective R (Θ i)] :
    (ObjectProperty.ofObj Θ).isoClosure ≤ isProjective R C := by
  rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact fun i ↦ (isProjective_iff _).mpr inferInstance

/-- A retract of a finite projective comodule is a finite projective comodule. -/
instance isStableUnderRetracts_isProjective :
    (isProjective.{u, v, w} R C).IsStableUnderRetracts where
  of_retract {M N} r hN := by
    have : Module.Projective R N := (isProjective_iff N).mp hN
    exact (isProjective_iff M).mpr <| .of_split r.i.hom.toLinearMap r.r.hom.toLinearMap <| by
      rw [← toLinearMap_comp, r.retract, toLinearMap_id]

end Coalgebra

/-- Over a commutative ring, projectivity of the underlying module can be checked on the image under
the forgetful functor to `ModuleCat R`, which has the same carrier by definition. -/
theorem isProjective_iff_projective_forget₂_obj {R : Type u} [CommRing R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (M : FGComoduleCat.{u, v, w} R C) :
    isProjective R C M ↔
      Module.Projective R ((forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).obj M) :=
  Iff.rfl

/-- Finite projective comodules over a commutative ring are closed under finite products. -/
instance isClosedUnderFiniteProducts_isProjective {R : Type u} [CommRing R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    (isProjective.{u, v, w} R C).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun J _ M hM ↦ by
    -- The underlying module of the biproduct is the direct sum of the underlying modules.
    let F := forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)
    have (j : J) : Module.Projective R (F.obj (M j)) :=
      (isProjective_iff_projective_forget₂_obj (M j)).mp (hM j)
    exact (isProjective_iff_projective_forget₂_obj _).mpr <|
      .of_equiv (F.mapBiproductDirectSumEquiv M).symm

/-- Over a semisimple commutative ring, for example a field, the underlying module of each finitely
generated comodule is projective. -/
theorem isProjective_eq_top (k : Type u) [CommRing k] [IsSemisimpleRing k] (C : Type v)
    [AddCommMonoid C] [Module k C] [Coalgebra k C] : isProjective.{u, v, w} k C = ⊤ :=
  top_unique fun M _ ↦
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    (isProjective_iff _).mpr (Module.projective_of_isSemisimpleRing k M)

/-- Finite projective comodules over a bialgebra contain the unit and are closed under tensor
products. So they form a monoidal category. -/
instance isMonoidal_isProjective (R : Type u) [CommSemiring R] (C : Type v) [Semiring C]
    [Bialgebra R C] : (isProjective.{u, v, u} R C).IsMonoidal where
  prop_unit := inferInstanceAs (Module.Projective R R)
  prop_tensor M N hM hN := by
    have : Module.Projective R M := hM
    have : Module.Projective R N := hN
    exact inferInstanceAs (Module.Projective R (TensorProduct R M N))

/-- The underlying module of a tensor power of a projective comodule is projective. -/
instance projective_tensorPow {R : Type u} [CommSemiring R] {C : Type v} [Semiring C]
    [Bialgebra R C] (X : FGComoduleCat.{u, v, u} R C) [hX : Module.Projective R X] (m : ℕ) :
    Module.Projective R ↥(tensorPow X m) := by
  rw [← isProjective_iff] at hX ⊢
  induction m with
  | zero => exact ObjectProperty.prop_unit _
  | succ m ih => exact ObjectProperty.prop_tensor (P₁ := isProjective R C) hX ih

end TauCeti.FGComoduleCat

namespace CoalgHom

section Coalgebra

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

-- This is not a simp lemma: `simp` proves it with `isProjective_iff` and `corestrict_obj_coe`.
/-- Corestriction does not change whether the underlying module is projective. -/
theorem isProjective_corestrict_obj_iff (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    isProjective R D ((corestrict f).obj M) ↔ isProjective R C M :=
  -- By `corestrict_obj_coe` both comodules have the same carrier, and the module structure is also
  -- the same by definition.
  (isProjective_iff _).trans (isProjective_iff M).symm

/-- Corestriction along a homomorphism of coalgebras, as a functor between the categories of
finitely generated comodules whose underlying module is projective. The underlying module does not
change. The definition is exposed, so that its values on objects and morphisms reduce to those of
`corestrict` in other statements. -/
@[expose]
def corestrictProjective (f : C →ₗc[R] D) :
    (isProjective.{u, v, x} R C).FullSubcategory ⥤ (isProjective.{u, w, x} R D).FullSubcategory :=
  (isProjective R D).lift ((isProjective R C).ι ⋙ corestrict f) fun M ↦
    (isProjective_iff _).mpr (projective_fullSubcategory_obj M)

@[simp]
theorem corestrictProjective_obj_obj (f : C →ₗc[R] D)
    (M : (isProjective.{u, v, x} R C).FullSubcategory) :
    (f.corestrictProjective.obj M).obj = (corestrict f).obj M.obj :=
  (rfl)

@[simp]
theorem corestrictProjective_map_hom (f : C →ₗc[R] D)
    {M N : (isProjective.{u, v, x} R C).FullSubcategory} (g : M ⟶ N) :
    (f.corestrictProjective.map g).hom = (corestrict f).map g.hom :=
  (rfl)

end Coalgebra

end CoalgHom

namespace BialgHom

open CoalgHom Functor.LaxMonoidal Functor.OplaxMonoidal

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- Corestriction of finite projective comodules along a homomorphism of bialgebras is monoidal,
with the tensor comparisons of `corestrict`. -/
noncomputable instance monoidalCorestrictProjective :
    (corestrictProjective.{u, v, w, u} f.toCoalgHom).Monoidal :=
  (isProjective R D).monoidalLift ((isProjective R C).ι ⋙ corestrict f.toCoalgHom) _

/-- The unit comparison of `corestrictProjective` is that of `corestrict`. -/
@[simp]
theorem corestrictProjective_ε_hom :
    (ε (corestrictProjective.{u, v, w, u} f.toCoalgHom)).hom = ε (corestrict f.toCoalgHom) :=
  ((isProjective R D).lift_ε_hom _ _).trans (by simp)

/-- The inverse unit comparison of `corestrictProjective` is that of `corestrict`. -/
@[simp]
theorem corestrictProjective_η_hom :
    (η (corestrictProjective.{u, v, w, u} f.toCoalgHom)).hom = η (corestrict f.toCoalgHom) :=
  ((isProjective R D).lift_η_hom _ _).trans (by simp)

/-- The tensor comparison of `corestrictProjective` is that of `corestrict`. -/
@[simp]
theorem corestrictProjective_μ_hom (M N : (isProjective.{u, v, u} R C).FullSubcategory) :
    (μ (corestrictProjective f.toCoalgHom) M N).hom = μ (corestrict f.toCoalgHom) M.obj N.obj :=
  ((isProjective R D).lift_μ_hom _ _ M N).trans (by simp)

/-- The inverse tensor comparison of `corestrictProjective` is that of `corestrict`. -/
@[simp]
theorem corestrictProjective_δ_hom (M N : (isProjective.{u, v, u} R C).FullSubcategory) :
    (δ (corestrictProjective f.toCoalgHom) M N).hom = δ (corestrict f.toCoalgHom) M.obj N.obj :=
  ((isProjective R D).lift_δ_hom _ _ M N).trans (by simp)

/-- The unit comparison of `corestrictProjective` is the identity on `R`. -/
-- Not `simp`, like the next three: `simp` first applies `corestrictProjective_ε_hom`.
theorem corestrictProjective_ε_apply (r : R) :
    (ε (corestrictProjective.{u, v, w, u} f.toCoalgHom)).hom.hom.toLinearMap r = r :=
  LinearMap.congr_fun ((congrArg (·.hom.toLinearMap) (corestrictProjective_ε_hom f)).trans
    (corestrict_ε_toLinearMap f)) r

/-- The inverse unit comparison of `corestrictProjective` is the identity on `R`. -/
theorem corestrictProjective_η_apply (r : R) :
    (η (corestrictProjective.{u, v, w, u} f.toCoalgHom)).hom.hom.toLinearMap r = r :=
  LinearMap.congr_fun ((congrArg (·.hom.toLinearMap) (corestrictProjective_η_hom f)).trans
    (corestrict_η_toLinearMap f)) r

variable (M N : (FGComoduleCat.isProjective.{u, v, u} R C).FullSubcategory) (x : M.obj ⊗[R] N.obj)

/-- The tensor comparison of `corestrictProjective` is the identity on the tensor product. -/
theorem corestrictProjective_μ_apply :
    (μ (corestrictProjective f.toCoalgHom) M N).hom.hom.toLinearMap x = x :=
  LinearMap.congr_fun ((congrArg (·.hom.toLinearMap) (corestrictProjective_μ_hom f M N)).trans
    (corestrict_μ_toLinearMap f _ _)) x

/-- The inverse tensor comparison of `corestrictProjective` is the identity. -/
theorem corestrictProjective_δ_apply :
    (δ (corestrictProjective f.toCoalgHom) M N).hom.hom.toLinearMap x = x :=
  LinearMap.congr_fun ((congrArg (·.hom.toLinearMap) (corestrictProjective_δ_hom f M N)).trans
    (corestrict_δ_toLinearMap f _ _)) x

end BialgHom
