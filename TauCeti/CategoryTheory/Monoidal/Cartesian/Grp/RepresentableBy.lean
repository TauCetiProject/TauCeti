/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The points of a group object built from a representing presheaf

Let `D` be a cartesian monoidal category, `F` a presheaf of groups on `D` and `Y` an object of `D`
that represents the underlying presheaf of sets of `F`. Mathlib's `GrpObj.ofRepresentableBy` makes
`Y` a group object. This file shows that the representing bijection `(T ⟶ Y) ≃ F.obj (op T)` is
then an isomorphism of groups, for `F` with values in groups of any universe. Mathlib's
`yonedaGrpObjIsoOfRepresentableBy` gives the same isomorphism only when the groups of `F` lie in
the universe of the morphisms of `D`. A representing object for an additive
commutative group presheaf also represents the same presheaf in multiplicative notation.

Dually, let `C` be a category whose opposite is cartesian monoidal, `F` a functor from `C` to
groups and `T` an object of `C` that corepresents the underlying functor to sets of `F`. Then
`op T` is a group object of `Cᵒᵖ` (`CategoryTheory.Functor.grpObjOfCorepresentableBy`): the
corepresentation is a representation of a presheaf of groups on `Cᵒᵖ`, to which
`GrpObj.ofRepresentableBy` applies.

## Main definitions

* `CategoryTheory.Functor.RepresentableBy.homMulEquiv`: the representing bijection as an
  isomorphism of groups.
* `CategoryTheory.Functor.RepresentableBy.toMultiplicative`: the representing bijection with
  values written multiplicatively.
* `CategoryTheory.Functor.RepresentableBy.homMulEquivOfMapMul`: the same bijection as a
  multiplicative equivalence when the pointwise group law agrees with addition. Its evaluation
  laws cover the unit, powers, finite products, inverses, and division.
* `CategoryTheory.Functor.grpObjOfCorepresentableBy`: the group object structure on the opposite
  of an object corepresenting a functor to groups.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe w v u

namespace CategoryTheory.Functor.RepresentableBy

section Additive

variable {C : Type u} [Category.{v} C] {Y : C}

/-- A representation of an additive commutative group presheaf, written multiplicatively. -/
def toMultiplicative {A : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    (e : (A ⋙ forget AddCommGrpCat).RepresentableBy Y) :
    ((A ⋙ AddCommGrpCat.toCommGrp) ⋙ forget CommGrpCat).RepresentableBy Y :=
  e.ofIso (NatIso.ofComponents (fun _ ↦ Equiv.toIso Multiplicative.ofAdd) fun _ ↦ rfl)

/-- The multiplicative representation sends a morphism to the multiplicative form of its
additive class. -/
theorem toMultiplicative_homEquiv' {A : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    (e : (A ⋙ forget AddCommGrpCat).RepresentableBy Y) {T : C} (a : T ⟶ Y) :
    e.toMultiplicative.homEquiv' a = Multiplicative.ofAdd (e.homEquiv a) :=
  (rfl)

variable [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {M T : C}
  (r : (F ⋙ forget AddCommGrpCat).RepresentableBy M)

section Monoid

variable [MonObj M]
  (hmul : ∀ a b : T ⟶ M, r.homEquiv (a * b) = r.homEquiv a + r.homEquiv b)

/-- A representing equivalence that sends multiplication to addition is a multiplicative
equivalence to the multiplicative form of the represented sections. -/
def homMulEquivOfMapMul : (T ⟶ M) ≃* Multiplicative (F.obj (op T)) where
  toEquiv := r.toMultiplicative.homEquiv'
  map_mul' a b := by
    -- Expose the native representing bijection in the structure field.
    change r.toMultiplicative.homEquiv' (a * b) =
      r.toMultiplicative.homEquiv' a * r.toMultiplicative.homEquiv' b
    simp only [r.toMultiplicative_homEquiv']
    exact congrArg Multiplicative.ofAdd (hmul a b)

/-- The forward map is the representing equivalence with values written multiplicatively. -/
@[simp]
theorem homMulEquivOfMapMul_apply (a : T ⟶ M) :
    r.homMulEquivOfMapMul hmul a = Multiplicative.ofAdd (r.homEquiv a) :=
  r.toMultiplicative_homEquiv' a

/-- The inverse map interprets the additive section as a point of the representing object. -/
@[simp]
theorem homMulEquivOfMapMul_symm_apply (b : Multiplicative (F.obj (op T))) :
    (r.homMulEquivOfMapMul hmul).symm b = r.homEquiv.symm b.toAdd := (rfl)

/-- The additive section underlying the bundled value is the original representing value. -/
theorem homMulEquivOfMapMul_toAdd (a : T ⟶ M) :
    (r.homMulEquivOfMapMul hmul a).toAdd = r.homEquiv a := by
  rw [r.homMulEquivOfMapMul_apply]
  rfl

include hmul in
/-- A multiplicative representing equivalence sends the unit point to the zero section. -/
theorem homEquiv_one_of_map_mul : r.homEquiv (1 : T ⟶ M) = 0 := by
  -- The carrier of `F.obj (op T)` is its value under the forgetful functor.
  simpa only [r.homMulEquivOfMapMul_toAdd hmul, toAdd_one] using!
    congrArg Multiplicative.toAdd (map_one (r.homMulEquivOfMapMul hmul))

include hmul in
/-- A multiplicative representing equivalence sends powers of a point to multiples of its
section. -/
theorem homEquiv_pow_of_map_mul (a : T ⟶ M) (n : ℕ) :
    r.homEquiv (a ^ n) = n • r.homEquiv a := by
  simpa only [r.homMulEquivOfMapMul_toAdd hmul, toAdd_pow] using!
    congrArg Multiplicative.toAdd (map_pow (r.homMulEquivOfMapMul hmul) a n)

include hmul in
/-- A multiplicative representing equivalence sends products of points to sums of sections. -/
theorem homEquiv_prod_of_map_mul [BraidedCategory C] [IsCommMonObj M]
    {I : Type*} (s : Finset I) (a : I → (T ⟶ M)) :
    r.homEquiv (∏ i ∈ s, a i) = ∑ i ∈ s, r.homEquiv (a i) := by
  simpa only [r.homMulEquivOfMapMul_toAdd hmul, toAdd_prod] using!
    congrArg Multiplicative.toAdd (map_prod (r.homMulEquivOfMapMul hmul) a s)

end Monoid

section Group

variable [GrpObj M] (hmul : ∀ a b : T ⟶ M, r.homEquiv (a * b) = r.homEquiv a + r.homEquiv b)

include hmul in
/-- A multiplicative representing equivalence sends an inverse point to the negative section. -/
theorem homEquiv_inv_of_map_mul (a : T ⟶ M) :
    r.homEquiv a⁻¹ = -(r.homEquiv a) := by
  simpa only [r.homMulEquivOfMapMul_toAdd hmul, toAdd_inv] using!
    congrArg Multiplicative.toAdd (_root_.map_inv (r.homMulEquivOfMapMul hmul) a)

include hmul in
/-- A multiplicative representing equivalence sends a quotient of points to the difference of
their sections. -/
theorem homEquiv_div_of_map_mul (a b : T ⟶ M) :
    r.homEquiv (a / b) = r.homEquiv a - r.homEquiv b := by
  simpa only [r.homMulEquivOfMapMul_toAdd hmul, toAdd_div] using!
    congrArg Multiplicative.toAdd (map_div (r.homMulEquivOfMapMul hmul) a b)

end Group

end Additive

section Multiplicative

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {F : Cᵒᵖ ⥤ MonCat.{w}} {M T : C} [MonObj M]
  (r : (F ⋙ forget MonCat).RepresentableBy M)
  (hmul : let e : (T ⟶ M) ≃ F.obj (op T) := r.homEquiv
    ∀ a b, e (a * b) = e a * e b)

/-- A multiplicative representing bijection bundles as a multiplicative equivalence. -/
def homMulEquivOfMapMulMonCat : (T ⟶ M) ≃* F.obj (op T) where
  toEquiv := r.homEquiv
  map_mul' := hmul

/-- The bundled map evaluates by the representing bijection. -/
@[simp]
theorem homMulEquivOfMapMulMonCat_apply (a : T ⟶ M) :
    r.homMulEquivOfMapMulMonCat hmul a = r.homEquiv a := by
  unfold homMulEquivOfMapMulMonCat
  rfl

/-- The bundled inverse evaluates by the inverse representing bijection. -/
@[simp]
theorem homMulEquivOfMapMulMonCat_symm_apply (b : F.obj (op T)) :
    (r.homMulEquivOfMapMulMonCat hmul).symm b = r.homEquiv.symm b := by
  unfold homMulEquivOfMapMulMonCat
  rfl

/-- Recover a parameter before simplifying the forward map on a product. -/
@[simp↓]
theorem homMulEquivOfMapMulMonCat_symm_apply_apply (a : T ⟶ M) :
    (r.homMulEquivOfMapMulMonCat hmul).symm (r.homMulEquivOfMapMulMonCat hmul a) = a :=
  MulEquiv.symm_apply_apply _ _

include hmul in
/-- A multiplicative representing bijection sends the unit to the unit. -/
theorem homEquiv_one_of_map_mul_monCat :
    let e : (T ⟶ M) ≃ F.obj (op T) := r.homEquiv
    e 1 = 1 := by
  simpa only [homMulEquivOfMapMulMonCat_apply] using (r.homMulEquivOfMapMulMonCat hmul).map_one

end Multiplicative

/-- A multiplicative representing bijection on a group object preserves inversion. -/
theorem homEquiv_inv_of_map_mul_grpCat {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {F : Cᵒᵖ ⥤ GrpCat.{w}} {M T : C} [GrpObj M]
    (r : (F ⋙ forget GrpCat).RepresentableBy M)
    (hmul : ∀ a b : T ⟶ M, r.homEquiv (a * b) = r.homEquiv a * r.homEquiv b)
    (a : T ⟶ M) : r.homEquiv a⁻¹ = (r.homEquiv a)⁻¹ := by
  let e : (T ⟶ M) ≃* F.obj (op T) := ⟨r.homEquiv, hmul⟩
  exact e.map_inv a

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] {Y : D}
  {F : Dᵒᵖ ⥤ GrpCat.{w}} (α : (F ⋙ forget _).RepresentableBy Y)

/-- If `Y` represents the underlying presheaf of sets of a presheaf of groups `F`, then for the
group structure `GrpObj.ofRepresentableBy Y F α` the representing bijection `α.homEquiv'` is an
isomorphism of groups `(T ⟶ Y) ≃* F.obj (op T)`. Unlike Mathlib's
`yonedaGrpObjIsoOfRepresentableBy`, `F` may take values in groups of any universe `w`. -/
noncomputable def homMulEquiv (T : D) :
    letI := GrpObj.ofRepresentableBy Y F α
    (T ⟶ Y) ≃* F.obj (op T) :=
  letI := GrpObj.ofRepresentableBy Y F α
  -- The `MonObj` field of `GrpObj.ofRepresentableBy` uses the same forgotten monoid presheaf.
  Functor.RepresentableBy.homMulEquivOfMonCat (F := F ⋙ forget₂ GrpCat MonCat) α T

/-- `Functor.RepresentableBy.homMulEquiv` is the representing bijection `α.homEquiv'`. -/
@[simp]
theorem homMulEquiv_apply {T : D} (x : T ⟶ Y) :
    letI := GrpObj.ofRepresentableBy Y F α
    α.homMulEquiv T x = α.homEquiv' x :=
  Functor.RepresentableBy.homMulEquivOfMonCat_apply (F := F ⋙ forget₂ GrpCat MonCat) α x

/-- The inverse group isomorphism sends a presheaf element to its representing point. -/
@[simp]
theorem homMulEquiv_symm_apply {T : D} (x : F.obj (op T)) :
    letI := GrpObj.ofRepresentableBy Y F α
    (α.homMulEquiv T).symm x = α.homEquiv'.symm x :=
  Functor.RepresentableBy.homMulEquivOfMonCat_symm_apply (F := F ⋙ forget₂ GrpCat MonCat) α x

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory Cᵒᵖ] (F : C ⥤ GrpCat.{w})
  {T : C} (e : (F ⋙ forget GrpCat.{w}).CorepresentableBy T)

/-- If `T` corepresents the underlying functor to sets of a functor `F` from `C` to groups, and
the opposite category `Cᵒᵖ` is cartesian monoidal, then `op T` is a group object of `Cᵒᵖ`: the
structure `GrpObj.ofRepresentableBy` of the presheaf of groups `unopUnop C ⋙ F` on `Cᵒᵖ`, which
`op T` represents (`CategoryTheory.Functor.CorepresentableBy.unopUnop`). Its group of morphisms
from `op A` is `F.obj A`, through `CategoryTheory.Functor.RepresentableBy.homMulEquiv`. -/
@[expose, instance_reducible]
noncomputable def grpObjOfCorepresentableBy : GrpObj (op T) :=
  GrpObj.ofRepresentableBy (op T) (unopUnop C ⋙ F) e.unopUnop

end CategoryTheory.Functor
