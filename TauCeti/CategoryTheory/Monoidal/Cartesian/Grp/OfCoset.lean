/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# A coset in a group object, with a point, is a group object

Let `A` be a group object of a cartesian monoidal category `C` and `i : X ⟶ A` a monomorphism whose
image is stable under `(x, y, z) ↦ x * y⁻¹ * z` on `T`-points, for every `T`. A point `a` of `X`
turns `X` into a group, with unit `a` and product `(x, y) ↦ x * a⁻¹ * y` computed in `A`: right
translation by `a⁻¹` identifies `X` with a subgroup of `A`, so that `X` is a coset of that
subgroup in the sense of the functor of points.

The construction is made after a change of category. For an adjunction `adj : L ⊣ R` between `D`
and `C` and a point `a : L.obj (𝟙_ D) ⟶ X`, the object `R.obj X` of `D` is a group object
(`CategoryTheory.Adjunction.grpObjOfPointedCoset`): its `T`-points are the maps `L.obj T ⟶ X`,
which right translation by the inverse of `a` identifies with a subgroup of the group of maps
`L.obj T ⟶ A` (`TauCeti.GrpObj.translateSubgroup`). The group structure is Mathlib's
`CategoryTheory.GrpObj.ofRepresentableBy`, applied to the presheaf of these subgroups. For
schemes, `L` is the functor that regards a scheme over `S'` as a scheme over `S` along `S' ⟶ S` and
`R` is base change: such an `X` in a group scheme over `S` becomes a group scheme after base change
to `S'` as soon as it has a point with values in `S'`. The case `L = R = 𝟭 C` is the statement of
the first paragraph.

## Main definitions

* `TauCeti.GrpObj.translateSubgroup`: the subgroup of `L.obj T ⟶ A` of the right translates
  by the inverse of `a` of the `L.obj T`-points of `X`.
* `TauCeti.GrpObj.translatePresheaf`: these subgroups as a presheaf of groups on `D`.
* `CategoryTheory.Adjunction.translatePresheafRepresentableBy`: the underlying presheaf of sets
  (`translatePresheaf ⋙ forget _`) is represented by `R.obj X`.
* `CategoryTheory.Adjunction.grpObjOfPointedCoset`: the resulting structure of a group object on
  `R.obj X`, given by `CategoryTheory.GrpObj.ofRepresentableBy`.
* `CategoryTheory.Adjunction.grpObjOfPointedCoset.homMulEquiv`: the group of `T`-points of
  `R.obj X` is isomorphic to `translateSubgroup`.

## Main results

* `CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_one`,
  `CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_mul_comp`,
  `CategoryTheory.Adjunction.grpObjOfPointedCoset.homEquiv_symm_inv_comp`: the unit of this group
  is `a`, its product is `(x, y) ↦ x * a⁻¹ * y` and its inverse is `x ↦ a * x⁻¹ * a`.

## References

* R. Baer, *Zur Einführung des Scharbegriffs*, J. Reine Angew. Math. 160 (1929), pp. 199–207, for
  the operation `(x, y, z) ↦ x * y⁻¹ * z` on a coset and the group that a point makes of it.
* Mathlib's `CategoryTheory.GrpObj.ofRepresentableBy` (with `MonObj.ofRepresentableBy`), which
  supplies the group structure on `R.obj X` and its unit and product.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
  {A X : C} [GrpObj A] {i : X ⟶ A}
  (hi : ∀ ⦃T : C⦄ (x y z : T ⟶ X), ∃ w : T ⟶ X, w ≫ i = x ≫ i * (y ≫ i)⁻¹ * z ≫ i)
  (a : L.obj (𝟙_ D) ⟶ X)

namespace TauCeti.GrpObj

include hi in
/-- For `i : X ⟶ A` with image stable under `(x, y, z) ↦ x * y⁻¹ * z` and a point `a` of `X`, the
right translates by the inverse of `a` of the `L.obj T`-points of `X` form a subgroup of the group
of `L.obj T`-points of `A`. -/
def translateSubgroup (T : D) : Subgroup (L.obj T ⟶ A) where
  carrier := Set.range fun x : L.obj T ⟶ X ↦ x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hi x (L.map (toUnit T) ≫ a) y
    exact ⟨w, by simp [hw, _root_.mul_assoc]⟩
  one_mem' := ⟨L.map (toUnit T) ≫ a, by simp⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hi (L.map (toUnit T) ≫ a) x (L.map (toUnit T) ≫ a)
    exact ⟨w, by simp [hw, _root_.mul_assoc]⟩

/-- An `L.obj T`-point of `A` is in `translateSubgroup` exactly when it is the right translate by
the inverse of `a` of an `L.obj T`-point of `X`. -/
@[simp]
theorem mem_translateSubgroup_iff {T : D} {g : L.obj T ⟶ A} :
    g ∈ translateSubgroup hi a T ↔
      ∃ x : L.obj T ⟶ X, x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ = g :=
  Iff.rfl

/-- Right translation by the inverse of `a` commutes with precomposition: for `f : T' ⟶ T` and
`x : L.obj T ⟶ X`, the translate of `x` precomposed with `L.map f` is the translate of
`L.map f ≫ x`. -/
theorem map_comp_comp_mul_inv {T T' : D} (f : T' ⟶ T) (x : L.obj T ⟶ X) :
    L.map f ≫ (x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹) =
      (L.map f ≫ x) ≫ i * (L.map (toUnit T') ≫ a ≫ i)⁻¹ := by
  rw [comp_mul, GrpObj.comp_inv, ← L.map_comp_assoc, comp_toUnit, Category.assoc]

/-- The subgroups `translateSubgroup hi a T` as a presheaf of groups in `T`, with precomposition as
restriction maps. Its body is exposed: the groups of sections are `translateSubgroup`, which
`Adjunction.translatePresheafRepresentableBy` and the restriction lemma
`coe_translatePresheaf_map_apply` state in their types. -/
@[expose]
def translatePresheaf : Dᵒᵖ ⥤ GrpCat.{v₁} where
  obj T := GrpCat.of (translateSubgroup hi a T.unop)
  map {T T'} g := GrpCat.ofHom
    { toFun y := ⟨L.map g.unop ≫ y.val, by
        obtain ⟨_, x, rfl⟩ := y
        exact ⟨L.map g.unop ≫ x, (map_comp_comp_mul_inv a g.unop x).symm⟩⟩
      map_one' := Subtype.ext (comp_one _)
      map_mul' y z := Subtype.ext (comp_mul _ _ _) }
  map_id T := by
    ext y
    simp
  map_comp f g := by
    ext y
    simp

/-- The restriction maps of `translatePresheaf` are precomposition. -/
@[simp]
theorem coe_translatePresheaf_map_apply {T T' : Dᵒᵖ} (g : T ⟶ T')
    (y : translateSubgroup hi a T.unop) :
    Subtype.val (α := L.obj T'.unop ⟶ A) ((translatePresheaf hi a).map g y) =
      L.map g.unop ≫ (y : L.obj T.unop ⟶ A) :=
  (rfl)

variable [Mono i]

/-- Right translation by the inverse of `a`, as a bijection from the `L.obj T`-points of `X` to
`translateSubgroup hi a T`. -/
noncomputable def translateEquiv (T : D) : (L.obj T ⟶ X) ≃ translateSubgroup hi a T :=
  Equiv.ofInjective (fun x ↦ x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹)
    fun _ _ h ↦ (cancel_mono i).1 (mul_right_cancel h)

/-- `translateEquiv` is right translation by the inverse of `a`, composed with `i`. -/
@[simp]
theorem coe_translateEquiv_apply (T : D) (x : L.obj T ⟶ X) :
    (translateEquiv hi a T x : L.obj T ⟶ A) = x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ :=
  (rfl)

end TauCeti.GrpObj

namespace CategoryTheory.Adjunction

open TauCeti.GrpObj

variable [Mono i]

/-- The underlying presheaf of sets `translatePresheaf hi a ⋙ forget _` on `D` is represented by
`R.obj X`: a map `T ⟶ R.obj X` corresponds to a map `L.obj T ⟶ X` by the adjunction, and that to
its right translate by the inverse of `a`. The group structure on `R.obj X` that this induces is
`CategoryTheory.Adjunction.grpObjOfPointedCoset`. -/
noncomputable def translatePresheafRepresentableBy :
    (translatePresheaf hi a ⋙ forget _).RepresentableBy (R.obj X) where
  homEquiv {T} := (adj.homEquiv T X).symm.trans (translateEquiv hi a T)
  homEquiv_comp {T T'} g f := Subtype.ext <| by
    -- Both sides lie in `(translatePresheaf hi a ⋙ forget _).obj (op T)`, which is the subgroup
    -- `translateSubgroup hi a T` only after unfolding, so `simp` cannot apply `Equiv.trans_apply`
    -- or `coe_translatePresheaf_map_apply` there. `change` states the equation on the underlying
    -- maps `L.obj T ⟶ A`, by the definitions of `homEquiv` and of the restriction maps, which are
    -- also the statements of `coe_translateEquiv_apply` and `coe_translatePresheaf_map_apply`.
    change (adj.homEquiv T X).symm (g ≫ f) ≫ i * _ =
      L.map g ≫ ((adj.homEquiv T' X).symm f ≫ i * _)
    rw [Adjunction.homEquiv_naturality_left_symm, map_comp_comp_mul_inv]

/-- **A coset with a point is a group.** Let `A` be a group object of `C`, `i : X ⟶ A` a
monomorphism whose image is stable under `(x, y, z) ↦ x * y⁻¹ * z` on `T`-points for every `T`,
`adj : L ⊣ R` an adjunction between `D` and `C`, and `a : L.obj (𝟙_ D) ⟶ X` a point. Then
`R.obj X` is a group object of `D`: the product of two points is `x * a⁻¹ * y`, computed in `A`. -/
@[instance_reducible]
noncomputable def grpObjOfPointedCoset : GrpObj (R.obj X) :=
  .ofRepresentableBy _ (translatePresheaf hi a) (adj.translatePresheafRepresentableBy hi a)

namespace grpObjOfPointedCoset

/-- For the group structure `grpObjOfPointedCoset`, the `T`-points of `R.obj X` form a group
isomorphic to `translateSubgroup hi a T`: a map `T ⟶ R.obj X` goes to the right translate by the
inverse of `a` of the corresponding map `L.obj T ⟶ X`. -/
noncomputable def homMulEquiv (T : D) :
    letI := adj.grpObjOfPointedCoset hi a
    (T ⟶ R.obj X) ≃* translateSubgroup hi a T :=
  (adj.translatePresheafRepresentableBy hi a).homMulEquiv T

/-- `homMulEquiv` sends a map `T ⟶ R.obj X` to the right translate by the inverse of `a` of the
corresponding map `L.obj T ⟶ X`. -/
@[simp]
theorem coe_homMulEquiv_apply {T : D} (x : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (homMulEquiv adj hi a T x : L.obj T ⟶ A) =
      (adj.homEquiv T X).symm x ≫ i * (L.map (toUnit T) ≫ a ≫ i)⁻¹ := by
  -- `homMulEquiv` is the representing bijection (`Functor.RepresentableBy.homMulEquiv_apply`),
  -- which for `translatePresheafRepresentableBy` is by definition the adjunction followed by
  -- `translateEquiv`, whose value is given by `coe_translateEquiv_apply`.
  exact (congrArg Subtype.val (Functor.RepresentableBy.homMulEquiv_apply _ x)).trans
    (coe_translateEquiv_apply hi a T _)

/-- The unit of the group `R.obj X` is the point `a`: a unit map `T ⟶ R.obj X` corresponds by the
adjunction to the constant map `L.obj T ⟶ X` with value `a`. -/
@[simp]
theorem homEquiv_symm_one (T : D) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm (1 : T ⟶ R.obj X) = L.map (toUnit T) ≫ a := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_one (homMulEquiv adj hi a T))
  rw [coe_homMulEquiv_apply, OneMemClass.coe_one, mul_inv_eq_one] at h
  exact (cancel_mono i).1 (h.trans (Category.assoc _ _ _).symm)

/-- The product of the group `R.obj X` is `(x, y) ↦ x * a⁻¹ * y`, computed in `A`: for maps
`x y : T ⟶ R.obj X`, with `x'` and `y'` the corresponding maps `L.obj T ⟶ X`, the product `x * y`
corresponds to the map whose composition with `i` is `x' * a⁻¹ * y'`. -/
@[simp]
theorem homEquiv_symm_mul_comp {T : D} (x y : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm (x * y) ≫ i = (adj.homEquiv T X).symm x ≫ i *
      (L.map (toUnit T) ≫ a ≫ i)⁻¹ * (adj.homEquiv T X).symm y ≫ i := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_mul (homMulEquiv adj hi a T) x y)
  rwa [Subgroup.coe_mul, coe_homMulEquiv_apply, coe_homMulEquiv_apply, coe_homMulEquiv_apply,
    ← _root_.mul_assoc, mul_left_inj] at h

/-- The inverse of the group `R.obj X` is `x ↦ a * x⁻¹ * a`, computed in `A`: for a map
`x : T ⟶ R.obj X`, with `x'` the corresponding map `L.obj T ⟶ X`, the inverse `x⁻¹` corresponds
to the map whose composition with `i` is `a * x'⁻¹ * a`. -/
@[simp]
theorem homEquiv_symm_inv_comp {T : D} (x : T ⟶ R.obj X) :
    letI := adj.grpObjOfPointedCoset hi a
    (adj.homEquiv T X).symm x⁻¹ ≫ i = (L.map (toUnit T) ≫ a ≫ i) *
      ((adj.homEquiv T X).symm x ≫ i)⁻¹ * (L.map (toUnit T) ≫ a ≫ i) := by
  let := adj.grpObjOfPointedCoset hi a
  have h := congrArg Subtype.val (map_inv (homMulEquiv adj hi a T) x)
  rwa [Subgroup.coe_inv, coe_homMulEquiv_apply, coe_homMulEquiv_apply, _root_.mul_inv_rev,
    _root_.inv_inv, mul_inv_eq_iff_eq_mul] at h

end grpObjOfPointedCoset

end CategoryTheory.Adjunction
