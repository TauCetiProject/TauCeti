/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Yoneda
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Monoid homomorphisms detected on points

In a cartesian monoidal category every hom-set `X ⟶ M` into a monoid object `M` is a monoid
(`CategoryTheory.MonObj.Hom.monoid`). A morphism `f : M ⟶ N` of monoid objects is a monoid
homomorphism (`IsMonHom f`) exactly when postcomposition with `f` preserves the unit and the
multiplication of these point monoids for every test object `X`. Mathlib proves the forward
direction as `MonObj.one_comp` and `MonObj.mul_comp`; this file adds the converse, which tests the
unit on the tensor unit and the multiplication on the universal pair of points
`fst M M, snd M M : M ⊗ M ⟶ M`. When the target is a group object, compatibility with the
multiplication already implies compatibility with the unit.

For group schemes over a base `S` this is the statement that a morphism in `Over S` is a
homomorphism exactly when it is one on `T`-valued points for every `S`-scheme `T`.

A natural transformation of represented monoid presheaves induces a homomorphism of the
representing objects with their monoid structures transported by `MonObj.ofRepresentableBy`.
Finite products of points commute with precomposition and with postcomposition by a monoid
homomorphism.

## Main declarations

* `CategoryTheory.isMonHom_iff_forall_one_comp_mul_comp`: `IsMonHom f` holds exactly when
  postcomposition with `f` preserves the unit and multiplication of all point monoids. Its
  additive form is `CategoryTheory.isAddMonHom_iff_forall_zero_comp_add_comp`.
* `CategoryTheory.isMonHom_iff_mul_hom`: a morphism into a group object is a monoid homomorphism
  exactly when it is compatible with the multiplications.
* `CategoryTheory.Adjunction.homMulEquiv`: transposition along an adjunction with a monoidal right
  adjoint, as an isomorphism of point monoids. Both directions of `adj.homEquiv` preserve units,
  products and natural powers (`CategoryTheory.Adjunction.homMulEquiv_one`, `homMulEquiv_mul`,
  `homMulEquiv_pow` and their `_symm_` forms), and for group objects inverses and integer powers
  (`homMulEquiv_inv`, `homMulEquiv_zpow`).
* `CategoryTheory.homMulEquivToProd`: the points of a product `M ⊗ N` of monoid objects are the
  pairs of points of `M` and `N`, as monoids.
* `CategoryTheory.Functor.mapSection`: a monoidal functor carries the global sections of `M` to
  those of `F.obj M`, as a monoid homomorphism.
* `CategoryTheory.Functor.RepresentableBy.isMonHom_homOfNatTrans`: the morphism of representing
  objects induced by a natural transformation preserves the transported monoid structures.
* `CategoryTheory.MonObj.comp_prod` and `CategoryTheory.MonObj.prod_comp`: composition laws for
  finite products of points.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Opposite
open scoped CategoryTheory.MonObj CategoryTheory.AddMonObj

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- On points, the monoid-valued Yoneda restriction acts by precomposition. -/
@[simp↓]
theorem yonedaMonObj_map_hom_apply (M : C) [MonObj M] {X Y : Cᵒᵖ} (φ : X ⟶ Y)
    (x : unop X ⟶ M) : ((yonedaMonObj M).map φ).hom x = φ.unop ≫ x := by
  rw [yonedaMonObj_map]
  -- The underlying function of `MonCat.ofHom` is the function of the bundled homomorphism.
  rfl

/-- The unit-valued point from a monoid object to a monoid object is a monoid homomorphism. -/
instance instIsMonHomOne (X Y : C) [MonObj X] [MonObj Y] : IsMonHom (1 : X ⟶ Y) := by
  rw [Hom.one_def]
  infer_instance

/-- A morphism of monoid objects in a cartesian monoidal category is a monoid homomorphism exactly
when, for every test object `X`, postcomposition with it preserves the unit and the multiplication
of the monoid `X ⟶ M` of `X`-valued points. -/
@[to_additive /-- A morphism of additive monoid objects in a cartesian monoidal category is an
additive monoid homomorphism exactly when, for every test object `X`, postcomposition with it
preserves the zero and the addition of the additive monoid `X ⟶ M` of `X`-valued points. -/]
theorem isMonHom_iff_forall_one_comp_mul_comp {M N : C} [MonObj M] [MonObj N] (f : M ⟶ N) :
    IsMonHom f ↔ ∀ X : C, (1 : X ⟶ M) ≫ f = 1 ∧
      ∀ x y : X ⟶ M, (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
  refine ⟨fun _ X ↦ ⟨MonObj.one_comp f, fun x y ↦ MonObj.mul_comp x y f⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · -- The unit is the unit point over the tensor unit.
    simpa [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _)] using (h (𝟙_ C)).1
  · -- The multiplication is the product of the two universal points `fst` and `snd`.
    simpa [Hom.mul_def, lift_fst_snd, lift_fst_comp_snd_comp] using
      (h (M ⊗ M)).2 (fst M M) (snd M M)

/-- A morphism from a monoid object to a group object is a monoid homomorphism as soon as it is
compatible with the multiplications: compatibility with the units follows, since the image of the
unit point is an idempotent of the group of points of the target. -/
@[to_additive /-- A morphism from an additive monoid object to an additive group object is an
additive monoid homomorphism as soon as it is compatible with the additions: compatibility with
the zeros follows, since the image of the zero point is an idempotent of the additive group of
points of the target. -/]
theorem isMonHom_iff_mul_hom {M N : C} [MonObj M] [GrpObj N] (f : M ⟶ N) :
    IsMonHom f ↔ μ ≫ f = (f ⊗ₘ f) ≫ μ := by
  refine ⟨fun _ ↦ IsMonHom.mul_hom f, fun h ↦ ⟨?_, h⟩⟩
  have idem : (η[M] ≫ f) * (η[M] ≫ f) = η[M] ≫ f := by
    calc (η[M] ≫ f) * (η[M] ≫ f) = (η[M] * η[M]) ≫ f := by
          rw [Hom.mul_def, Hom.mul_def, Category.assoc, h, lift_map_assoc]
      _ = η[M] ≫ f := by rw [MonObj.one_eq_one M, _root_.one_mul]
  rw [MonObj.one_eq_one N]
  exact mul_eq_left.mp idem

namespace Adjunction

open scoped Obj

universe v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D] {L : D ⥤ C} {F : C ⥤ D}
  [F.Monoidal]

/-- **Transposition preserves the multiplication of points.** For `L ⊣ F` with `F` monoidal and a
monoid object `M`, the bijection `adj.homEquiv T M` between the points of `M` over `L T` and the
points of `F M` over `T` is an isomorphism of monoids. -/
def homMulEquiv (adj : L ⊣ F) (T : D) (M : C) [MonObj M] :
    (L.obj T ⟶ M) ≃* (T ⟶ F.obj M) where
  toEquiv := adj.homEquiv T M
  map_mul' x y := by simp [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

/-- The isomorphism of point monoids is transposition along the adjunction. -/
@[simp]
theorem homMulEquiv_apply (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x : L.obj T ⟶ M) :
    adj.homMulEquiv T M x = adj.homEquiv T M x :=
  (rfl)

/-- The inverse of the isomorphism of point monoids is transposition along the adjunction. -/
@[simp]
theorem homMulEquiv_symm_apply (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x : T ⟶ F.obj M) :
    (adj.homMulEquiv T M).symm x = (adj.homEquiv T M).symm x :=
  (rfl)

/-- Transposition along the adjunction sends the unit point to the unit point. -/
@[simp]
theorem homMulEquiv_one (adj : L ⊣ F) {T : D} {M : C} [MonObj M] : adj.homEquiv T M 1 = 1 :=
  map_one (adj.homMulEquiv T M)

/-- Transposition along the adjunction preserves products of points. -/
@[simp]
theorem homMulEquiv_mul (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x y : L.obj T ⟶ M) :
    adj.homEquiv T M (x * y) = adj.homEquiv T M x * adj.homEquiv T M y :=
  map_mul (adj.homMulEquiv T M) x y

/-- Transposition along the adjunction preserves natural powers of points. -/
@[simp]
theorem homMulEquiv_pow (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x : L.obj T ⟶ M) (n : ℕ) :
    adj.homEquiv T M (x ^ n) = adj.homEquiv T M x ^ n :=
  map_pow (adj.homMulEquiv T M) x n

/-- Transposition along the adjunction preserves inverses of points. -/
@[simp]
theorem homMulEquiv_inv (adj : L ⊣ F) {T : D} {M : C} [GrpObj M] (x : L.obj T ⟶ M) :
    adj.homEquiv T M x⁻¹ = (adj.homEquiv T M x)⁻¹ :=
  map_inv (adj.homMulEquiv T M) x

/-- Transposition along the adjunction preserves integer powers of points. -/
@[simp]
theorem homMulEquiv_zpow (adj : L ⊣ F) {T : D} {M : C} [GrpObj M] (x : L.obj T ⟶ M) (n : ℤ) :
    adj.homEquiv T M (x ^ n) = adj.homEquiv T M x ^ n :=
  map_zpow (adj.homMulEquiv T M) x n

/-- Inverse transposition along the adjunction sends the unit point to the unit point. -/
@[simp]
theorem homMulEquiv_symm_one (adj : L ⊣ F) {T : D} {M : C} [MonObj M] :
    (adj.homEquiv T M).symm 1 = 1 :=
  map_one (adj.homMulEquiv T M).symm

/-- Inverse transposition along the adjunction preserves products of points. -/
@[simp]
theorem homMulEquiv_symm_mul (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x y : T ⟶ F.obj M) :
    (adj.homEquiv T M).symm (x * y) =
      (adj.homEquiv T M).symm x * (adj.homEquiv T M).symm y :=
  map_mul (adj.homMulEquiv T M).symm x y

/-- Inverse transposition along the adjunction preserves natural powers of points. -/
@[simp]
theorem homMulEquiv_symm_pow (adj : L ⊣ F) {T : D} {M : C} [MonObj M] (x : T ⟶ F.obj M) (n : ℕ) :
    (adj.homEquiv T M).symm (x ^ n) = (adj.homEquiv T M).symm x ^ n :=
  map_pow (adj.homMulEquiv T M).symm x n

/-- Inverse transposition along the adjunction preserves inverses of points. -/
@[simp]
theorem homMulEquiv_symm_inv (adj : L ⊣ F) {T : D} {M : C} [GrpObj M] (x : T ⟶ F.obj M) :
    (adj.homEquiv T M).symm x⁻¹ = ((adj.homEquiv T M).symm x)⁻¹ :=
  map_inv (adj.homMulEquiv T M).symm x

/-- Inverse transposition along the adjunction preserves integer powers of points. -/
@[simp]
theorem homMulEquiv_symm_zpow (adj : L ⊣ F) {T : D} {M : C} [GrpObj M] (x : T ⟶ F.obj M)
    (n : ℤ) : (adj.homEquiv T M).symm (x ^ n) = (adj.homEquiv T M).symm x ^ n :=
  map_zpow (adj.homMulEquiv T M).symm x n

end Adjunction

/-- **The points of a product of monoid objects are the pairs of points**, as monoids: the
bijection `homEquivToProd` between `X ⟶ M ⊗ N` and `(X ⟶ M) × (X ⟶ N)` given by the two
projections preserves the pointwise multiplication. -/
def homMulEquivToProd [BraidedCategory C] (X M N : C) [MonObj M] [MonObj N] :
    (X ⟶ M ⊗ N) ≃* (X ⟶ M) × (X ⟶ N) where
  toEquiv := homEquivToProd
  map_mul' f g := Prod.ext (MonObj.mul_comp f g (fst M N)) (MonObj.mul_comp f g (snd M N))

section

variable [BraidedCategory C] {X M N : C} [MonObj M] [MonObj N]

/-- A point of `M ⊗ N` corresponds to its two projections. -/
@[simp]
theorem homMulEquivToProd_apply (f : X ⟶ M ⊗ N) :
    homMulEquivToProd X M N f = (f ≫ fst M N, f ≫ snd M N) :=
  (rfl)

/-- A pair of points corresponds to the point `lift` of `M ⊗ N`. -/
@[simp]
theorem homMulEquivToProd_symm_apply (p : (X ⟶ M) × (X ⟶ N)) :
    (homMulEquivToProd X M N).symm p = lift p.1 p.2 :=
  (rfl)

/-- The two endomorphisms obtained by projecting onto and including the two product factors
multiply to the identity point of the product. -/
theorem fst_comp_lift_mul_snd_comp_lift_eq_id :
    (fst M N ≫ lift (𝟙 M) (1 : M ⟶ N)) * (snd M N ≫ lift (1 : N ⟶ M) (𝟙 N)) =
      𝟙 (M ⊗ N) := by
  apply (homMulEquivToProd (M ⊗ N) M N).injective
  simp [map_mul]

end

section MapSection

open scoped Obj

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  (M : C) [MonObj M]

/-- A monoidal functor `F` carries a global section `s : 𝟙_ C ⟶ M` of a monoid object to the global
section `ε F ≫ F.map s` of `F.obj M`. This is a homomorphism of monoids. -/
def Functor.mapSection : (𝟙_ C ⟶ M) →* (𝟙_ D ⟶ F.obj M) where
  toFun s := LaxMonoidal.ε F ≫ F.map s
  map_one' := by rw [F.map_one, MonObj.comp_one]
  map_mul' s t := by rw [F.map_mul, MonObj.comp_mul]

@[simp]
theorem Functor.mapSection_apply (s : 𝟙_ C ⟶ M) :
    F.mapSection M s = LaxMonoidal.ε F ≫ F.map s :=
  (rfl)

/-- The image under `F` of a global section, restricted to `F.obj T`, is the image of the
restriction to `T`. -/
theorem Functor.toUnit_comp_mapSection (T : C) (s : 𝟙_ C ⟶ M) :
    toUnit (F.obj T) ≫ F.mapSection M s = F.map (toUnit T ≫ s) := by
  rw [mapSection_apply, Monoidal.toUnit_ε_assoc, ← F.map_comp]

end MapSection

/-- A natural transformation of represented monoid presheaves induces a monoid
homomorphism of the representing objects with their transported monoid structures. -/
theorem Functor.RepresentableBy.isMonHom_homOfNatTrans {P Q : C}
    {F G : Cᵒᵖ ⥤ MonCat.{w}} (eF : (F ⋙ forget MonCat).RepresentableBy P)
    (eG : (G ⋙ forget MonCat).RepresentableBy Q) (α : F ⟶ G) :
    letI := MonObj.ofRepresentableBy P F eF
    letI := MonObj.ofRepresentableBy Q G eG
    IsMonHom (eF.homOfNatTrans eG (whiskerRight α (forget MonCat))) := by
  let _ := MonObj.ofRepresentableBy P F eF
  let _ := MonObj.ofRepresentableBy Q G eG
  let g := eF.homOfNatTrans eG (whiskerRight α (forget MonCat))
  have hcomp {T : C} (a : T ⟶ P) :
      eG.homEquiv' (a ≫ g) = α.app (Opposite.op T) (eF.homEquiv' a) :=
    eF.homEquiv_comp_homOfNatTrans eG (whiskerRight α (forget MonCat)) a
  -- The presheaf value universe can differ from the hom universe, so use the
  -- defining formulas of the transported structure on the unit and universal pair.
  suffices IsMonHom g by exact this
  constructor
  · apply eG.homEquiv'.injective
    rw [hcomp]
    simp only [MonObj.ofRepresentableBy_one, Equiv.apply_symm_apply, map_one]
  · apply eG.homEquiv'.injective
    calc
      eG.homEquiv' (μ[P] ≫ g) =
          α.app _ (eF.homEquiv' (fst P P)) * α.app _ (eF.homEquiv' (snd P P)) := by
        rw [hcomp, MonObj.ofRepresentableBy_mul, Equiv.apply_symm_apply, map_mul]
      _ = _ := by
        rw [eG.homEquiv'_comp, MonObj.ofRepresentableBy_mul, Equiv.apply_symm_apply, map_mul]
        simp only [← eG.homEquiv'_comp, tensorHom_fst, tensorHom_snd]
        rw [hcomp (fst P P), hcomp (snd P P)]

/-- Precomposition distributes over a finite product of points of a commutative monoid object. -/
theorem MonObj.comp_prod {X Y M : C} [MonObj M] [BraidedCategory C] [IsCommMonObj M]
    {I : Type*} (f : X ⟶ Y) (s : Finset I) (a : I → (Y ⟶ M)) :
    f ≫ (∏ i ∈ s, a i) = ∏ i ∈ s, f ≫ a i := by
  let m : (Y ⟶ M) →* (X ⟶ M) := ((yonedaMonObj M).map f.op).hom
  -- The Yoneda monoid map evaluates by precomposition.
  exact map_prod m a s

/-- Postcomposition with a monoid homomorphism distributes over a finite product of points. -/
theorem MonObj.prod_comp {X M N : C} [MonObj M] [MonObj N] [BraidedCategory C]
    [IsCommMonObj M] [IsCommMonObj N] {I : Type*} (s : Finset I) (a : I → (X ⟶ M))
    (g : M ⟶ N) [IsMonHom g] : (∏ i ∈ s, a i) ≫ g = ∏ i ∈ s, a i ≫ g :=
  map_prod (IsMonHom.monoidHom g X) a s

end CategoryTheory
