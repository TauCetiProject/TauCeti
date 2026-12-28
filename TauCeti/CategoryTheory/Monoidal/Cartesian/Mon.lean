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
* `CategoryTheory.isMonHom_mul` and `CategoryTheory.isMonHom_pow`: products and powers of
  homomorphisms into a commutative monoid object are homomorphisms.
* `CategoryTheory.isMonHom_of_comp_mono`: a morphism is a homomorphism if its composite with a
  monomorphic homomorphism is one.
* `CategoryTheory.isMonHom_iff_mul_hom`: a morphism into a group object is a monoid homomorphism
  exactly when it is compatible with the multiplications.
* `CategoryTheory.homMulEquivToProd`: the points of a product `M ⊗ N` of monoid objects are the
  pairs of points of `M` and `N`, as monoids.
* `CategoryTheory.Functor.mapSection`: a monoidal functor carries the global sections of `M` to
  those of `F.obj M`, as a monoid homomorphism.
* `CategoryTheory.Functor.RepresentableBy.homMulEquivOfMonCat`: the representing bijection
  preserves the transported monoid structure on points.
* `CategoryTheory.Adjunction.homMulEquivOfMonObj`: transposition along an adjunction with a monoidal
  right adjoint is a multiplicative equivalence on points. It also preserves inverses and
  integer powers for group objects.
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
@[to_additive /-- The zero-valued point from an additive monoid object to an additive monoid object is
an additive monoid homomorphism. -/]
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

/-- The product of two homomorphisms into a commutative monoid object is a homomorphism. -/
@[to_additive /-- The sum of two homomorphisms into a commutative additive monoid object is a
homomorphism. -/]
instance isMonHom_mul [BraidedCategory C] {M N : C} [MonObj M] [MonObj N] [IsCommMonObj N]
    (f g : M ⟶ N) [IsMonHom f] [IsMonHom g] : IsMonHom (f * g) := by
  rw [Hom.mul_def]
  infer_instance

/-- A power of a homomorphism into a commutative monoid object is a homomorphism. -/
@[to_additive /-- A natural multiple of a homomorphism into a commutative additive monoid object is
a homomorphism. -/]
instance isMonHom_pow [BraidedCategory C] {M N : C} [MonObj M] [MonObj N] [IsCommMonObj N]
    (f : M ⟶ N) [IsMonHom f] (n : ℕ) : IsMonHom (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; infer_instance
  | succ n ih => rw [pow_succ]; infer_instance

/-- A morphism whose composite with a monomorphic homomorphism is a homomorphism is itself a
homomorphism. -/
@[to_additive /-- A morphism whose composite with a monomorphic homomorphism of additive monoid
objects is a homomorphism is itself a homomorphism. -/]
theorem isMonHom_of_comp_mono {M N P : C} [MonObj M] [MonObj N] [MonObj P] (f : M ⟶ N) (g : N ⟶ P)
    [IsMonHom g] [Mono g] [IsMonHom (f ≫ g)] : IsMonHom f :=
  (isMonHom_iff_forall_one_comp_mul_comp _).mpr fun X ↦ ⟨by simp [← cancel_mono g], fun x y ↦ by
    simp [← cancel_mono g, MonObj.mul_comp]⟩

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

section RepresentableBy

variable {X : C} {F : Cᵒᵖ ⥤ MonCat.{w}} (hX : (F ⋙ forget MonCat).RepresentableBy X)

/-- The representing bijection is a monoid isomorphism for the induced monoid structure on
points, with the presheaf value in any universe. -/
@[to_additive homAddEquivOfAddMonCat /-- The representing bijection is an additive monoid
isomorphism for the induced additive monoid structure on points, with the presheaf value in
any universe. -/]
noncomputable def Functor.RepresentableBy.homMulEquivOfMonCat (T : C) :
    letI := MonObj.ofRepresentableBy X F hX
    (T ⟶ X) ≃* F.obj (op T) :=
  letI := MonObj.ofRepresentableBy X F hX
  { toEquiv := hX.homEquiv'
    map_mul' := fun a b ↦ by
      -- Express the structure field using the representing bijection's coercion to a function.
      change hX.homEquiv' (a * b) = _
      rw [Hom.mul_def, hX.homEquiv'_comp, MonObj.ofRepresentableBy_mul,
        Equiv.apply_symm_apply, map_mul]
      simp only [← hX.homEquiv'_comp, lift_fst, lift_snd]
      -- The multiplication expressed through the forgotten presheaf is the one on `F.obj`.
      rfl }

/-- The monoid isomorphism of points is the representing bijection. -/
@[to_additive (attr := simp) homAddEquivOfAddMonCat_apply
  /-- The additive monoid isomorphism of points is the representing bijection. -/]
theorem Functor.RepresentableBy.homMulEquivOfMonCat_apply {T : C} (a : T ⟶ X) :
    letI := MonObj.ofRepresentableBy X F hX
    hX.homMulEquivOfMonCat T a = hX.homEquiv' a :=
  (rfl)

/-- The inverse monoid isomorphism sends a presheaf element to its representing point. -/
@[to_additive (attr := simp) homAddEquivOfAddMonCat_symm_apply
  /-- The inverse additive monoid isomorphism sends a presheaf element to its representing
  point. -/]
theorem Functor.RepresentableBy.homMulEquivOfMonCat_symm_apply {T : C} (a : F.obj (op T)) :
    letI := MonObj.ofRepresentableBy X F hX
    (hX.homMulEquivOfMonCat T).symm a = hX.homEquiv'.symm a :=
  (rfl)

/-- The representing bijection sends the unit point of the induced monoid object to the unit. -/
@[to_additive (attr := simp)
  /-- The representing bijection sends the zero point of the induced additive monoid object
  to zero. -/]
theorem Functor.RepresentableBy.homEquiv'_one (T : C) :
    letI := MonObj.ofRepresentableBy X F hX
    hX.homEquiv' (1 : T ⟶ X) = 1 := by
  let := MonObj.ofRepresentableBy X F hX
  exact map_one (hX.homMulEquivOfMonCat T)

/-- The representing bijection sends multiplication of points of the induced monoid object
to multiplication in the presheaf value. -/
@[to_additive (attr := simp)
  /-- The representing bijection sends addition of points of the induced additive monoid object
  to addition in the presheaf value. -/]
theorem Functor.RepresentableBy.homEquiv'_mul {T : C} (a b : T ⟶ X) :
    letI := MonObj.ofRepresentableBy X F hX
    hX.homEquiv' (a * b) = hX.homEquiv' a * hX.homEquiv' b := by
  let := MonObj.ofRepresentableBy X F hX
  exact map_mul (hX.homMulEquivOfMonCat T) a b

end RepresentableBy

section Transpose

open scoped Obj

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D]
  {L : C ⥤ D} {R : D ⥤ C} [R.Monoidal] (adj : L ⊣ R) {T : C} {P : D} [MonObj P]

/-- Transposition against a monoidal right adjoint is a multiplicative equivalence of points. -/
@[to_additive
  /-- Transposition against a monoidal right adjoint is an additive equivalence of points. -/]
def Adjunction.homMulEquivOfMonObj (T : C) (P : D) [MonObj P] :
    (L.obj T ⟶ P) ≃* (T ⟶ R.obj P) :=
  { toEquiv := adj.homEquiv T P
    map_mul' x y := by
      -- State the goal using the adjunction bijection rather than the structure projection.
      change adj.homEquiv T P (x * y) = adj.homEquiv T P x * adj.homEquiv T P y
      simp only [homEquiv_unit, Functor.map_mul, MonObj.comp_mul] }

/-- The multiplicative equivalence acts by transposition. -/
@[to_additive (attr := simp)
  /-- The additive equivalence acts by transposition. -/]
lemma Adjunction.homMulEquivOfMonObj_apply (a : L.obj T ⟶ P) :
    adj.homMulEquivOfMonObj T P a = adj.homEquiv T P a := (rfl)

/-- The inverse multiplicative equivalence acts by inverse transposition. -/
@[to_additive (attr := simp)
  /-- The inverse additive equivalence acts by inverse transposition. -/]
lemma Adjunction.homMulEquivOfMonObj_symm_apply (a : T ⟶ R.obj P) :
    (adj.homMulEquivOfMonObj T P).symm a = (adj.homEquiv T P).symm a := (rfl)

/-- Forward transposition against a monoidal right adjoint preserves the unit point. -/
@[to_additive (attr := simp)
  /-- Forward transposition against a monoidal right adjoint preserves the zero point. -/]
lemma Adjunction.homEquiv_one : adj.homEquiv T P 1 = 1 :=
  map_one (adj.homMulEquivOfMonObj T P)

/-- Forward transposition against a monoidal right adjoint preserves multiplication. -/
@[to_additive (attr := simp)
  /-- Forward transposition against a monoidal right adjoint preserves addition. -/]
lemma Adjunction.homEquiv_mul (a b : L.obj T ⟶ P) :
    adj.homEquiv T P (a * b) = adj.homEquiv T P a * adj.homEquiv T P b :=
  map_mul (adj.homMulEquivOfMonObj T P) a b

/-- Forward transposition against a monoidal right adjoint preserves natural powers of points. -/
@[to_additive (attr := simp)
  /-- Forward transposition against a monoidal right adjoint preserves natural multiples. -/]
lemma Adjunction.homEquiv_pow (a : L.obj T ⟶ P) (n : ℕ) :
    adj.homEquiv T P (a ^ n) = adj.homEquiv T P a ^ n :=
  map_pow (adj.homMulEquivOfMonObj T P) a n

/-- Transposition against a monoidal right adjoint preserves the unit point. -/
@[to_additive (attr := simp)
  /-- Transposition against a monoidal right adjoint preserves the zero point. -/]
lemma Adjunction.homEquiv_symm_one : (adj.homEquiv T P).symm 1 = 1 :=
  map_one (adj.homMulEquivOfMonObj T P).symm

/-- Transposition against a monoidal right adjoint preserves multiplication of points. -/
@[to_additive (attr := simp)
  /-- Transposition against a monoidal right adjoint preserves addition of points. -/]
lemma Adjunction.homEquiv_symm_mul (a b : T ⟶ R.obj P) :
    (adj.homEquiv T P).symm (a * b) = (adj.homEquiv T P).symm a * (adj.homEquiv T P).symm b :=
  map_mul (adj.homMulEquivOfMonObj T P).symm a b

/-- Transposition against a monoidal right adjoint preserves natural powers of points. -/
@[to_additive (attr := simp)
  /-- Transposition against a monoidal right adjoint preserves natural multiples of points. -/]
lemma Adjunction.homEquiv_symm_pow (a : T ⟶ R.obj P) (n : ℕ) :
    (adj.homEquiv T P).symm (a ^ n) = (adj.homEquiv T P).symm a ^ n :=
  map_pow (adj.homMulEquivOfMonObj T P).symm a n

variable {G : D} [GrpObj G]

/-- Forward transposition against a monoidal right adjoint preserves inverses of points. -/
@[to_additive (attr := simp)
  /-- Forward transposition against a monoidal right adjoint preserves negations of points. -/]
lemma Adjunction.homEquiv_inv (a : L.obj T ⟶ G) :
    adj.homEquiv T G a⁻¹ = (adj.homEquiv T G a)⁻¹ :=
  map_inv (adj.homMulEquivOfMonObj T G) a

/-- Forward transposition against a monoidal right adjoint preserves integer powers of points. -/
@[to_additive (attr := simp)
  /-- Forward transposition against a monoidal right adjoint preserves integer multiples. -/]
lemma Adjunction.homEquiv_zpow (a : L.obj T ⟶ G) (n : ℤ) :
    adj.homEquiv T G (a ^ n) = adj.homEquiv T G a ^ n :=
  map_zpow (adj.homMulEquivOfMonObj T G) a n

/-- Transposition against a monoidal right adjoint preserves inverses of points. -/
@[to_additive (attr := simp)
  /-- Transposition against a monoidal right adjoint preserves negations of points. -/]
lemma Adjunction.homEquiv_symm_inv (a : T ⟶ R.obj G) :
    (adj.homEquiv T G).symm a⁻¹ = ((adj.homEquiv T G).symm a)⁻¹ :=
  map_inv (adj.homMulEquivOfMonObj T G).symm a

/-- Transposition against a monoidal right adjoint preserves integer powers of points. -/
@[to_additive (attr := simp)
  /-- Transposition against a monoidal right adjoint preserves integer multiples of points. -/]
lemma Adjunction.homEquiv_symm_zpow (a : T ⟶ R.obj G) (n : ℤ) :
    (adj.homEquiv T G).symm (a ^ n) = (adj.homEquiv T G).symm a ^ n :=
  map_zpow (adj.homMulEquivOfMonObj T G).symm a n

end Transpose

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
  suffices IsMonHom g by exact this
  rw [isMonHom_iff_forall_one_comp_mul_comp]
  intro T
  constructor
  · apply eG.homEquiv'.injective
    rw [hcomp, eF.homEquiv'_one, eG.homEquiv'_one, map_one]
  · intro a b
    apply eG.homEquiv'.injective
    rw [hcomp, eF.homEquiv'_mul, eG.homEquiv'_mul, hcomp, hcomp, map_mul]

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
