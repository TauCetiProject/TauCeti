/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
public import TauCeti.RingTheory.TensorProduct.BaseChange.ScalarTower
public import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion

/-!
# Functoriality, products and base change of unit groups

The unit group of a finite product of algebras is the product of their unit groups.
Tensoring the projections with a test algebra gives a multiplicative equivalence on
units. For a binary product the two algebras can belong to distinct universes.

Extending scalars from `R` to `S` amounts to evaluating the original functor on
`S`-algebras viewed as `R`-algebras. The comparison on units comes from the tensor
map sending `a ⊗ₜ t` to `(1 ⊗ₜ a) ⊗ₜ t`.

A homomorphism `f : A → B` of finite free `R`-algebras induces a homomorphism from the affine group
of units of `A` to that of `B`. It is given by its coordinate map `TauCeti.UnitGroup.map f`, and it
is determined by its effect on points. If `f` is conjugation by a unit, it is an inner automorphism.
A homomorphism `S ⊗[R] A → S ⊗[R] B` of `S`-algebras, which need not be defined over `R`, induces a
homomorphism `TauCeti.UnitGroup.mapBaseChange` between the extensions to `S` of the unit groups.

## Main declarations

* `TauCeti.UnitGroup.piMulEquiv`, `TauCeti.UnitGroup.prodMulEquiv`: the units of a product.
* `TauCeti.UnitGroup.baseChangeMulEquiv`: extension of scalars on points.
* `TauCeti.UnitGroup.map`, `TauCeti.UnitGroup.mapIso`: the homomorphism, or isomorphism, of unit
  groups of a homomorphism, or isomorphism, of algebras.
* `TauCeti.UnitGroup.map_surjective_of_injective`: over a field, an injective homomorphism of
  algebras induces a closed immersion.
* `TauCeti.UnitGroup.map_eq_innerConjugationIso_hom`: conjugation by a unit of `A` induces an inner
  automorphism of the unit group.
* `TauCeti.UnitGroup.coordinateHopfAlgebraBaseChangeIso`: the unit group commutes with extension of
  scalars.
* `TauCeti.UnitGroup.mapBaseChange`, `TauCeti.UnitGroup.mapBaseChangeIso`: the homomorphism, or
  isomorphism, of a homomorphism, or isomorphism, defined over an extension of the base.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory MonoidalCategory WithConv

namespace TauCeti.UnitGroup

section Products

variable (R : Type*) {ι : Type*} [Finite ι] (A : ι → Type*) (S : Type*)
    [CommSemiring R] [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [Semiring S] [Algebra R S]

/-- Points of the unit group of a finite product split into the corresponding family
of unit groups. -/
def piMulEquiv : ((∀ i, A i) ⊗[R] S)ˣ ≃* ∀ i, (A i ⊗[R] S)ˣ := by
  classical
  letI := Fintype.ofFinite ι
  exact (Units.mapEquiv (Algebra.TensorProduct.piLeft R A S).toMulEquiv).trans MulEquiv.piUnits

variable {R A S} {T : Type*} [Semiring T] [Algebra R T]

/-- The component at `i` is induced by evaluation at that index. -/
@[simp]
theorem coe_piMulEquiv_apply (x : ((∀ i, A i) ⊗[R] S)ˣ) (i : ι) :
    (piMulEquiv R A S x i : A i ⊗[R] S) =
      Algebra.TensorProduct.map (Pi.evalAlgHom R A i) (AlgHom.id R S) (x : (∀ i, A i) ⊗[R] S) := by
  classical
  let := Fintype.ofFinite ι
  -- piLeft needs an enumeration, so use the same one as piMulEquiv. On
  -- underlying elements piUnits is evaluation and mapEquiv applies the tensor map.
  exact Algebra.TensorProduct.piLeft_apply (x : (∀ i, A i) ⊗[R] S) i

/-- Finite product splitting commutes with every change of the value algebra. -/
theorem piMulEquiv_map (g : S →ₐ[R] T) (x : ((∀ i, A i) ⊗[R] S)ˣ) (i : ι) :
    piMulEquiv R A T (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R (∀ i, A i)) g : _ →* (∀ i, A i) ⊗[R] T) x) i =
      Units.map (Algebra.TensorProduct.map (AlgHom.id R (A i)) g : _ →* A i ⊗[R] T)
        (piMulEquiv R A S x i) := by
  classical
  let := Fintype.ofFinite ι
  -- As in coe_piMulEquiv_apply, forgetting the units leaves precisely the
  -- components of piLeft for this enumeration.
  exact Units.ext (Algebra.TensorProduct.piLeft_map g (x : (∀ i, A i) ⊗[R] S) i)

end Products

section Binary

variable (R A B S : Type*) [CommSemiring R] [Semiring A] [Semiring B] [Semiring S]
    [Algebra R A] [Algebra R B] [Algebra R S]

/-- The binary product formula allows factors in different universes. -/
def prodMulEquiv : ((A × B) ⊗[R] S)ˣ ≃* (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ :=
  (Units.mapEquiv (Algebra.TensorProduct.prodLeft R R A B S).toMulEquiv).trans MulEquiv.prodUnits

variable {R A B S} {T : Type*} [Semiring T] [Algebra R T]

/-- The first unit is the image under the first projection on the algebra factor. -/
@[simp]
theorem coe_prodMulEquiv_fst (x : ((A × B) ⊗[R] S)ˣ) :
    ((prodMulEquiv R A B S x).1 : A ⊗[R] S) =
      Algebra.TensorProduct.map (AlgHom.fst R A B) (AlgHom.id R S) (x : (A × B) ⊗[R] S) := by
  -- The underlying value of the first unit in prodUnits is the first projection.
  exact Algebra.TensorProduct.prodLeft_apply_fst (S := R) (x : (A × B) ⊗[R] S)

/-- The second unit is the image under the second projection on the algebra factor. -/
@[simp]
theorem coe_prodMulEquiv_snd (x : ((A × B) ⊗[R] S)ˣ) :
    ((prodMulEquiv R A B S x).2 : B ⊗[R] S) =
      Algebra.TensorProduct.map (AlgHom.snd R A B) (AlgHom.id R S) (x : (A × B) ⊗[R] S) := by
  -- The underlying value of the second unit in prodUnits is the second projection.
  exact Algebra.TensorProduct.prodLeft_apply_snd (S := R) (x : (A × B) ⊗[R] S)

/-- Splitting the unit group of a product commutes with every change of the value algebra. -/
theorem prodMulEquiv_map (g : S →ₐ[R] T) (x : ((A × B) ⊗[R] S)ˣ) :
    prodMulEquiv R A B T (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R (A × B)) g : _ →* (A × B) ⊗[R] T) x) =
      Prod.map (Units.map (Algebra.TensorProduct.map (AlgHom.id R A) g : _ →* A ⊗[R] T))
        (Units.map (Algebra.TensorProduct.map (AlgHom.id R B) g : _ →* B ⊗[R] T))
        (prodMulEquiv R A B S x) := by
  -- Forgetting the units in the two components of prodUnits gives the two
  -- projections of the equality for the tensor product.
  have h := Algebra.TensorProduct.prodLeft_map (S := R) g (x : (A × B) ⊗[R] S)
  exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))

end Binary

section BaseChange

variable (R S A T : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Evaluating after scalar extension is induced by the map
`a ⊗ₜ t ↦ (1 ⊗ₜ a) ⊗ₜ t`. -/
def baseChangeMulEquiv : (A ⊗[R] T)ˣ ≃* ((S ⊗[R] A) ⊗[S] T)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.insertBaseChangeLeft R S A T).toMulEquiv

/-- On underlying elements the unit comparison inserts the intermediate scalar one. -/
@[simp]
theorem coe_baseChangeMulEquiv (x : (A ⊗[R] T)ˣ) :
    (baseChangeMulEquiv R S A T x : (S ⊗[R] A) ⊗[S] T) =
      Algebra.TensorProduct.insertBaseChangeLeft R S A T (x : A ⊗[R] T) := by
  simp [baseChangeMulEquiv]

/-- On underlying elements the inverse unit comparison contracts the scalar tower. -/
@[simp]
theorem coe_baseChangeMulEquiv_symm (x : ((S ⊗[R] A) ⊗[S] T)ˣ) :
    ((baseChangeMulEquiv R S A T).symm x : A ⊗[R] T) =
      (Algebra.TensorProduct.insertBaseChangeLeft R S A T).symm
        (x : (S ⊗[R] A) ⊗[S] T) := by
  simp [baseChangeMulEquiv]

variable {R S A T} {U : Type*} [Semiring U] [Algebra R U] [Algebra S U]
    [IsScalarTower R S U]

/-- The identification after extension of scalars commutes with maps of `S`-algebras. -/
theorem baseChangeMulEquiv_map (g : T →ₐ[S] U) (x : (A ⊗[R] T)ˣ) :
    baseChangeMulEquiv R S A U (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) (g.restrictScalars R) : _ →* A ⊗[R] U) x) =
    Units.map (Algebra.TensorProduct.map (AlgHom.id S (S ⊗[R] A)) g :
      _ →* (S ⊗[R] A) ⊗[S] U) (baseChangeMulEquiv R S A T x) := by
  apply Units.ext
  simp only [coe_baseChangeMulEquiv, Units.coe_map, MonoidHom.coe_ofClass]
  rw [Algebra.TensorProduct.insertBaseChangeLeft_map, Algebra.TensorProduct.map_id]

end BaseChange

universe u v w

variable (R : Type u) (A B : Type v) [CommRing R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B]

-- The pointwise monoidal product in `GrpCat` has the product group as its object.
private def prodFunctorPointEquiv (S : CommAlgCat.{w} R) :
    (functor R A ⊗ functor R B).obj S ≃* (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ :=
  MulEquiv.prodCongr (functorObjEquiv R A S) (functorObjEquiv R B S)

private theorem prodFunctorPointEquiv_compatible {S T : CommAlgCat.{w} R} (g : S ⟶ T)
    (x : (functor R (A × B)).obj S) (y : (functor R A ⊗ functor R B).obj S)
    (h : (functorObjEquiv R (A × B) S).trans (prodMulEquiv R A B S) x =
      prodFunctorPointEquiv R A B S y) :
    (functorObjEquiv R (A × B) T).trans (prodMulEquiv R A B T)
        ((functor R (A × B)).map g x) =
      prodFunctorPointEquiv R A B T ((functor R A ⊗ functor R B).map g y) := by
  -- On a pointwise product of group functors the two components are mapped
  -- independently. This is the product of the two naturality identities.
  have hy : prodFunctorPointEquiv R A B T ((functor R A ⊗ functor R B).map g y) =
      Prod.map (Units.map
        (Algebra.TensorProduct.map (AlgHom.id R A) g.hom : _ →* A ⊗[R] T))
        (Units.map (Algebra.TensorProduct.map (AlgHom.id R B) g.hom : _ →* B ⊗[R] T))
        (prodFunctorPointEquiv R A B S y) :=
    Prod.ext (functorObjEquiv_map R A g y.1) (functorObjEquiv_map R B g y.2)
  rw [MulEquiv.trans_apply] at h
  rw [MulEquiv.trans_apply, functorObjEquiv_map, prodMulEquiv_map, h]
  exact hy.symm

/-- The unit group functor of a product is the pointwise product of the two functors. -/
def prodFunctorIso : functor.{u,v,w} R (A × B) ≅ functor R A ⊗ functor R B :=
  GrpCat.isoOfPoints (fun S ↦ (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ)
    (fun S ↦ (functorObjEquiv R (A × B) S).trans (prodMulEquiv R A B S))
    (prodFunctorPointEquiv R A B) (fun g x y h ↦ prodFunctorPointEquiv_compatible R A B g x y h)

/-- On components the comparison is the multiplicative equivalence on points. -/
theorem prodFunctorIso_hom_app (S : CommAlgCat.{w} R) (x : (functor R (A × B)).obj S) :
    MulEquiv.prodCongr (functorObjEquiv R A S) (functorObjEquiv R B S)
      ((prodFunctorIso R A B).hom.app S x) =
      prodMulEquiv R A B S (functorObjEquiv R (A × B) S x) :=
  GrpCat.isoOfPoints_hom_app (fun S : CommAlgCat.{w} R ↦ (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ)
    (fun S ↦ (functorObjEquiv R (A × B) S).trans (prodMulEquiv R A B S))
    (prodFunctorPointEquiv R A B) (fun g x y h ↦ prodFunctorPointEquiv_compatible R A B g x y h)
    S x

/-- On inverse components the product comparison recombines the two unit points. -/
theorem prodFunctorIso_inv_app (S : CommAlgCat.{w} R) (y : (functor R A ⊗ functor R B).obj S) :
    prodMulEquiv R A B S (functorObjEquiv R (A × B) S ((prodFunctorIso R A B).inv.app S y)) =
      MulEquiv.prodCongr (functorObjEquiv R A S) (functorObjEquiv R B S) y :=
  GrpCat.isoOfPoints_inv_app (fun S : CommAlgCat.{w} R ↦ (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ)
    (fun S ↦ (functorObjEquiv R (A × B) S).trans (prodMulEquiv R A B S))
    (prodFunctorPointEquiv R A B) (fun g x y h ↦ prodFunctorPointEquiv_compatible R A B g x y h)
    S y

private def baseChangeFunctorPointEquiv (S : Type v) [CommRing S] [Algebra R S]
    (T : CommAlgCat.{w} S) :
    (CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor R A).obj T ≃*
      ((S ⊗[R] A) ⊗[S] T)ˣ := by
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  exact (functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) T)).trans
    (baseChangeMulEquiv R S A T)

private theorem baseChangeFunctorPointEquiv_compatible (S : Type v) [CommRing S] [Algebra R S]
    {T U : CommAlgCat.{w} S} (g : T ⟶ U)
    (x : (CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor R A).obj T)
    (y : (functor S (S ⊗[R] A)).obj T)
    (h : baseChangeFunctorPointEquiv R A S T x = functorObjEquiv S (S ⊗[R] A) T y) :
    baseChangeFunctorPointEquiv R A S U
        ((CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor R A).map g x) =
      functorObjEquiv S (S ⊗[R] A) U ((functor S (S ⊗[R] A)).map g y) := by
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  let : Algebra R U := Algebra.compHom U (algebraMap R S)
  have : IsScalarTower R S U := .of_algebraMap_eq' rfl
  have hx := congrArg (baseChangeMulEquiv R S A U)
    (functorObjEquiv_map R A (CommAlgCat.restrictScalarsMap (algebraMap R S) g) x)
  rw [CommAlgCat.restrictScalarsMap_hom] at hx
  refine hx.trans ?_
  refine (baseChangeMulEquiv_map (R := R) (A := A) g.hom _).trans ?_
  exact (congrArg (Units.map _) h).trans (functorObjEquiv_map S _ g y).symm

/-- Formation of the unit group commutes with extension of scalars. -/
def baseChangeFunctorIso (S : Type v) [CommRing S] [Algebra R S] :
    CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor.{u,v,w} R A ≅
      functor S (S ⊗[R] A) :=
  GrpCat.isoOfPoints (fun T ↦ ((S ⊗[R] A) ⊗[S] T)ˣ)
    (baseChangeFunctorPointEquiv R A S) (fun T ↦ functorObjEquiv S (S ⊗[R] A) T)
    (fun g x y h ↦ baseChangeFunctorPointEquiv_compatible R A S g x y h)

/-- On points the component is induced by insertion of the intermediate scalar one. -/
theorem baseChangeFunctorIso_hom_app (S : Type v) [CommRing S] [Algebra R S]
    (T : CommAlgCat.{w} S)
    (x : (functor R A).obj (CommAlgCat.restrictScalarsObj (algebraMap R S) T)) :
    letI : Algebra R T := Algebra.compHom T (algebraMap R S)
    letI : IsScalarTower R S T := .of_algebraMap_eq' rfl
    functorObjEquiv S (S ⊗[R] A) T ((baseChangeFunctorIso R A S).hom.app T x) =
      baseChangeMulEquiv R S A T
        (functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) T) x) :=
  GrpCat.isoOfPoints_hom_app (fun T : CommAlgCat.{w} S ↦ ((S ⊗[R] A) ⊗[S] T)ˣ)
    (baseChangeFunctorPointEquiv R A S) (fun T ↦ functorObjEquiv S (S ⊗[R] A) T)
    (fun g x y h ↦ baseChangeFunctorPointEquiv_compatible R A S g x y h) T x

/-- On inverse components the scalar-extension comparison recovers the original point. -/
theorem baseChangeFunctorIso_inv_app (S : Type v) [CommRing S] [Algebra R S]
    (T : CommAlgCat.{w} S) (y : (functor S (S ⊗[R] A)).obj T) :
    letI : Algebra R T := Algebra.compHom T (algebraMap R S)
    letI : IsScalarTower R S T := .of_algebraMap_eq' rfl
    baseChangeMulEquiv R S A T
        (functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) T)
          ((baseChangeFunctorIso R A S).inv.app T y)) =
      functorObjEquiv S (S ⊗[R] A) T y :=
  GrpCat.isoOfPoints_inv_app (fun T : CommAlgCat.{w} S ↦ ((S ⊗[R] A) ⊗[S] T)ˣ)
    (baseChangeFunctorPointEquiv R A S) (fun T ↦ functorObjEquiv S (S ⊗[R] A) T)
    (fun g x y h ↦ baseChangeFunctorPointEquiv_compatible R A S g x y h) T y

section Coordinates

variable {K L C T ι : Type*} [CommRing K] [CommRing L] [Algebra K L] [Ring C] [Algebra K C]
    [CommRing T] [Algebra K T] [Algebra L T] [IsScalarTower K L T] [Finite ι]

/-- Pulling a point back along the coordinate-ring comparison and restricting along
`x ↦ 1 ⊗ₜ x` undoes the scalar-extension comparison on units. -/
theorem pointsEquiv_comp_baseChangeEquiv (b : Module.Basis ι K C)
    (g : CoordinateRing (Algebra.TensorProduct.basis L b) →ₐ[L] T) :
    pointsEquiv b T (((g.comp (baseChangeEquiv b L).toAlgHom).restrictScalars K).comp
      Algebra.TensorProduct.includeRight) =
      (baseChangeMulEquiv K L C T).symm (pointsEquiv (Algebra.TensorProduct.basis L b) T g) := by
  let := Fintype.ofFinite ι
  apply (baseChangeMulEquiv K L C T).injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  rw [coe_baseChangeMulEquiv, coe_pointsEquiv, coe_pointsEquiv, map_sum]
  simp

end Coordinates

/-! ### Homomorphisms of algebras -/

section Map

variable {R A B C : Type u} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A]
  [Module.Free R A] [Ring B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
  [Ring C] [Algebra R C] [Module.Finite R C] [Module.Free R C]
  {S : Type u} [CommRing S] [Algebra R S]

/-- The homomorphism on points induced by `f`, with values in the units of `B ⊗[R] S`. -/
private def mapPoints (f : A →ₐ[R] B) (S : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R A) S →* (B ⊗[R] S)ˣ :=
  (Units.map (Algebra.TensorProduct.map f (.id R S) : A ⊗[R] S →* B ⊗[R] S)).comp
    (pointsMulEquiv R A S).toMonoidHom

omit [Module.Finite R B] [Module.Free R B] in
private theorem mapPoints_apply (f : A →ₐ[R] B) (S : CommAlgCat.{u} R)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R A) S) :
    mapPoints f S x = Units.map (Algebra.TensorProduct.map f (.id R S) : A ⊗[R] S →* B ⊗[R] S)
      (pointsMulEquiv R A S x) := by
  simp only [mapPoints, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

private theorem mapPoints_mapValue (f : A →ₐ[R] B) {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R A) S)
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R B) S)
    (h : mapPoints f S x = pointsMulEquiv R B S y) :
    mapPoints f T (AlgHom.mapValue (H := coordinateHopfAlgebra R A) g.hom x) =
      pointsMulEquiv R B T (AlgHom.mapValue (H := coordinateHopfAlgebra R B) g.hom y) := by
  rw [pointsMulEquiv_mapValue, ← h, mapPoints_apply, mapPoints_apply, pointsMulEquiv_mapValue]
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp]
  simp

/-- **The homomorphism of unit groups of a homomorphism of algebras.** For `f : A →ₐ[R] B`, this is
the coordinate map of the homomorphism of affine groups over `R` which sends a unit `u` of
`A ⊗[R] S` to `(f ⊗ id) u` (`TauCeti.UnitGroup.pointsMulEquiv_comp_map`). -/
def map (f : A →ₐ[R] B) : coordinateHopfAlgebra R B ⟶ coordinateHopfAlgebra R A :=
  CommHopfAlgCat.homOfPoints (fun S ↦ (B ⊗[R] S)ˣ) (fun S ↦ (mapPoints f S).toMulHom)
    (fun S ↦ pointsMulEquiv R B S) fun g x y ↦ mapPoints_mapValue f g x y

/-- **The effect of `map f` on points**: it sends the unit `u` of `A ⊗[R] S` to `(f ⊗ id) u`. -/
@[simp]
theorem pointsMulEquiv_comp_map (f : A →ₐ[R] B)
    (x : WithConv (coordinateHopfAlgebra R A →ₐ[R] S)) :
    pointsMulEquiv R B S (toConv (x.ofConv.comp (map f).hom.toAlgHom)) =
      Units.map (Algebra.TensorProduct.map f (.id R S) : A ⊗[R] S →* B ⊗[R] S)
        (pointsMulEquiv R A S x) := by
  have h := CommHopfAlgCat.apply_comp_homOfPoints_self _ (fun S ↦ (mapPoints f S).toMulHom)
    (fun S ↦ pointsMulEquiv R B S) (fun g x y ↦ mapPoints_mapValue f g x y) (.of R S) x
  rw [← MulHom.toFun_eq_coe, MonoidHom.toMulHom_coe, mapPoints_apply] at h
  rw [map]
  -- `exact` unfolds the bundled algebra `CommAlgCat.of R S` to `S` with its algebra structure.
  exact h

/-- The unit of `map f`, as a point of the unit group of `B`, is the image under `f ⊗ id` of the
unit of the identity. This is `TauCeti.UnitGroup.pointsMulEquiv_comp_map` at the identity. -/
theorem pointsMulEquiv_map_hom (f : A →ₐ[R] B) :
    pointsMulEquiv R B _ (toConv (map f).hom.toAlgHom) =
      Units.map (Algebra.TensorProduct.map f (.id R (coordinateHopfAlgebra R A)) :
          A ⊗[R] coordinateHopfAlgebra R A →* B ⊗[R] coordinateHopfAlgebra R A)
        (pointsMulEquiv R A _ (toConv (AlgHom.id R (coordinateHopfAlgebra R A)))) := by
  simpa only [ofConv_toConv, AlgHom.id_comp] using
    pointsMulEquiv_comp_map f (toConv (AlgHom.id R (coordinateHopfAlgebra R A)))

/-- **The effect of `map f` on base points**: it sends the unit `u` of `A` to `f u`. -/
@[simp]
theorem basePointsMulEquiv_comp_map (f : A →ₐ[R] B)
    (x : WithConv (coordinateHopfAlgebra R A →ₐ[R] R)) :
    basePointsMulEquiv R B (toConv (x.ofConv.comp (map f).hom.toAlgHom)) =
      Units.map (f : A →* B) (basePointsMulEquiv R A x) := by
  obtain ⟨u, rfl⟩ := (basePointsMulEquiv R A).symm.surjective x
  rw [basePointsMulEquiv_apply, pointsMulEquiv_comp_map, pointsMulEquiv_basePointsMulEquiv_symm,
    MulEquiv.apply_symm_apply]
  ext
  simp

/-- The identity of an algebra induces the identity of its unit group. -/
@[simp]
theorem map_id : map (AlgHom.id R A) = 𝟙 (coordinateHopfAlgebra R A) := by
  refine hom_ext ?_
  rw [pointsMulEquiv_map_hom]
  ext
  simp

/-- The coordinate map of a composite is the composite of the coordinate maps in the other order. -/
@[simp, reassoc]
theorem map_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) : map (g.comp f) = map g ≫ map f := by
  refine hom_ext ?_
  have h := pointsMulEquiv_comp_map g (toConv (map f).hom.toAlgHom)
  rw [ofConv_toConv, pointsMulEquiv_map_hom] at h
  rw [pointsMulEquiv_map_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, h]
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- An isomorphism of algebras induces an isomorphism of their unit groups. -/
def mapIso (e : A ≃ₐ[R] B) : coordinateHopfAlgebra R B ≅ coordinateHopfAlgebra R A where
  hom := map e.toAlgHom
  inv := map e.symm.toAlgHom
  hom_inv_id := by rw [← map_comp, ← map_id]; congr 1; ext; simp
  inv_hom_id := by rw [← map_comp, ← map_id]; congr 1; ext; simp

@[simp]
theorem mapIso_hom (e : A ≃ₐ[R] B) : (mapIso e).hom = map e.toAlgHom := (rfl)

@[simp]
theorem mapIso_inv (e : A ≃ₐ[R] B) : (mapIso e).inv = map e.symm.toAlgHom := (rfl)

/-- **Conjugation by a unit induces an inner automorphism.** If an endomorphism `f` of the algebra
`A` is conjugation by the unit `u`, then the endomorphism of the unit group induced by `f` is the
inner automorphism `x ↦ u x u⁻¹`. -/
theorem map_eq_innerConjugationIso_hom {f : A →ₐ[R] A} {u : Aˣ}
    (hf : ∀ a, f a = u * a * (u⁻¹ : Aˣ)) :
    map f = ((coordinateHopfAlgebra R A).innerConjugationIso
      ((basePointsMulEquiv R A).symm u)).hom := by
  refine hom_ext ?_
  have h := HopfAlgebra.comp_pointConjugationAlgHom ((basePointsMulEquiv R A).symm u)
    (toConv (AlgHom.id R (coordinateHopfAlgebra R A)))
  rw [ofConv_toConv, AlgHom.id_comp] at h
  rw [pointsMulEquiv_map_hom, CommHopfAlgCat.innerConjugationIso_hom_toAlgHom, h, map_mul,
    map_mul, map_inv, pointsMulEquiv_mapValue, pointsMulEquiv_basePointsMulEquiv_symm]
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, ← map_inv, Units.coe_mapEquiv]
  generalize ((pointsMulEquiv R A (coordinateHopfAlgebra R A) _ :
    (A ⊗[R] coordinateHopfAlgebra R A)ˣ) : A ⊗[R] coordinateHopfAlgebra R A) = t
  induction t using TensorProduct.inductionOn with
  | tmul a s => simp [hf]
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]

end Map

/-- **An injective homomorphism of algebras over a field induces a closed immersion of unit
groups**: its coordinate map is surjective. -/
theorem map_surjective_of_injective {k A B : Type u} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] [Ring B] [Algebra k B] [Module.Finite k B] {f : B →ₐ[k] A}
    (hf : Function.Injective f) : Function.Surjective (map f).hom := by
  -- It suffices that `map f` is an epimorphism, which can be tested on points.
  refine (map f).epi_iff_surjective.mp ⟨fun {K} g h hgh ↦ hom_ext ?_⟩
  have hinj : Function.Injective (Units.map
      (Algebra.TensorProduct.map f (.id k K) : B ⊗[k] K →* A ⊗[k] K)) :=
    Units.map_injective (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)
  apply hinj
  rw [← pointsMulEquiv_comp_map, ← pointsMulEquiv_comp_map]
  simpa only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, ofConv_toConv] using
    congrArg (fun t : coordinateHopfAlgebra k A ⟶ K ↦
      pointsMulEquiv k A K (toConv t.hom.toAlgHom)) hgh

/-! ### Extension of scalars of the affine group of units -/

section HopfBaseChange

variable {R S A : Type u} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]
  [Module.Finite R A] [Module.Free R A]

variable (T : Type u) [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

variable (R S A) in
/-- The points of the extension to `S` of the unit group of `A`, as units of
`(S ⊗[R] A) ⊗[S] T`. -/
private def extendedPointsMulEquiv :
    HopfAlgebra.points (R := S) (H := CommHopfAlgCat.baseChange (K := S)
      (coordinateHopfAlgebra R A)) (CommAlgCat.of S T) ≃* ((S ⊗[R] A) ⊗[S] T)ˣ :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := coordinateHopfAlgebra R A)
    (R := T)).symm.trans ((pointsMulEquiv R A T).trans (baseChangeMulEquiv R S A T))

private theorem extendedPointsMulEquiv_apply
    (y : WithConv (S ⊗[R] coordinateHopfAlgebra R A →ₐ[S] T)) :
    extendedPointsMulEquiv R S A T y = baseChangeMulEquiv R S A T (pointsMulEquiv R A T
      ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm y)) :=
  rfl

private theorem extendedPointsMulEquiv_mapValue {T U : Type u} [CommRing T] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [CommRing U] [Algebra S U] [Algebra R U]
    [IsScalarTower R S U] (g : T →ₐ[S] U)
    (x : HopfAlgebra.points (R := S) (H := coordinateHopfAlgebra S (S ⊗[R] A)) (CommAlgCat.of S T))
    (y : HopfAlgebra.points (R := S) (H := CommHopfAlgCat.baseChange (K := S)
      (coordinateHopfAlgebra R A)) (CommAlgCat.of S T))
    (h : pointsMulEquiv S (S ⊗[R] A) T x = extendedPointsMulEquiv R S A T y) :
    pointsMulEquiv S (S ⊗[R] A) U
        (AlgHom.mapValue (H := coordinateHopfAlgebra S (S ⊗[R] A)) g x) =
      extendedPointsMulEquiv R S A U (AlgHom.mapValue (H := CommHopfAlgCat.baseChange (K := S)
        (coordinateHopfAlgebra R A)) g y) := by
  rw [pointsMulEquiv_mapValue, h, extendedPointsMulEquiv_apply, extendedPointsMulEquiv_apply,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue, pointsMulEquiv_mapValue, baseChangeMulEquiv_map]

variable (R S A) in
/-- **The affine group of units commutes with extension of scalars**: the extension to `S` of the
unit group of the `R`-algebra `A` is the unit group of the `S`-algebra `S ⊗[R] A`. On points this is
`TauCeti.UnitGroup.baseChangeMulEquiv`. -/
def coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R A) ≅
      coordinateHopfAlgebra S (S ⊗[R] A) :=
  CommHopfAlgCat.isoOfPointsTower (S := R) (fun T _ _ ↦ ((S ⊗[R] A) ⊗[S] T)ˣ)
    (fun T _ _ ↦ pointsMulEquiv S (S ⊗[R] A) T) (fun T _ _ _ _ ↦ extendedPointsMulEquiv R S A T)
    fun g x y ↦ extendedPointsMulEquiv_mapValue g x y

variable {T}

/-- A point `y` of the extension to `S` of the unit group of `A` gives, by precomposition with the
inverse of `coordinateHopfAlgebraBaseChangeIso`, the unit of `(S ⊗[R] A) ⊗[S] T` that corresponds
to the unit of `A ⊗[R] T` given by the restriction of `y`. -/
@[simp]
theorem pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_inv
    (y : WithConv (S ⊗[R] coordinateHopfAlgebra R A →ₐ[S] T)) :
    pointsMulEquiv S (S ⊗[R] A) T (toConv (y.ofConv.comp
        (coordinateHopfAlgebraBaseChangeIso R S A).inv.hom.toAlgHom)) =
      baseChangeMulEquiv R S A T (pointsMulEquiv R A T
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm y)) := by
  rw [← extendedPointsMulEquiv_apply, coordinateHopfAlgebraBaseChangeIso]
  -- `exact` unfolds the bundled algebra `CommAlgCat.of S T` to `T` with its algebra structure.
  exact CommHopfAlgCat.apply_comp_isoOfPointsTower_inv (S := R) _ _ _ _ (A := .of S T)
    (pointsMulEquiv S (S ⊗[R] A) T) (extendedPointsMulEquiv R S A T)
    (fun U _ _ _ _ g x y ↦ extendedPointsMulEquiv_mapValue g x y) y

/-- A point `x` of the unit group of `S ⊗[R] A` gives, by precomposition with
`coordinateHopfAlgebraBaseChangeIso`, a point of the extension to `S` of the unit group of `A`,
whose restriction is the unit of `A ⊗[R] T` that corresponds to `x`. -/
@[simp]
theorem pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom
    (x : WithConv (coordinateHopfAlgebra S (S ⊗[R] A) →ₐ[S] T)) :
    baseChangeMulEquiv R S A T (pointsMulEquiv R A T
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm (toConv (x.ofConv.comp
          (coordinateHopfAlgebraBaseChangeIso R S A).hom.hom.toAlgHom)))) =
      pointsMulEquiv S (S ⊗[R] A) T x := by
  rw [← extendedPointsMulEquiv_apply, coordinateHopfAlgebraBaseChangeIso]
  -- `exact` unfolds the bundled algebra `CommAlgCat.of S T` to `T` with its algebra structure.
  exact CommHopfAlgCat.apply_comp_isoOfPointsTower_hom (S := R) _ _ _ _ (A := .of S T)
    (pointsMulEquiv S (S ⊗[R] A) T) (extendedPointsMulEquiv R S A T)
    (fun U _ _ _ _ g x y ↦ extendedPointsMulEquiv_mapValue g x y) x

end HopfBaseChange

/-! ### Homomorphisms defined over an extension -/

section MapBaseChange

variable {R S A B C : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]
  [Ring B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
  [Ring C] [Algebra R C] [Module.Finite R C] [Module.Free R C]

/-- **Homomorphisms over `S` into the extended unit group are determined by one unit.** This is the
version of `TauCeti.UnitGroup.hom_ext` for the extension to `S` of the affine group of units of `B`:
two homomorphisms from `Spec H`, for a commutative bialgebra `H` over `S`, are equal if the points
of the unit group with values in `H` that they define are the same unit of `B ⊗[R] H`. -/
theorem baseChange_bialgHom_ext {H : Type u} [CommRing H] [_root_.Bialgebra S H] [Algebra R H]
    [IsScalarTower R S H] {φ ψ : S ⊗[R] coordinateHopfAlgebra R B →ₐc[S] H}
    (h : pointsMulEquiv R B H
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm (toConv φ.toAlgHom)) =
      pointsMulEquiv R B H
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm (toConv ψ.toAlgHom))) :
    φ = ψ :=
  BialgHom.coe_toAlgHom_injective <| toConv_injective <|
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm.injective <|
      (pointsMulEquiv R B _).injective h

/-- **The homomorphism of unit groups over `S` of a homomorphism of algebras over `S`.** For
`f : S ⊗[R] A →ₐ[S] S ⊗[R] B` this is the coordinate map of the homomorphism from the extension to
`S` of the unit group of `A` to that of the unit group of `B`. The map `f` need not be defined over
`R`. -/
def mapBaseChange (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) :
    CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R B) ⟶
      CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R A) :=
  (coordinateHopfAlgebraBaseChangeIso R S B).hom ≫ map f ≫
    (coordinateHopfAlgebraBaseChangeIso R S A).inv

/-- `mapBaseChange f` is `map f` read through the identification of the unit group of `S ⊗[R] A`
with the extension to `S` of the unit group of `A`. -/
theorem mapBaseChange_def (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) :
    mapBaseChange f = (coordinateHopfAlgebraBaseChangeIso R S B).hom ≫ map f ≫
      (coordinateHopfAlgebraBaseChangeIso R S A).inv :=
  (rfl)

/-- The identity of `S ⊗[R] A` induces the identity. -/
@[simp]
theorem mapBaseChange_id : mapBaseChange (AlgHom.id S (S ⊗[R] A)) =
    𝟙 (CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R A)) := by
  simp [mapBaseChange_def]

/-- The coordinate map of a composite is the composite of the coordinate maps in the other order. -/
@[simp, reassoc]
theorem mapBaseChange_comp (g : S ⊗[R] B →ₐ[S] S ⊗[R] C) (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) :
    mapBaseChange (g.comp f) = mapBaseChange g ≫ mapBaseChange f := by
  simp [mapBaseChange_def, map_comp]

/-- **The effect of `mapBaseChange f` on points**: under the identifications of the points over an
`S`-algebra `T` with the units of `(S ⊗[R] A) ⊗[S] T` and of `(S ⊗[R] B) ⊗[S] T`, it is `f ⊗ id`. -/
@[simp]
theorem pointsMulEquiv_comp_mapBaseChange (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) {T : Type u} [CommRing T]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (y : WithConv (S ⊗[R] coordinateHopfAlgebra R A →ₐ[S] T)) :
    baseChangeMulEquiv R S B T (pointsMulEquiv R B T
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
          (toConv (y.ofConv.comp (mapBaseChange f).hom.toAlgHom)))) =
      Units.map (Algebra.TensorProduct.map f (.id S T) :
          (S ⊗[R] A) ⊗[S] T →* (S ⊗[R] B) ⊗[S] T)
        (baseChangeMulEquiv R S A T (pointsMulEquiv R A T
          ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm y))) := by
  rw [← pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_inv y, ← pointsMulEquiv_comp_map,
    ← pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom]
  simp only [mapBaseChange_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_assoc]

/-- The unit of `mapBaseChange f` is the image under `f ⊗ id` of the unit of the identity. This is
`TauCeti.UnitGroup.pointsMulEquiv_comp_mapBaseChange` at the identity. -/
theorem pointsMulEquiv_mapBaseChange_hom (f : S ⊗[R] A →ₐ[S] S ⊗[R] B) :
    baseChangeMulEquiv R S B _ (pointsMulEquiv R B _
        ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
          (toConv (mapBaseChange f).hom.toAlgHom))) =
      Units.map (Algebra.TensorProduct.map f (.id S (S ⊗[R] coordinateHopfAlgebra R A)) :
          (S ⊗[R] A) ⊗[S] (S ⊗[R] coordinateHopfAlgebra R A) →*
            (S ⊗[R] B) ⊗[S] (S ⊗[R] coordinateHopfAlgebra R A))
        (baseChangeMulEquiv R S A _ (pointsMulEquiv R A _
          ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
            (toConv (AlgHom.id S (S ⊗[R] coordinateHopfAlgebra R A)))))) := by
  simpa only [ofConv_toConv, AlgHom.id_comp] using
    pointsMulEquiv_comp_mapBaseChange f (toConv (AlgHom.id S (S ⊗[R] coordinateHopfAlgebra R A)))

/-- For a homomorphism defined over `R`, `mapBaseChange` is the extension to `S` of `map`. -/
@[simp]
theorem mapBaseChange_tensorProductMap (f : A →ₐ[R] B) :
    mapBaseChange (Algebra.TensorProduct.map (.id S S) f) =
      CommHopfAlgCat.baseChangeMap (K := S) (map f) := by
  refine _root_.CommHopfAlgCat.hom_ext <| baseChange_bialgHom_ext <|
    (baseChangeMulEquiv R S B _).injective ?_
  have h := pointsMulEquiv_comp_map f ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
    (toConv (AlgHom.id S (S ⊗[R] coordinateHopfAlgebra R A))))
  have hb : (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
      (toConv (CommHopfAlgCat.baseChangeMap (K := S) (map f)).hom.toAlgHom) =
      toConv (((AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).symm
        (toConv (AlgHom.id S (S ⊗[R] coordinateHopfAlgebra R A)))).ofConv.comp
          (map f).hom.toAlgHom) := by
    simpa only [CommHopfAlgCat.hom_baseChangeMap, BialgHom.mapDomain_apply, ofConv_toConv,
      AlgHom.id_comp] using BialgHom.baseChangePointsMulEquiv_symm_mapDomain (k := R) (K := S)
        (map f).hom (toConv (AlgHom.id S (S ⊗[R] coordinateHopfAlgebra R A)))
  rw [pointsMulEquiv_mapBaseChange_hom, hb, h]
  ext1
  simp only [Units.coe_map, coe_baseChangeMulEquiv, MonoidHom.coe_ofClass]
  induction ((pointsMulEquiv R A _ _ : (A ⊗[R] (S ⊗[R] coordinateHopfAlgebra R A))ˣ) :
    A ⊗[R] (S ⊗[R] coordinateHopfAlgebra R A)) using TensorProduct.inductionOn with
  | tmul a t => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An isomorphism `S ⊗[R] A ≃ₐ[S] S ⊗[R] B` induces an isomorphism between the extensions to `S`
of the unit groups. -/
def mapBaseChangeIso (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R B) ≅
      CommHopfAlgCat.baseChange (K := S) (coordinateHopfAlgebra R A) :=
  coordinateHopfAlgebraBaseChangeIso R S B ≪≫ mapIso e ≪≫
    (coordinateHopfAlgebraBaseChangeIso R S A).symm

@[simp]
theorem mapBaseChangeIso_hom (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    (mapBaseChangeIso e).hom = mapBaseChange e.toAlgHom := by
  simp [mapBaseChangeIso, mapBaseChange_def]

@[simp]
theorem mapBaseChangeIso_inv (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    (mapBaseChangeIso e).inv = mapBaseChange e.symm.toAlgHom := by
  simp [mapBaseChangeIso, mapBaseChange_def]

end MapBaseChange

end TauCeti.UnitGroup
