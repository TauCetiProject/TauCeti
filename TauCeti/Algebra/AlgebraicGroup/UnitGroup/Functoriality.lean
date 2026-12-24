/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.Category.Grp.Functor
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functor
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.TensorProduct.BaseChange.ScalarTower
public import TauCeti.RingTheory.TensorProduct.Pi

/-!
# Products and base change of unit groups

The unit group of a finite product of algebras is the product of their unit groups.
Tensoring the projections with a test algebra gives a multiplicative equivalence on
units. For a binary product the two algebras can belong to distinct universes.

Extending scalars from `R` to `S` amounts to evaluating the original functor on
`S`-algebras viewed as `R`-algebras. The comparison on units comes from the tensor
map sending `a ⊗ₜ t` to `(1 ⊗ₜ a) ⊗ₜ t`.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory MonoidalCategory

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
  simp only [coe_baseChangeMulEquiv, Units.coe_map]
  exact Algebra.TensorProduct.insertBaseChangeLeft_map g (x : A ⊗[R] T)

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

end TauCeti.UnitGroup
