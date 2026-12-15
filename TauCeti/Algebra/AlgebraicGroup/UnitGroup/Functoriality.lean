/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functor
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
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
  exact Algebra.TensorProduct.piLeft_apply (x : (∀ i, A i) ⊗[R] S) i

/-- Finite product splitting commutes with every change of the value algebra. -/
theorem piMulEquiv_map (g : S →ₐ[R] T) (x : ((∀ i, A i) ⊗[R] S)ˣ) (i : ι) :
    piMulEquiv R A T (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R (∀ i, A i)) g : _ →* (∀ i, A i) ⊗[R] T) x) i =
      Units.map (Algebra.TensorProduct.map (AlgHom.id R (A i)) g : _ →* A i ⊗[R] T)
        (piMulEquiv R A S x i) := by
  classical
  let := Fintype.ofFinite ι
  exact Units.ext (Algebra.TensorProduct.piLeft_map g (x : (∀ i, A i) ⊗[R] S) i)

end Products

section Binary

variable (R A B S : Type*) [CommSemiring R] [Semiring A] [Semiring B] [Semiring S]
    [Algebra R A] [Algebra R B] [Algebra R S]

/-- The binary product formula allows factors in different universes. -/
def prodMulEquiv : ((A × B) ⊗[R] S)ˣ ≃* (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ :=
  (Units.mapEquiv (Algebra.TensorProduct.prodLeft R R A B S).toMulEquiv).trans MulEquiv.prodUnits

variable {R A B S} {T : Type*} [Semiring T] [Algebra R T]

/-- Splitting the unit group of a product commutes with every change of the value algebra. -/
theorem prodMulEquiv_map (g : S →ₐ[R] T) (x : ((A × B) ⊗[R] S)ˣ) :
    prodMulEquiv R A B T (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R (A × B)) g : _ →* (A × B) ⊗[R] T) x) =
      Prod.map (Units.map (Algebra.TensorProduct.map (AlgHom.id R A) g : _ →* A ⊗[R] T))
        (Units.map (Algebra.TensorProduct.map (AlgHom.id R B) g : _ →* B ⊗[R] T))
        (prodMulEquiv R A B S x) := by
  have h := Algebra.TensorProduct.prodLeft_map (S := R) g (x : (A × B) ⊗[R] S)
  exact Prod.ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h))

/-- The binary law agrees with the finite-family law on any pair of components.
Taking the two indices of `Fin 2` recovers the binary formula from the family formula. -/
theorem prodMulEquiv_map_pair {ι : Type*} [Finite ι] (C : ι → Type*) [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] (i j : ι) (x : ((∀ k, C k) ⊗[R] S)ˣ) :
    prodMulEquiv R (C i) (C j) S (Units.map
      (Algebra.TensorProduct.map ((Pi.evalAlgHom R C i).prod (Pi.evalAlgHom R C j))
        (AlgHom.id R S) : _ →* (C i × C j) ⊗[R] S) x) =
      (piMulEquiv R C S x i, piMulEquiv R C S x j) := by
  let f := (Pi.evalAlgHom R C i).prod (Pi.evalAlgHom R C j)
  let y := Algebra.TensorProduct.map f (AlgHom.id R S) (x : (∀ k, C k) ⊗[R] S)
  apply Prod.ext
  · apply Units.ext
    refine (Algebra.TensorProduct.prodLeft_apply_fst (S := R) y).trans ?_
    rw [coe_piMulEquiv_apply]
    unfold y
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    rfl
  · apply Units.ext
    refine (Algebra.TensorProduct.prodLeft_apply_snd (S := R) y).trans ?_
    rw [coe_piMulEquiv_apply]
    unfold y
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    rfl

end Binary

section BaseChange

variable (R S A T : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Evaluating after scalar extension is induced by the map
`a ⊗ₜ t ↦ (1 ⊗ₜ a) ⊗ₜ t`. -/
def baseChangeMulEquiv : (A ⊗[R] T)ˣ ≃* ((S ⊗[R] A) ⊗[S] T)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.baseChangeTensorEquiv R S A T).toMulEquiv

variable {R S A T} {U : Type*} [Semiring U] [Algebra R U] [Algebra S U]
    [IsScalarTower R S U]

/-- The identification after extension of scalars commutes with maps of `S`-algebras. -/
theorem baseChangeMulEquiv_map (g : T →ₐ[S] U) (x : (A ⊗[R] T)ˣ) :
    baseChangeMulEquiv R S A U (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) (g.restrictScalars R) : _ →* A ⊗[R] U) x) =
    Units.map (Algebra.TensorProduct.map (AlgHom.id S (S ⊗[R] A)) g :
      _ →* (S ⊗[R] A) ⊗[S] U) (baseChangeMulEquiv R S A T x) := by
  apply Units.ext
  simp only [baseChangeMulEquiv, Units.coe_mapEquiv, Units.coe_map]
  exact Algebra.TensorProduct.baseChangeTensorEquiv_map g (x : A ⊗[R] T)

end BaseChange

universe u v w

variable (R : Type u) (A B : Type v) [CommRing R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B]

/-- The unit group functor of a product is the pointwise product of the two functors. -/
def prodFunctorIso : functor.{u,v,w} R (A × B) ≅ functor R A ⊗ functor R B :=
  NatIso.ofComponents (fun S ↦
    ((functorObjEquiv R (A × B) S).trans ((prodMulEquiv R A B S).trans
      (MulEquiv.prodCongr (functorObjEquiv R A S) (functorObjEquiv R B S)).symm)).toGrpIso)
    fun {S T} g ↦ by
      apply GrpCat.hom_ext
      refine MonoidHom.ext fun x ↦ ?_
      let c (U : CommAlgCat.{w} R) :=
        MulEquiv.prodCongr (functorObjEquiv R A U) (functorObjEquiv R B U)
      have hprod (z : ((functor R A ⊗ functor R B).obj S)) :
          c T (((functor R A ⊗ functor R B).map g).hom z) =
            Prod.map (Units.map
              (Algebra.TensorProduct.map (AlgHom.id R A) g.hom : _ →* A ⊗[R] T))
              (Units.map (Algebra.TensorProduct.map (AlgHom.id R B) g.hom : _ →* B ⊗[R] T))
              (c S z) :=
        Prod.ext (functorObjEquiv_map R A g z.1) (functorObjEquiv_map R B g z.2)
      apply (c T).injective
      rw [GrpCat.hom_comp, GrpCat.hom_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hprod]
      have evalComponent (U : CommAlgCat.{w} R) (y : (functor R (A × B)).obj U) :
          c U (((functorObjEquiv R (A × B) U).trans
            ((prodMulEquiv R A B U).trans (c U).symm)).toMonoidHom y) =
            prodMulEquiv R A B U (functorObjEquiv R (A × B) U y) :=
        (c U).apply_symm_apply _
      simp only [MulEquiv.toGrpIso, GrpCat.hom_ofHom]
      refine (evalComponent T ((functor R (A × B)).map g x)).trans ?_
      refine (congrArg (prodMulEquiv R A B T) (functorObjEquiv_map R (A × B) g x)).trans ?_
      refine (prodMulEquiv_map g.hom _).trans ?_
      exact congrArg (Prod.map _ _) (evalComponent S x).symm

/-- On components the comparison is the multiplicative equivalence on points. -/
theorem prodFunctorIso_hom_app (S : CommAlgCat.{w} R) (x : (functor R (A × B)).obj S) :
    MulEquiv.prodCongr (functorObjEquiv R A S) (functorObjEquiv R B S)
      ((prodFunctorIso R A B).hom.app S x) =
      prodMulEquiv R A B S (functorObjEquiv R (A × B) S x) := by
  exact MulEquiv.apply_symm_apply _ _

/-- Formation of the unit group commutes with extension of scalars. -/
def baseChangeFunctorIso (S : Type v) [CommRing S] [Algebra R S] :
    CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor.{u,v,w} R A ≅
      functor S (S ⊗[R] A) :=
  NatIso.ofComponents (fun T ↦ by
    let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := .of_algebraMap_eq' rfl
    exact ((functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) T)).trans
      ((baseChangeMulEquiv R S A T).trans (functorObjEquiv S (S ⊗[R] A) T).symm)).toGrpIso)
    fun {T U} g ↦ by
      let : Algebra R T := Algebra.compHom T (algebraMap R S)
      have : IsScalarTower R S T := .of_algebraMap_eq' rfl
      let : Algebra R U := Algebra.compHom U (algebraMap R S)
      have : IsScalarTower R S U := .of_algebraMap_eq' rfl
      apply GrpCat.ext
      intro x
      apply (functorObjEquiv S (S ⊗[R] A) U).injective
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, functorObjEquiv_map]
      let e (V : CommAlgCat.{w} S) := functorObjEquiv S (S ⊗[R] A) V
      let f (V : CommAlgCat.{w} S) :=
        functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) V)
      let r := CommAlgCat.restrictScalarsMap (algebraMap R S) g
      refine ((e U).apply_symm_apply (baseChangeMulEquiv R S A U
        (f U ((functor R A).map r x)))).trans ?_
      refine (congrArg (baseChangeMulEquiv R S A U) (functorObjEquiv_map R A r x)).trans ?_
      refine (baseChangeMulEquiv_map (R := R) (A := A) g.hom (f T x)).trans ?_
      exact congrArg (Units.map _) ((e T).apply_symm_apply
        (baseChangeMulEquiv R S A T (f T x))).symm

/-- On points the component is induced by insertion of the intermediate scalar one. -/
theorem baseChangeFunctorIso_hom_app (S : Type v) [CommRing S] [Algebra R S]
    (T : CommAlgCat.{w} S)
    (x : (functor R A).obj (CommAlgCat.restrictScalarsObj (algebraMap R S) T)) :
    letI : Algebra R T := Algebra.compHom T (algebraMap R S)
    letI : IsScalarTower R S T := .of_algebraMap_eq' rfl
    functorObjEquiv S (S ⊗[R] A) T ((baseChangeFunctorIso R A S).hom.app T x) =
      baseChangeMulEquiv R S A T
        (functorObjEquiv R A (CommAlgCat.restrictScalarsObj (algebraMap R S) T) x) := by
  exact MulEquiv.apply_symm_apply _ _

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
  have he (x : (C ⊗[K] T)ˣ) :
      (baseChangeMulEquiv K L C T x : (L ⊗[K] C) ⊗[L] T) =
        Algebra.TensorProduct.baseChangeTensorEquiv K L C T (x : C ⊗[K] T) :=
    Units.coe_mapEquiv (Algebra.TensorProduct.baseChangeTensorEquiv K L C T).toMulEquiv x
  rw [he, coe_pointsEquiv, coe_pointsEquiv, map_sum]
  simp

end Coordinates

end TauCeti.UnitGroup
