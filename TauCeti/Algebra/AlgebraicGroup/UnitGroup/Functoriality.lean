/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.TensorProduct.Pi

/-!
# Products and base change of unit groups

The unit group of a product of two algebras is the product of their unit groups.
Tensoring the projections of the algebra product with a test algebra gives a multiplicative
equivalence on units. This equivalence is natural in the test algebra, so it identifies
the group-valued functors. Likewise, extending scalars from `R` to `S` amounts to evaluating
the original functor on `S`-algebras viewed as `R`-algebras.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory MonoidalCategory

namespace TauCeti.UnitGroup

section Points

variable (R A B S : Type*) [CommSemiring R] [Semiring A] [Semiring B] [Semiring S]
    [Algebra R A] [Algebra R B] [Algebra R S]

/-- Points of the unit group of a product algebra split into the two groups of units. -/
def prodMulEquiv : ((A × B) ⊗[R] S)ˣ ≃* (A ⊗[R] S)ˣ × (B ⊗[R] S)ˣ :=
  (Units.mapEquiv (Algebra.TensorProduct.prodLeft R R A B S).toMulEquiv).trans MulEquiv.prodUnits

variable {R A B S} {T : Type*} [Semiring T] [Algebra R T]

private theorem prodLeft_map (g : S →ₐ[R] T) (x : (A × B) ⊗[R] S) :
    Algebra.TensorProduct.prodLeft R R A B T
      (Algebra.TensorProduct.map (AlgHom.id R (A × B)) g x) =
    Prod.map (Algebra.TensorProduct.map (AlgHom.id R A) g)
      (Algebra.TensorProduct.map (AlgHom.id R B) g)
      (Algebra.TensorProduct.prodLeft R R A B S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => simp
  | add x y hx hy => simp [hx, hy, Prod.ext_iff]

/-- Splitting the unit group of a product commutes with every change of the value algebra. -/
theorem prodMulEquiv_map (g : S →ₐ[R] T) (x : ((A × B) ⊗[R] S)ˣ) :
    prodMulEquiv R A B T (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R (A × B)) g : _ →* (A × B) ⊗[R] T) x) =
      Prod.map (Units.map (Algebra.TensorProduct.map (AlgHom.id R A) g : _ →* A ⊗[R] T))
        (Units.map (Algebra.TensorProduct.map (AlgHom.id R B) g : _ →* B ⊗[R] T))
        (prodMulEquiv R A B S x) :=
  Prod.ext (Units.ext (congrArg Prod.fst (prodLeft_map g (x : (A × B) ⊗[R] S))))
    (Units.ext (congrArg Prod.snd (prodLeft_map g (x : (A × B) ⊗[R] S))))

end Points

universe u

variable (R A B : Type u) [CommRing R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- The unit group functor of a product is the pointwise product of the two functors. -/
def prodFunctorIso : functor R (A × B) ≅ functor R A ⊗ functor R B :=
  NatIso.ofComponents (fun S ↦ (prodMulEquiv R A B S).toGrpIso) fun {S T} g ↦ by
    apply GrpCat.hom_ext
    exact MonoidHom.ext fun x ↦ prodMulEquiv_map (A := A) (B := B) g.hom x

section BaseChange

variable (R S A T : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Moving scalars to the left makes it possible to cancel the middle factor even
for noncommutative `A`. -/
private def baseChangeTensorEquiv : A ⊗[R] T ≃ₐ[R] (S ⊗[R] A) ⊗[S] T :=
  (Algebra.TensorProduct.comm R A T).trans <|
    ((Algebra.TensorProduct.congr (Algebra.TensorProduct.rid S S T).symm
      (.refl : A ≃ₐ[R] A)).trans <|
      (Algebra.TensorProduct.assoc R S S T S A).trans
        (Algebra.TensorProduct.comm S T (S ⊗[R] A))).restrictScalars R

/-- Extending scalars to `S` before evaluating the unit group on `T` gives the same group. -/
def baseChangeMulEquiv : (A ⊗[R] T)ˣ ≃* ((S ⊗[R] A) ⊗[S] T)ˣ :=
  Units.mapEquiv (baseChangeTensorEquiv R S A T).toMulEquiv

variable {R S A T} {U : Type*} [Semiring U] [Algebra R U] [Algebra S U]
    [IsScalarTower R S U]

/-- The identification after extension of scalars commutes with maps of `S`-algebras. -/
theorem baseChangeMulEquiv_map (g : T →ₐ[S] U) (x : (A ⊗[R] T)ˣ) :
    baseChangeMulEquiv R S A U (Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) (g.restrictScalars R) : _ →* A ⊗[R] U) x) =
    Units.map (Algebra.TensorProduct.map (AlgHom.id S (S ⊗[R] A)) g :
      _ →* (S ⊗[R] A) ⊗[S] U) (baseChangeMulEquiv R S A T x) := by
  apply Units.ext
  change baseChangeTensorEquiv R S A U
    (Algebra.TensorProduct.map (AlgHom.id R A) (g.restrictScalars R) (x : A ⊗[R] T)) =
    Algebra.TensorProduct.map (AlgHom.id S (S ⊗[R] A)) g
      (baseChangeTensorEquiv R S A T (x : A ⊗[R] T))
  induction (x : A ⊗[R] T) using TensorProduct.inductionOn with
  | tmul a t => simp [baseChangeTensorEquiv]
  | add x y hx hy => simp only [map_add, hx, hy]

end BaseChange

/-- Formation of the unit group commutes with extension of scalars, as group-valued functors. -/
def baseChangeFunctorIso (S : Type u) [CommRing S] [Algebra R S] :
    CommAlgCat.restrictScalars (algebraMap R S) ⋙ functor R A ≅ functor S (S ⊗[R] A) :=
  NatIso.ofComponents (fun T ↦ by
    let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := .of_algebraMap_eq' rfl
    exact (baseChangeMulEquiv R S A T).toGrpIso) fun {T U} g ↦ by
      let : Algebra R T := Algebra.compHom T (algebraMap R S)
      have : IsScalarTower R S T := .of_algebraMap_eq' rfl
      let : Algebra R U := Algebra.compHom U (algebraMap R S)
      have : IsScalarTower R S U := .of_algebraMap_eq' rfl
      apply GrpCat.hom_ext
      exact MonoidHom.ext fun x ↦ baseChangeMulEquiv_map (R := R) (A := A) g.hom x

end TauCeti.UnitGroup
