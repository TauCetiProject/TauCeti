/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# The affine group of units of a finite free algebra

The functor `S ↦ (A ⊗[R] S)ˣ` takes values in groups, including when `A` is noncommutative.
For `A` finite free over `R`, its underlying set-valued functor is corepresented by the
localization of a polynomial ring at the generic determinant of left multiplication.

Applying the group-valued Yoneda theorem gives a commutative Hopf algebra with this functor
of points. Uniqueness of corepresenting objects identifies the underlying algebra with the
coordinate ring of the principal open, for any choice of finite basis.
The final theorem checks that the isomorphism recovers the explicit point correspondence
of `TauCeti.UnitGroup.pointsEquiv`.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory Opposite

namespace TauCeti.UnitGroup

universe u

section Functor

variable (R A : Type u) [CommRing R] [Semiring A] [Algebra R A]

/-- The group-valued functor of units of an associative algebra after extension of scalars. -/
@[expose]
def functor : CommAlgCat.{u} R ⥤ GrpCat.{u} where
  obj S := GrpCat.of (A ⊗[R] S)ˣ
  map {S T} g := GrpCat.ofHom (Units.map
    (Algebra.TensorProduct.map (AlgHom.id R A) g.hom : A ⊗[R] S →* A ⊗[R] T))
  map_id S := by
    apply GrpCat.hom_ext
    change Units.map (Algebra.TensorProduct.map (AlgHom.id R A) (AlgHom.id R S) :
      A ⊗[R] S →* A ⊗[R] S) = MonoidHom.id _
    rw [Algebra.TensorProduct.map_id]
    exact Units.map_id _
  map_comp {S T U} f g := by
    apply GrpCat.hom_ext
    change Units.map (Algebra.TensorProduct.map (AlgHom.id R A) (g.hom.comp f.hom) :
      A ⊗[R] S →* A ⊗[R] U) = _
    rw [← AlgHom.id_comp (AlgHom.id R A), Algebra.TensorProduct.map_comp]
    exact Units.map_comp
      (Algebra.TensorProduct.map (AlgHom.id R A) f.hom : A ⊗[R] S →* A ⊗[R] T)
      (Algebra.TensorProduct.map (AlgHom.id R A) g.hom : A ⊗[R] T →* A ⊗[R] U)

end Functor

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {ι : Type u} [Fintype ι] (b : Module.Basis ι R A)

/-- The principal open defined by the norm corepresents the underlying functor of points. -/
def corepresentableBy :
    (functor R A ⋙ forget GrpCat.{u}).CorepresentableBy (CommAlgCat.of R (CoordinateRing b)) where
  homEquiv {S} := ConcreteCategory.homEquiv.trans (pointsEquiv b S)
  homEquiv_comp g f := by exact pointsEquiv_comp b g.hom f.hom

variable (R A) [Module.Finite R A] [Module.Free R A]

/-- The group of units of a finite free algebra is an affine group scheme. -/
theorem mem_essImage_pointsFunctor :
    (CommHopfAlgCat.pointsFunctor (R := R)).essImage (functor R A) := by
  rw [CommHopfAlgCat.essImage_pointsFunctor]
  exact (corepresentableBy (Module.Free.chooseBasis R A)).isCorepresentable

/-- A commutative Hopf algebra representing the unit group, independent of a choice of basis. -/
def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  (mem_essImage_pointsFunctor R A).choose.unop

/-- The identification with units is an isomorphism of *group*-valued functors. -/
def pointsFunctorIso :
    CommHopfAlgCat.pointsFunctor.obj (op (coordinateHopfAlgebra R A)) ≅ functor R A :=
  (mem_essImage_pointsFunctor R A).choose_spec.some

/-- The convolution group of points is multiplicatively equivalent to the units. -/
def pointsMulEquiv (S : Type u) [CommRing S] [Algebra R S] :
    WithConv (coordinateHopfAlgebra R A →ₐ[R] S) ≃* (A ⊗[R] S)ˣ :=
  ((pointsFunctorIso R A).app (CommAlgCat.of R S)).groupIsoToMulEquiv

/-- On base points the convolution law recovers the original multiplication of units. -/
def basePointsMulEquiv : WithConv (coordinateHopfAlgebra R A →ₐ[R] R) ≃* Aˣ :=
  (pointsMulEquiv R A R).trans (Units.mapEquiv (Algebra.TensorProduct.rid R R A).toMulEquiv)

variable {R A}

/-- The group isomorphism on points is natural with respect to the value algebra. -/
theorem pointsMulEquiv_mapValue {S T : Type u} [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (g : S →ₐ[R] T) (f : WithConv (coordinateHopfAlgebra R A →ₐ[R] S)) :
    pointsMulEquiv R A T (AlgHom.mapValue g f) = Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) g : A ⊗[R] S →* A ⊗[R] T)
      (pointsMulEquiv R A S f) := by
  exact (pointsFunctorIso R A).hom.naturality_apply (CommAlgCat.ofHom g) f

/-- The corepresentation by the Hopf algebra with its prescribed group isomorphism on points.
Keeping the point map explicit lets us compare it with polynomial coordinates. -/
private def hopfCorepresentableBy :
    (functor R A ⋙ forget GrpCat.{u}).CorepresentableBy
      (CommAlgCat.of R (coordinateHopfAlgebra R A)) where
  homEquiv {S} := ConcreteCategory.homEquiv.trans
    ((WithConv.equiv _).symm.trans (pointsMulEquiv R A S).toEquiv)
  homEquiv_comp g f := by
    have h := pointsMulEquiv_mapValue g.hom (WithConv.toConv f.hom)
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv] at h
    exact h

/-- The underlying algebra of the representing Hopf algebra in coordinates. -/
def coordinateHopfAlgebraAlgEquiv : coordinateHopfAlgebra R A ≃ₐ[R] CoordinateRing b :=
  CommAlgCat.algEquivOfIso (hopfCorepresentableBy.uniqueUpToIso (corepresentableBy b))

/-- Evaluating a point of the principal open through the Hopf algebra gives exactly
the unit obtained from its coordinates. -/
theorem pointsMulEquiv_comp_coordinateHopfAlgebraAlgEquiv
    {S : Type u} [CommRing S] [Algebra R S] (f : CoordinateRing b →ₐ[R] S) :
    pointsMulEquiv R A S (WithConv.toConv (f.comp (coordinateHopfAlgebraAlgEquiv b).toAlgHom)) =
      pointsEquiv b S f := by
  let e := hopfCorepresentableBy (R := R) (A := A)
  have hc : f.comp (coordinateHopfAlgebraAlgEquiv b).toAlgHom =
      ((e.uniqueUpToIso (corepresentableBy b)).hom ≫ CommAlgCat.ofHom f).hom := by
    ext x
    change f (CommAlgCat.algEquivOfIso (e.uniqueUpToIso (corepresentableBy b)) x) = _
    rw [CommAlgCat.algEquivOfIso_apply]
    rfl
  rw [hc]
  change e.homEquiv ((e.uniqueUpToIso (corepresentableBy b)).hom ≫ CommAlgCat.ofHom f) =
    (corepresentableBy b).homEquiv (CommAlgCat.ofHom f)
  have h : e.homEquiv (e.uniqueUpToIso (corepresentableBy b)).hom =
      (corepresentableBy b).homEquiv (𝟙 _) :=
    e.homEquiv.apply_symm_apply _
  rw [e.homEquiv_comp, h, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]

end TauCeti.UnitGroup
