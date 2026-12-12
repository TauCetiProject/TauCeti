/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.Core
public import TauCeti.CategoryTheory.Sites.Descent.Over

/-!
# The fpqc stack of Picard groupoids

Invertible modules descend by quasi-coherent descent and fpqc reflection of invertibility.
Taking the core gives effective descent of line bundles and their isomorphisms. The fibre
over a scheme is equivalent to its Picard groupoid.

## References

* The Stacks Project, Proposition 35.5.2 (023T) and Lemma 35.7.6 (05B2).
-/

public section

open CategoryTheory Opposite Bicategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace Descent

/-- The category of invertible quasi-coherent modules is the category of invertible sheaves.
The object projections type the computation laws for the underlying morphisms. -/
@[expose]
noncomputable def invertiblePseudofunctorEquiv (X : Scheme.{u}) :
    invertiblePseudofunctor.obj (.mk (op X)) ≌ InvertibleSheaf X where
  functor :=
    { obj M := ⟨M.obj.obj, (isInvertible_prop_iff _ _).mp M.property⟩
      map φ := ⟨φ.hom.hom⟩ }
  inverse :=
    { obj L := ⟨(InvertibleSheaf.toQuasicoherent X).obj L,
        (isInvertible_prop_iff _ _).mpr L.property⟩
      map φ := ⟨(InvertibleSheaf.toQuasicoherent X).map φ⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The fibre comparison retains the underlying module. -/
@[simp]
theorem invertiblePseudofunctorEquiv_functor_obj_obj
    (X : Scheme.{u}) (M : invertiblePseudofunctor.obj (.mk (op X))) :
    ((invertiblePseudofunctorEquiv X).functor.obj M).obj = M.obj.obj := (rfl)

/-- The inverse fibre comparison views the line bundle as a quasi-coherent module. -/
@[simp]
theorem invertiblePseudofunctorEquiv_inverse_obj_obj (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((invertiblePseudofunctorEquiv X).inverse.obj L).obj =
      (InvertibleSheaf.toQuasicoherent X).obj L := (rfl)

/-- The fibre comparison retains the underlying morphism. -/
@[simp]
theorem invertiblePseudofunctorEquiv_functor_map_hom (X : Scheme.{u})
    {M N : invertiblePseudofunctor.obj (.mk (op X))} (φ : M ⟶ N) :
    ((invertiblePseudofunctorEquiv X).functor.map φ).hom = φ.hom.hom := (rfl)

/-- The inverse fibre comparison views a line-bundle morphism as quasi-coherent. -/
@[simp]
theorem invertiblePseudofunctorEquiv_inverse_map_hom (X : Scheme.{u})
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((invertiblePseudofunctorEquiv X).inverse.map φ).hom =
      (InvertibleSheaf.toQuasicoherent X).map φ := (rfl)

end Descent

/-- The contravariant pseudofunctor of line bundles and their isomorphisms.
Its fibre type is used in the functor and inverse equations for the Picard comparison. -/
@[expose]
noncomputable def picardGroupoidPseudofunctor : SchPseudofunctor.{u} :=
  Descent.invertiblePseudofunctor.core

/-- The Picard pseudofunctor is the core of the invertible-module pseudofunctor. -/
theorem picardGroupoidPseudofunctor_eq :
    picardGroupoidPseudofunctor.{u} = Descent.invertiblePseudofunctor.core := (rfl)

/-- Over each scheme the fibre of the pseudofunctor is its Picard groupoid. -/
noncomputable def picardGroupoidPseudofunctorEquiv (X : Scheme.{u}) :
    picardGroupoidPseudofunctor.obj (.mk (op X)) ≌ picardGroupoid X :=
  (Descent.invertiblePseudofunctorEquiv X).core

/-- The Picard comparison restricts the fibre equivalence to isomorphisms. -/
@[simp]
theorem picardGroupoidPseudofunctorEquiv_functor (X : Scheme.{u}) :
    (picardGroupoidPseudofunctorEquiv X).functor =
      (Descent.invertiblePseudofunctorEquiv X).functor.core := (rfl)

/-- The inverse Picard comparison restricts the inverse fibre equivalence. -/
@[simp]
theorem picardGroupoidPseudofunctorEquiv_inverse (X : Scheme.{u}) :
    (picardGroupoidPseudofunctorEquiv X).inverse =
      (Descent.invertiblePseudofunctorEquiv X).inverse.core := (rfl)

/-- In the Picard stack, both line bundles and their isomorphisms have fpqc descent. -/
instance picardGroupoidPseudofunctor_isStack_fpqcTopology :
    picardGroupoidPseudofunctor.{u}.IsStack Scheme.fpqcTopology := by
  rw [picardGroupoidPseudofunctor_eq]
  infer_instance

/-- The Picard stack restricts to the fpqc slice site over each scheme. -/
theorem picardGroupoidPseudofunctor_isStack_over_fpqcTopology (X : Scheme.{u}) :
    (picardGroupoidPseudofunctor.over X).IsStack (Scheme.fpqcTopology.over X) :=
  inferInstance

end TauCeti.AlgebraicGeometry
