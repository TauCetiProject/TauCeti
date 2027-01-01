/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BasepointChange

/-!
# The homomorphism of Jacobians induced by a morphism of curves

Let `f : X ⟶ Spec k` and `g : Y ⟶ Spec k` be smooth proper geometrically connected curves over a
field `k`, and let `φ : X ⟶ Y` be a morphism over `k`. Suppose that `X` has a rational point `x₀`.
By the Albanese property of the Jacobian (`isAlbanese_abelJacobi_jacobian`), the composite of `φ`
with the Abel–Jacobi morphism of `Y` normalized at `φ(x₀)` factors through the Abel–Jacobi
morphism of `X` normalized at `x₀` by a unique homomorphism of abelian varieties
`jacobianMap φ : Jac X ⟶ Jac Y`. This is the covariant (Albanese) functoriality of the Jacobian,
the case of curves of `AbelianVariety.IsAlbanese.inducedHom_comp_inducedHom`.

The homomorphism does not depend on the rational point (`jacobianMap_eq_jacobianMap`), since
changing the base point translates both Abel–Jacobi morphisms
(`abelJacobi_eq_pointedTranslate`). Hence the construction is functorial, without any condition
relating the base points: the identity induces the identity (`jacobianMap_id`), and composites
induce composites (`jacobianMap_comp_jacobianMap`). In particular an automorphism over `k` of a
curve with a rational point acts on its Jacobian by an automorphism of abelian varieties, whether or
not it fixes the point, and an involution acts by an involution.

## Main definitions

* `TauCeti.AlgebraicGeometry.jacobianMap`: the homomorphism `Jac X ⟶ Jac Y` induced by
  `φ : X ⟶ Y`.
* `TauCeti.AlgebraicGeometry.jacobianMapIso`: the isomorphism `Jac X ≅ Jac Y` induced by an
  isomorphism `X ≅ Y`.

## Main results

* `TauCeti.AlgebraicGeometry.abelJacobi_comp_jacobianMap`: it intertwines the Abel–Jacobi
  morphisms, and `TauCeti.AlgebraicGeometry.eq_jacobianMap_iff` characterizes it by this.
* `TauCeti.AlgebraicGeometry.jacobianMap_eq_jacobianMap`: it does not depend on the base point.
* `TauCeti.AlgebraicGeometry.jacobianMap_id` and
  `TauCeti.AlgebraicGeometry.jacobianMap_comp_jacobianMap`: functoriality.
* `TauCeti.AlgebraicGeometry.jacobianMap_comp_self_of_comp_self`: an involution of the curve
  induces an involution of the Jacobian.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, Section 6 (the universal property of the Abel–Jacobi map and the
  functoriality it gives).
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry AbelianVariety AbelianVariety.Hom

universe u

noncomputable section

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {g : Y ⟶ Spec (.of k)} [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
  {h : Z ⟶ Spec (.of k)} [IsProper h] [SmoothOfRelativeDimension 1 h] [GeometricallyConnected h]
  (φ : X ⟶ Y) (hφ : φ ≫ g = f) {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)

/-- **The homomorphism of Jacobians induced by a morphism of curves.** For smooth proper
geometrically connected curves `f : X ⟶ Spec k` and `g : Y ⟶ Spec k`, a morphism `φ : X ⟶ Y` over
`k` and a rational point `x₀` of `X`, the unique homomorphism of abelian varieties
`Jac X ⟶ Jac Y` carrying the Abel–Jacobi morphism of `X` normalized at `x₀` to the composite of
`φ` with the Abel–Jacobi morphism of `Y` normalized at `φ(x₀)` (`eq_jacobianMap_iff`). It does
not depend on `x₀` (`jacobianMap_eq_jacobianMap`). -/
def jacobianMap : jacobian f ⟶ jacobian g :=
  (isAlbanese_abelJacobi_jacobian f hx₀).inducedHom
    (Over.homMk (V := Over.mk g) φ hφ ≫
      abelJacobi g (x₀ := x₀ ≫ φ) (by rw [Category.assoc, hφ, hx₀]) (jacobianRepresentableBy g))

/-- **The induced homomorphism is characterized by intertwining the Abel–Jacobi morphisms**
normalized at `x₀` and at its image `y₀`. -/
theorem eq_jacobianMap_iff {y₀ : Spec (.of k) ⟶ Y} (hy₀ : y₀ ≫ g = 𝟙 _) (hxy : x₀ ≫ φ = y₀)
    {ψ : jacobian f ⟶ jacobian g} :
    ψ = jacobianMap φ hφ hx₀ ↔
      abelJacobi f hx₀ (jacobianRepresentableBy f) ≫ toOverHom ψ =
        Over.homMk (V := Over.mk g) φ hφ ≫ abelJacobi g hy₀ (jacobianRepresentableBy g) := by
  subst hxy
  rw [jacobianMap, IsAlbanese.eq_inducedHom_iff, GrpObj.pointedTranslate_eq_self]
  rw [basePoint_comp_homMk_assoc]
  exact (isAlbanese_abelJacobi_jacobian g hy₀).comp_eq_one

/-- **The induced homomorphism intertwines the Abel–Jacobi morphisms**: the Abel–Jacobi morphism of
`X` normalized at `x₀`, followed by `jacobianMap φ`, is `φ` followed by the Abel–Jacobi morphism of
`Y` normalized at the image `y₀` of `x₀`. -/
@[reassoc]
theorem abelJacobi_comp_jacobianMap {y₀ : Spec (.of k) ⟶ Y} (hy₀ : y₀ ≫ g = 𝟙 _)
    (hxy : x₀ ≫ φ = y₀) :
    abelJacobi f hx₀ (jacobianRepresentableBy f) ≫ toOverHom (jacobianMap φ hφ hx₀) =
      Over.homMk (V := Over.mk g) φ hφ ≫ abelJacobi g hy₀ (jacobianRepresentableBy g) :=
  (eq_jacobianMap_iff φ hφ hx₀ hy₀ hxy).1 rfl

/-- **The induced homomorphism does not depend on the base point.** -/
theorem jacobianMap_eq_jacobianMap {x₁ : Spec (.of k) ⟶ X} (hx₁ : x₁ ≫ f = 𝟙 _) :
    jacobianMap φ hφ hx₀ = jacobianMap φ hφ hx₁ := by
  have hy₀ : (x₀ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₀]
  have hy₁ : (x₁ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₁]
  -- Both Abel–Jacobi morphisms are translated when the base point moves from `x₀` to `x₁`.
  simp only [jacobianMap,
    abelJacobi_eq_pointedTranslate f hx₀ hx₁ _ (jacobianRepresentableBy_homEquiv_mul f),
    abelJacobi_eq_pointedTranslate g hy₀ hy₁ _ (jacobianRepresentableBy_homEquiv_mul g),
    IsAlbanese.inducedHom_comp_pointedTranslate,
    (isAlbanese_abelJacobi_jacobian f hx₀).inducedHom_pointedTranslate]

omit [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] in
/-- **The identity of a curve induces the identity of its Jacobian.** -/
@[simp]
theorem jacobianMap_id : jacobianMap (𝟙 X) (Category.id_comp f) hx₀ = 𝟙 (jacobian f) := by
  have hid : Over.homMk (V := Over.mk f) (𝟙 X) (Category.id_comp f) = 𝟙 (Over.mk f) :=
    Over.OverMorphism.ext rfl
  simp only [jacobianMap, hid, Category.id_comp, Category.comp_id, IsAlbanese.inducedHom_self]

/-- **Composites of morphisms of curves induce composites of homomorphisms of Jacobians**, for
any rational points of the two sources. -/
@[reassoc]
theorem jacobianMap_comp_jacobianMap (ψ : Y ⟶ Z) (hψ : ψ ≫ h = g) {y₀ : Spec (.of k) ⟶ Y}
    (hy₀ : y₀ ≫ g = 𝟙 _) :
    jacobianMap φ hφ hx₀ ≫ jacobianMap ψ hψ hy₀ =
      jacobianMap (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) hx₀ := by
  have hφ₀ : (x₀ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₀]
  rw [jacobianMap_eq_jacobianMap ψ hψ hy₀ hφ₀]
  have hcomp := Over.homMk_comp (U := Over.mk f) (V := Over.mk g) (W := Over.mk h) φ ψ hφ hψ
  simp only [jacobianMap, IsAlbanese.inducedHom_comp_inducedHom, hcomp, Category.assoc]

omit [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] in
/-- **An involution of a curve induces an involution of its Jacobian.** -/
theorem jacobianMap_comp_self_of_comp_self (φ : X ⟶ X) (hφ : φ ≫ f = f) (hφφ : φ ≫ φ = 𝟙 X) :
    jacobianMap φ hφ hx₀ ≫ jacobianMap φ hφ hx₀ = 𝟙 (jacobian f) := by
  rw [jacobianMap_comp_jacobianMap]
  simp only [hφφ, jacobianMap_id]

/-- **Isomorphic curves have isomorphic Jacobians**: the isomorphism `Jac X ≅ Jac Y` induced by an
isomorphism `e : X ≅ Y` over `k`. -/
def jacobianMapIso (e : X ≅ Y) (he : e.hom ≫ g = f) : jacobian f ≅ jacobian g where
  hom := jacobianMap e.hom he hx₀
  inv := jacobianMap e.inv (by rw [← he, e.inv_hom_id_assoc]) (x₀ := x₀ ≫ e.hom)
    (by rw [Category.assoc, he, hx₀])
  hom_inv_id := by
    rw [jacobianMap_comp_jacobianMap]
    simp only [e.hom_inv_id, jacobianMap_id]
  inv_hom_id := by
    rw [jacobianMap_comp_jacobianMap]
    simp only [e.inv_hom_id, jacobianMap_id]

/-- The isomorphism of Jacobians induced by `e` is the homomorphism induced by `e.hom`. -/
@[simp]
theorem jacobianMapIso_hom (e : X ≅ Y) (he : e.hom ≫ g = f) :
    (jacobianMapIso hx₀ e he).hom = jacobianMap e.hom he hx₀ :=
  (rfl)

/-- The inverse of the isomorphism of Jacobians induced by `e` is the homomorphism induced by
`e.inv`, for any rational point of `Y`. -/
theorem jacobianMapIso_inv (e : X ≅ Y) (he : e.hom ≫ g = f) {y₀ : Spec (.of k) ⟶ Y}
    (hy₀ : y₀ ≫ g = 𝟙 _) :
    (jacobianMapIso hx₀ e he).inv =
      jacobianMap e.inv (by rw [← he, e.inv_hom_id_assoc]) hy₀ :=
  jacobianMap_eq_jacobianMap ..

end

end TauCeti.AlgebraicGeometry
