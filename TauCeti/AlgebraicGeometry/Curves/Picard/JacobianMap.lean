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
`jacobianMap φ : Jac X ⟶ Jac Y`. This is the covariant (Albanese) functoriality of the Jacobian.

The homomorphism does not depend on the rational point (`jacobianMap_eq_jacobianMap`), since
changing the base point translates both Abel–Jacobi morphisms
(`abelJacobi_eq_pointedTranslate`). Hence the construction is functorial, without any condition
relating the base points: the identity induces the identity (`jacobianMap_id`), and composites
induce composites (`jacobianMap_comp_jacobianMap`). In particular an automorphism of a curve with
a rational point acts on its Jacobian by an automorphism of abelian varieties, whether or not it
fixes the point, and an involution acts by an involution.

## Main definitions

* `TauCeti.AlgebraicGeometry.jacobianMap`: the homomorphism `Jac X ⟶ Jac Y` induced by
  `φ : X ⟶ Y`.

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

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] [IsProper g]
  [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] in
include hφ hx₀ in
/-- A morphism over `k` carries the base point of `x₀` to the base point of its image. -/
private theorem basePoint_comp_homMk (hy₀ : (x₀ ≫ φ) ≫ g = 𝟙 _) (T : Over (Spec (.of k))) :
    basePoint hx₀ T ≫ Over.homMk (V := Over.mk g) φ hφ = basePoint hy₀ T :=
  Over.OverMorphism.ext (by simp)

/-- **The homomorphism of Jacobians induced by a morphism of curves.** For smooth proper
geometrically connected curves `f : X ⟶ Spec k` and `g : Y ⟶ Spec k`, a morphism `φ : X ⟶ Y` over
`k` and a rational point `x₀` of `X`, the unique homomorphism of abelian varieties
`Jac X ⟶ Jac Y` carrying the Abel–Jacobi morphism of `X` normalized at `x₀` to the composite of
`φ` with the Abel–Jacobi morphism of `Y` normalized at `φ(x₀)` (`eq_jacobianMap_iff`). It does
not depend on `x₀` (`jacobianMap_eq_jacobianMap`). -/
def jacobianMap : jacobian f ⟶ jacobian g :=
  have hy₀ : (x₀ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₀]
  (isAlbanese_abelJacobi_jacobian f hx₀).lift
    (Over.homMk (V := Over.mk g) φ hφ ≫ abelJacobi g hy₀ (jacobianRepresentableBy g)) <| by
      rw [← Category.assoc, basePoint_comp_homMk φ hφ hx₀ hy₀]
      exact (isAlbanese_abelJacobi_jacobian g hy₀).comp_eq_one

/-- **The induced homomorphism intertwines the Abel–Jacobi morphisms**: the Abel–Jacobi morphism of
`X` normalized at `x₀`, followed by `jacobianMap φ`, is `φ` followed by the Abel–Jacobi morphism of
`Y` normalized at the image `y₀` of `x₀`. -/
@[reassoc]
theorem abelJacobi_comp_jacobianMap {y₀ : Spec (.of k) ⟶ Y} (hy₀ : y₀ ≫ g = 𝟙 _)
    (hxy : x₀ ≫ φ = y₀) :
    abelJacobi f hx₀ (jacobianRepresentableBy f) ≫ toOverHom (jacobianMap φ hφ hx₀) =
      Over.homMk (V := Over.mk g) φ hφ ≫ abelJacobi g hy₀ (jacobianRepresentableBy g) := by
  subst hxy
  exact (isAlbanese_abelJacobi_jacobian f hx₀).fac ..

/-- **The induced homomorphism is characterized by intertwining the Abel–Jacobi morphisms**
normalized at `x₀` and at its image `y₀`. -/
theorem eq_jacobianMap_iff {y₀ : Spec (.of k) ⟶ Y} (hy₀ : y₀ ≫ g = 𝟙 _) (hxy : x₀ ≫ φ = y₀)
    {ψ : jacobian f ⟶ jacobian g} :
    ψ = jacobianMap φ hφ hx₀ ↔
      abelJacobi f hx₀ (jacobianRepresentableBy f) ≫ toOverHom ψ =
        Over.homMk (V := Over.mk g) φ hφ ≫ abelJacobi g hy₀ (jacobianRepresentableBy g) := by
  subst hxy
  exact (isAlbanese_abelJacobi_jacobian f hx₀).eq_lift_iff _

/-- **The induced homomorphism does not depend on the base point.** -/
theorem jacobianMap_eq_jacobianMap {x₁ : Spec (.of k) ⟶ X} (hx₁ : x₁ ≫ f = 𝟙 _) :
    jacobianMap φ hφ hx₀ = jacobianMap φ hφ hx₁ := by
  have hy₀ : (x₀ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₀]
  have hy₁ : (x₁ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₁]
  -- Both Abel–Jacobi morphisms are translated when the base point moves from `x₀` to `x₁`.
  rw [eq_jacobianMap_iff φ hφ hx₁ hy₁ rfl,
    abelJacobi_eq_pointedTranslate f hx₀ hx₁ _ (jacobianRepresentableBy_homEquiv_mul f),
    ← GrpObj.pointedTranslate_comp, abelJacobi_comp_jacobianMap φ hφ hx₀ hy₀ rfl,
    abelJacobi_eq_pointedTranslate g hy₀ hy₁ _ (jacobianRepresentableBy_homEquiv_mul g),
    ← basePoint_comp_homMk φ hφ hx₁ hy₁, GrpObj.comp_pointedTranslate]

omit [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] in
/-- **The identity of a curve induces the identity of its Jacobian.** -/
@[simp]
theorem jacobianMap_id : jacobianMap (𝟙 X) (Category.id_comp f) hx₀ = 𝟙 (jacobian f) := by
  refine ((eq_jacobianMap_iff _ _ hx₀ hx₀ (Category.comp_id x₀)).2 ?_).symm
  rw [toOverHom_id, Category.comp_id, show Over.homMk (V := Over.mk f) (𝟙 X) (Category.id_comp f) =
    𝟙 _ from Over.OverMorphism.ext rfl, Category.id_comp]

/-- **Composites of morphisms of curves induce composites of homomorphisms of Jacobians**, for
any rational points of the two sources. -/
@[reassoc]
theorem jacobianMap_comp_jacobianMap (ψ : Y ⟶ Z) (hψ : ψ ≫ h = g) {y₀ : Spec (.of k) ⟶ Y}
    (hy₀ : y₀ ≫ g = 𝟙 _) :
    jacobianMap φ hφ hx₀ ≫ jacobianMap ψ hψ hy₀ =
      jacobianMap (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) hx₀ := by
  have hφ₀ : (x₀ ≫ φ) ≫ g = 𝟙 _ := by rw [Category.assoc, hφ, hx₀]
  have hψ₀ : ((x₀ ≫ φ) ≫ ψ) ≫ h = 𝟙 _ := by rw [Category.assoc, hψ, hφ₀]
  rw [jacobianMap_eq_jacobianMap ψ hψ hy₀ hφ₀,
    eq_jacobianMap_iff _ _ hx₀ hψ₀ (Category.assoc _ _ _).symm, toOverHom_comp,
    abelJacobi_comp_jacobianMap_assoc φ hφ hx₀ hφ₀ rfl,
    abelJacobi_comp_jacobianMap ψ hψ hφ₀ hψ₀ rfl,
    ← Category.assoc, ← Over.homMk_comp]

omit [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g] in
/-- **An involution of a curve induces an involution of its Jacobian.** -/
theorem jacobianMap_comp_self_of_comp_self (φ : X ⟶ X) (hφ : φ ≫ f = f) (hφφ : φ ≫ φ = 𝟙 X) :
    jacobianMap φ hφ hx₀ ≫ jacobianMap φ hφ hx₀ = 𝟙 (jacobian f) := by
  rw [jacobianMap_comp_jacobianMap]
  simp only [hφφ, jacobianMap_id]

end

end TauCeti.AlgebraicGeometry
