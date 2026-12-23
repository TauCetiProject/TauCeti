/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference

import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Morphism
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.PicardScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Rigidity.Action

/-!
# Point displacement under connected algebraic actions on curves

Let a geometrically integral monoid scheme act on a smooth proper geometrically connected
curve over a separably closed field. The class of the displacement of a point is independent
of that point: the curve difference satisfies `j(x, g • x) = j(x₀, g • x₀)`.
This identity holds on points valued in every test scheme, including nonreduced ones.
At field-valued points it is an equality of actual line-bundle classes
`𝒪(Γ_{g • x} - Γ_x)`, rather than just their images in the Picard sheaf.

The comparison joins rigidity for maps into group schemes to the graph-divisor description
of the Abel map. For a connected algebraic family of automorphisms, it supplies the constant
point-displacement class used to detect the identity in genus at least two. No characteristic
or genus restriction is needed for the displacement identity itself; translations of elliptic
curves satisfy the same identity.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, proof of the theorem, p. 4.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk f)]
  [GeometricallyIntegral G.hom]

section Represented

variable [HasPicardComponent f 0] {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)

/-- For a geometrically integral monoid acting on a smooth proper geometrically connected
curve, the difference between a point and its translate equals the displacement of the base
point. The identity holds over every test scheme, whenever the degree-zero Picard component
is representable. -/
theorem lift_smul_comp_curveDifference {T : Over (Spec (.of k))}
    (g : T ⟶ G) (x : T ⟶ Over.mk f) :
    lift x (g • x) ≫ curveDifference f =
      lift (basePoint hx₀ T) (g • basePoint hx₀ T) ≫ curveDifference f := by
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f).hom := inferInstanceAs (GeometricallyIntegral f)
  have : IsSeparated (picardComponent f 0).hom := isSeparated_of_grpObj _
  let a := abelJacobi f hx₀ (picardComponentZeroRepresentableBy f)
  have ha : basePoint hx₀ (𝟙_ _) ≫ a = η[_] := by
    simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using
      basePoint_comp_abelJacobi f hx₀ (𝟙_ _)
  rw [curveDifference_eq_difference f hx₀, GrpObj.lift_comp_difference,
    GrpObj.lift_comp_difference, basePoint_comp_abelJacobi, div_one]
  rw [smul_comp_eq_mul_of_isProper (basePoint hx₀ (𝟙_ _)) a ha g x,
    mul_div_cancel_right]
  simp only [comp_orbitMap_assoc, comp_basePoint, a]

end Represented

/-- The line-bundle class of the displacement of a field-valued point under a geometrically
integral monoid action is independent of the point. Here `graphDivisorIdealClass f x` is
`𝒪(-Γ_x)`, so the quotient on the left is `𝒪(Γ_{g • x} - Γ_x)` on the fibre over `ξ`.
No Picard representability or rational-point hypothesis is needed over a separably closed
ground field. -/
theorem graphDivisorIdealClass_div_smul_eq [IsSepClosed k] {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ Spec (.of k)) (g : Over.mk ξ ⟶ G)
    (x y : Over.mk ξ ⟶ Over.mk f) :
    graphDivisorIdealClass f x / graphDivisorIdealClass f (g • x) =
      graphDivisorIdealClass f y / graphDivisorIdealClass f (g • y) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (X ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  have : HasPicardComponent f 0 := inferInstanceAs (HasPicardComponent (X ↘ Spec (.of k)) 0)
  have := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨x₀, hx₀⟩ := (Scheme.Hom.denseRange_rationalSections f).nonempty
  have h := congrArg (fun z ↦ ((picardComponentRepresentableBy f 0).homEquiv z).val)
    ((lift_smul_comp_curveDifference f hx₀ g x).trans
      (lift_smul_comp_curveDifference f hx₀ g y).symm)
  simp only [picardComponentRepresentableBy_homEquiv_lift_comp_curveDifference_val] at h
  rw [abelMapToPicFppf_app_apply f (g • x), abelMapToPicFppf_app_apply f x,
    abelMapToPicFppf_app_apply f (g • y), abelMapToPicFppf_app_apply f y] at h
  have h' : relativePicardAddPresheafMk f (op (Over.mk ξ))
      ((graphDivisorIdealClass f (g • x))⁻¹ / (graphDivisorIdealClass f x)⁻¹) =
      relativePicardAddPresheafMk f (op (Over.mk ξ))
        ((graphDivisorIdealClass f (g • y))⁻¹ / (graphDivisorIdealClass f y)⁻¹) :=
    relativePicardToFppfSheaf_app_injective f ξ (by
      rw [relativePicardAddPresheafMk_div f, relativePicardAddPresheafMk_div f,
        map_sub, map_sub]
      exact h)
  have : Subsingleton (LineBundleClass (op (Over.mk ξ)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  have h'' := congrArg (relativePicardPresheafObjMulEquiv f (op (Over.mk ξ)))
    ((relativePicardAddPresheafMk_eq_iff f _ _ _).mp h')
  rw [relativePicardPresheafObjMulEquiv_mk f, relativePicardPresheafObjMulEquiv_mk f] at h''
  simpa only [inv_div_inv] using h''

end

end AlgebraicGeometry.Scheme.Hom
