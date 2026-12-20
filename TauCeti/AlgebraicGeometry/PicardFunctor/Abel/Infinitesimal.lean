/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf

/-!
# Abel–Jacobi classes over split thickenings

For a split reduction `i ≫ p = 𝟙`, subtracting the Abel–Jacobi class of the constant
lift of the reduced point gives a class in the kernel of reduction. The class is independent
of the chosen base section and maps to the difference of the corresponding classes in the
degree-zero Picard fppf sheaf.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The difference between the degree-zero Abel–Jacobi class of a point and that of the
constant lift of its restriction along a split inclusion. -/
def abelJacobiClassOfSplitReduction {T U : Over S} (i : U ⟶ T) (p : T ⟶ U)
    (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    ((relativePicardDegreeZeroFunctor f).map i.op).hom.ker :=
  ⟨(abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩ /
    (abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨p ≫ i ≫ x⟩, by
    rw [MonoidHom.mem_ker]
    -- Use the presheaf action to express the restriction of the two classes.
    change (relativePicardDegreeZeroFunctor f).map i.op
      ((abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩ /
        (abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨p ≫ i ≫ x⟩) = 1
    simp only [map_div, map_abelJacobiMapToDegreeZero, ← Category.assoc, hi, Category.id_comp,
      div_self']⟩

/-- The value in the degree-zero Picard group is the quotient of the classes of the
point and the constant lift of its reduction. -/
@[simp]
theorem abelJacobiClassOfSplitReduction_val {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val =
      (abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨x⟩ /
        (abelJacobiMapToDegreeZero f hx₀).app (op T) ⟨p ≫ i ≫ x⟩ :=
  (rfl)

/-- The underlying class of a split reduction is the quotient of the two graph-divisor
classes, independently of the reference section used to define the Abel–Jacobi map. -/
theorem relativePicardDegreeZeroFunctorι_app_abelJacobiClassOfSplitReduction_val {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFunctorι f).app (op T)
        (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val =
      (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) x⟩ /
        (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) (p ≫ i ≫ x)⟩ := by
  rw [abelJacobiClassOfSplitReduction_val, map_div,
    relativePicardDegreeZeroFunctorι_app_abelJacobiMapToDegreeZero f hx₀ x,
    relativePicardDegreeZeroFunctorι_app_abelJacobiMapToDegreeZero f hx₀ (p ≫ i ≫ x),
    abelJacobiMap_app_apply f hx₀ (T := op T) x,
    abelJacobiMap_app_apply f hx₀ (T := op T) (p ≫ i ≫ x), div_div_div_cancel_right]

/-- Over a test scheme with trivial Picard group, the infinitesimal Abel class is the
class, mapped into the full relative Picard group, of the ideal of the constant graph divided
by that of the deformed graph. -/
theorem relativePicardPresheafObjMulEquiv_abelJacobiClassOfSplitReduction_val {T U : Over S}
    [Subsingleton (LineBundleClass T.left)] (i : U ⟶ T) (p : T ⟶ U)
    (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    relativePicardPresheafObjMulEquiv f (op T)
        ((relativePicardDegreeZeroFunctorι f).app (op T)
          (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val) =
      graphDivisorIdealClass f (p ≫ i ≫ x) / graphDivisorIdealClass f x := by
  rw [relativePicardDegreeZeroFunctorι_app_abelJacobiClassOfSplitReduction_val, map_div,
    abelMap_app_graphDivisor f x, abelMap_app_graphDivisor f (p ≫ i ≫ x),
    relativePicardPresheafObjMulEquiv_mk, relativePicardPresheafObjMulEquiv_mk, inv_div_inv]

/-- The class of a point relative to the constant lift of its reduction maps to the
difference of the corresponding classes in the degree-zero Picard fppf sheaf. -/
theorem relativePicardDegreeZeroToFppfSheaf_app_abelJacobiClassOfSplitReduction {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroToFppfSheaf f).app (op T)
        (relativePicardDegreeZeroAddPresheafAddEquiv f (op T)
          (Additive.ofMul (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val)) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩ -
        (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨p ≫ i ≫ x⟩ := by
  rw [abelJacobiClassOfSplitReduction_val, ← relativePicardDegreeZeroToFppfSheafAddHom_apply]
  simp only [ofMul_div, map_sub, abelJacobiMapToDegreeZero_app]
  exact congrArg₂ (· - ·)
    (relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapToPicZero f hx₀ x)
    (relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapToPicZero f hx₀ (p ≫ i ≫ x))

end

end TauCeti.AlgebraicGeometry
