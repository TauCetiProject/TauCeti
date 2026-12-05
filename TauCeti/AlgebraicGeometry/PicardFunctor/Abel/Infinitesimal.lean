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

private abbrev degreeZeroAbel :
    yoneda.obj (Over.mk f) ⋙ uliftFunctor.{u + 1} ⟶
      relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat :=
  abelJacobiMapToPicZero f hx₀ ≫ (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom

private lemma map_degreeZeroAbel {T U : Over S} (φ : U ⟶ T) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFunctor f).map φ.op ((degreeZeroAbel f hx₀).app (op T) ⟨x⟩) =
      (degreeZeroAbel f hx₀).app (op U) ⟨φ ≫ x⟩ := by
  exact (NatTrans.naturality_apply (degreeZeroAbel f hx₀) φ.op ⟨x⟩).symm

/-- The difference between the degree-zero Abel–Jacobi class of a point and that of the
constant lift of its restriction along a split inclusion. -/
def abelJacobiClassOfSplitReduction {T U : Over S} (i : U ⟶ T) (p : T ⟶ U)
    (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    ((relativePicardDegreeZeroFunctor f).map i.op).hom.ker :=
  ⟨(degreeZeroAbel f hx₀).app (op T) ⟨x⟩ /
    (degreeZeroAbel f hx₀).app (op T) ⟨p ≫ i ≫ x⟩, by
    rw [MonoidHom.mem_ker]
    -- Use the presheaf action to express the restriction of the two classes.
    change (relativePicardDegreeZeroFunctor f).map i.op
      ((degreeZeroAbel f hx₀).app (op T) ⟨x⟩ /
        (degreeZeroAbel f hx₀).app (op T) ⟨p ≫ i ≫ x⟩) = 1
    simp only [map_div, map_degreeZeroAbel, ← Category.assoc, hi, Category.id_comp, div_self']⟩

/-- The value in the degree-zero Picard group is the quotient of the classes of the
point and the constant lift of its reduction. -/
theorem abelJacobiClassOfSplitReduction_val {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val =
      let A := abelJacobiMapToPicZero f hx₀ ≫ (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom
      A.app (op T) ⟨x⟩ / A.app (op T) ⟨p ≫ i ≫ x⟩ :=
  (rfl)

/-- The underlying class of a split reduction is the quotient of the two graph-divisor
classes, independently of the reference section used to define the Abel–Jacobi map. -/
theorem abelJacobiClassOfSplitReduction_ι {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroFunctorι f).app (op T)
        (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val =
      (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) x⟩ /
        (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) (p ≫ i ≫ x)⟩ := by
  have h (y : T ⟶ Over.mk f) :
      (relativePicardDegreeZeroFunctorι f).app (op T)
          ((degreeZeroAbel f hx₀).app (op T) ⟨y⟩) =
        (abelJacobiMap f hx₀).app (op T) ⟨y⟩ := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app,
      relativePicardDegreeZeroFunctorι_app_mk]
    exact abelJacobiMapToPicZero_app_apply_val f hx₀ ⟨y⟩
  have graph_eq (y : T ⟶ Over.mk f) :
      (relativePicardDegreeZeroFunctorι f).app (op T)
        ((degreeZeroAbel f hx₀).app (op T) ⟨y⟩) =
      (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) y⟩ /
        (abelMap f).app (op T) ⟨(graphDivisor f).app (op T) (basePoint hx₀ T)⟩ :=
    (h y).trans (abelJacobiMap_app_apply f hx₀ (T := op T) y)
  rw [abelJacobiClassOfSplitReduction_val]
  simp only [map_div, graph_eq, div_div_div_cancel_right]

/-- Over a test scheme with trivial Picard group, the infinitesimal Abel class is the
class of the ideal of the constant graph divided by that of the deformed graph. -/
theorem relativePicardPresheafObjMulEquiv_ι_abelJacobiClassOfSplitReduction {T U : Over S}
    [Subsingleton (LineBundleClass T.left)] (i : U ⟶ T) (p : T ⟶ U)
    (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    let L (y : T ⟶ Over.mk f) :=
      LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
        ((graphDivisor f).app (op T) y).property).isEffectiveCartier.toInvertibleSheaf
    relativePicardPresheafObjMulEquiv f (op T)
        ((relativePicardDegreeZeroFunctorι f).app (op T)
          (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val) =
      L (p ≫ i ≫ x) / L x := by
  have abel_graph (y : T ⟶ Over.mk f) :
      relativePicardPresheafObjMulEquiv f (op T)
          ((abelMap f).app (op T) ⟨(graphDivisor f).app (op T) y⟩) =
        (LineBundleClass.mk
          ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
            ((graphDivisor f).app (op T) y).property).isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
    apply (relativePicardPresheafObjMulEquiv f (op T)).symm.injective
    rw [MulEquiv.symm_apply_apply, map_inv, relativePicardPresheafObjMulEquiv_symm_apply]
    exact abelMap_app_apply f ((graphDivisor f).app (op T) y)
  simp only [abelJacobiClassOfSplitReduction_ι, map_div, abel_graph, inv_div_inv]

/-- The class of a point relative to the constant lift of its reduction maps to the
difference of the corresponding classes in the degree-zero Picard fppf sheaf. -/
theorem abelJacobiClassOfSplitReduction_toFppfSheaf {T U : Over S}
    (i : U ⟶ T) (p : T ⟶ U) (hi : i ≫ p = 𝟙 U) (x : T ⟶ Over.mk f) :
    (relativePicardDegreeZeroToFppfSheaf f).app (op T)
        (relativePicardDegreeZeroAddPresheafAddEquiv f (op T)
          (Additive.ofMul (abelJacobiClassOfSplitReduction f hx₀ i p hi x).val)) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩ -
        (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨p ≫ i ≫ x⟩ := by
  have image_eq (y : T ⟶ Over.mk f) :
      (relativePicardDegreeZeroToFppfSheaf f).app (op T)
          (relativePicardDegreeZeroAddPresheafAddEquiv f (op T)
            (Additive.ofMul ((degreeZeroAbel f hx₀).app (op T) ⟨y⟩))) =
        (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨y⟩ := by
    rw [abelJacobiMapToPicZeroFppf_app_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
      relativePicardDegreeZeroSubfunctorIsoFunctor_hom_app]
  rw [abelJacobiClassOfSplitReduction_val]
  simp only [ofMul_div, map_sub]
  exact congrArg₂ (· - ·) (image_eq x) (image_eq (p ≫ i ≫ x))

end

end TauCeti.AlgebraicGeometry
