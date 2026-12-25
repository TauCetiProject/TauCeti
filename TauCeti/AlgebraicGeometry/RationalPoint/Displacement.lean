/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Displacement
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic

/-!
# Rational-point displacement detects the identity

On a smooth proper integral curve of genus at least two over an algebraically closed field,
an automorphism is the identity if the quotient of the ideal line-bundle classes of its image
and source is independent of the rational point. This expresses the divisor-class displacement
criterion using sections of the structure morphism, the points used by the Picard functor.

The ideal sheaf at a point represents its negative divisor. Thus constancy of the quotient of
ideal classes is equivalent to constancy of the opposite displacement divisor class. The
existing divisor criterion then applies in every characteristic. Genus one is excluded because
translations have constant displacement.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, proof of the Theorem, p. 4.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open TauCeti TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X]
  [∀ P : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (P : X))]
  [IsSeparated (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- The divisor class of the difference of two rational points is the quotient of their
graph ideal classes in the opposite order, transported from the fibre product to the curve. -/
theorem toLineBundleClass_pointDifference_eq_pullback_graphDivisorIdealClass_div
    (hX : ∀ z : X, coheight z ≤ 1)
    (x y : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk (X ↘ Spec (.of k)))
    (P Q : CodimensionOnePoint X)
    (hP : (P : X) = x.left (IsLocalRing.closedPoint k))
    (hQ : (Q : X) = y.left (IsLocalRing.closedPoint k)) :
    toLineBundleClass hX (WeilDivisor.pointDifference P Q) =
      LineBundleClass.pullback
        (CategoryTheory.inv (CategoryTheory.Limits.pullback.snd (𝟙 (Spec (.of k)))
          (X ↘ Spec (.of k))))
        (graphDivisorIdealClass (X ↘ Spec (.of k)) y /
          graphDivisorIdealClass (X ↘ Spec (.of k)) x) := by
  have hx : x.left ≫ (X ↘ Spec (.of k)) = 𝟙 _ := Over.w x
  have hy : y.left ≫ (X ↘ Spec (.of k)) = 𝟙 _ := Over.w y
  have : IsClosedImmersion x.left := Scheme.Hom.isClosedImmersion_of_comp_eq_id x.left hx
  have : IsClosedImmersion y.left := Scheme.Hom.isClosedImmersion_of_comp_eq_id y.left hy
  rw [LineBundleClass.pullback_div, pullback_graphDivisorIdealClass_of_base,
    pullback_graphDivisorIdealClass_of_base,
    ← Scheme.Hom.toLineBundleClass_neg_ofPoint_eq_mk (X := X) x.left hP hX _,
    ← Scheme.Hom.toLineBundleClass_neg_ofPoint_eq_mk (X := X) y.left hQ hX _]
  have hneg (D : SchemeWeilDivisor X) :
      toLineBundleClass hX (-D) = (toLineBundleClass hX D)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← toLineBundleClass_add, neg_add_cancel, toLineBundleClass_zero]
  simp only [WeilDivisor.pointDifference, sub_eq_add_neg, toLineBundleClass_add,
    hneg, div_eq_mul_inv, inv_inv, mul_comm]

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor

namespace CategoryTheory.Iso

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- An automorphism of a smooth proper integral curve of genus at least two over an
algebraically closed field is the identity if its graph-divisor displacement class is
independent of the rational point. No representability of the Picard functor is assumed. -/
theorem hom_eq_id_of_forall_graphDivisorIdealClass_div_eq
    (σ : Over.mk (X ↘ Spec (.of k)) ≅ Over.mk (X ↘ Spec (.of k)))
    (hg : 2 ≤ TauCeti.genus k X.functionField)
    (x₀ : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk (X ↘ Spec (.of k)))
    (h : ∀ x : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk (X ↘ Spec (.of k)),
      graphDivisorIdealClass (X ↘ Spec (.of k)) (x ≫ σ.hom) /
          graphDivisorIdealClass (X ↘ Spec (.of k)) x =
        graphDivisorIdealClass (X ↘ Spec (.of k)) (x₀ ≫ σ.hom) /
          graphDivisorIdealClass (X ↘ Spec (.of k)) x₀) :
    σ.hom = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [Over.id_left]
  let e : X ≅ X := (Over.forget (Spec (.of k))).mapIso σ
  have : e.hom.IsOver (Spec (.of k)) := ⟨Over.w σ.hom⟩
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have := Scheme.IsCurveOver.isNoetherian (k := k) (X := X)
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  have hX : ∀ z : X, coheight z ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  have : Fact (∀ z : X, coheight z ≤ 1) := ⟨hX⟩
  let P₀ : CodimensionOnePoint X := ⟨_, coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (X ↘ Spec (.of k)) (isClosed_singleton_of_section (Over.w x₀))⟩
  have hcompare (x : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk (X ↘ Spec (.of k)))
      (Q : CodimensionOnePoint X) (hQ : (Q : X) = x.left (IsLocalRing.closedPoint k)) :=
    SchemeWeilDivisor.toLineBundleClass_pointDifference_eq_pullback_graphDivisorIdealClass_div
      hX (x ≫ σ.hom) x (CodimensionOnePoint.isoCongr e Q) Q
      ((CodimensionOnePoint.coe_isoCongr_apply e Q).trans
        ((congrArg e.hom hQ).trans
          (Scheme.Hom.comp_apply x.left e.hom (IsLocalRing.closedPoint k)).symm)) hQ
  apply e.hom_eq_id_of_forall_toLineBundleClass_pointDifference_eq_of_isAlgClosed hg P₀
  intro P
  obtain ⟨s, hs, hsp⟩ := exists_section_of_residueDegree_eq_one
    ((X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed
      (TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX P.property))
  let x : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk (X ↘ Spec (.of k)) := Over.homMk s hs
  rw [hcompare x P hsp.symm, hcompare x₀ P₀ rfl]
  apply congrArg (LineBundleClass.pullback _)
  simpa only [inv_div] using congrArg Inv.inv (h x)

end CategoryTheory.Iso
