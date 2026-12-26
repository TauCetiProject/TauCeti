/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Restriction
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Infinitesimal
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import Mathlib.RingTheory.DualNumber

/-!
# Infinitesimal points of the degree-zero Picard sheaf

For a smooth proper geometrically connected curve with a rational point, the kernel of
restriction of the degree-zero Picard sheaf from the dual numbers to the field is
first cohomology of the additive structure sheaf. The equivalence uses the infinitesimal
frame class of line bundles on the thickened scheme.

## References

S. L. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
Explained*, Theorem 5.11 (arXiv:math/0504020).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite
open TrivSqZeroExt DualNumber

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

local instance : Subsingleton (LineBundleClass (tangentTest k k).left) :=
  inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of k[ε]))))

/-- The kernel of reduction of dual-number points of the degree-zero Picard sheaf of a
pointed smooth proper geometrically connected curve identifies with `H¹(X, 𝒪_X)`. -/
def relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _) :
    ((relativePicardDegreeZeroFppfSheaf f).obj.map (tangentTestReduction k k).op).hom.ker ≃+
      (X.additiveStructureSheaf).H 1 := by
  letI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let h := hasTrivialRigidifiedAutomorphisms_of_universallyClosed f x₀ hx₀
  exact (relativePicardDegreeZeroFppfRestrictionKerAddEquiv f (tangentTestReduction k k)).trans
    (relativePicardFppfDualNumberRestrictionKerAddEquiv f x₀ hx₀ h)

/-- A degree-zero tangent class represented by `q` maps to its infinitesimal frame class. -/
theorem relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv_apply_of_represented
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)
    (a : ((relativePicardDegreeZeroFppfSheaf f).obj.map (tangentTestReduction k k).op).hom.ker)
    (q : LineBundleClass (pullback (tangentTest k k).hom f))
    (hq : (relativePicardToFppfSheaf f).app (op (tangentTest k k))
        (relativePicardAddPresheafMk f (op (tangentTest k k)) q) =
      (relativePicardDegreeZeroFppfSheafι f).hom.app (op (tangentTest k k)) a.val) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    letI : (pullback (tangentTest k k).hom f).Over (Spec (.of k[ε])) :=
      ⟨pullback.fst (tangentTest k k).hom f⟩
    relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv f x₀ hx₀ a =
      (LineBundleClass.infinitesimalH1 (R := k) (X := X)
        (Y := pullback (tangentTest k k).hom f) (isPullback_tangentTest f) q).toAdd := by
  unfold relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv
  refine relativePicardFppfDualNumberRestrictionKerAddEquiv_apply_of_represented f x₀ hx₀ _ _ q ?_
  exact hq.trans (relativePicardDegreeZeroFppfRestrictionKerAddEquiv_apply_val f
    (tangentTestReduction k k) a).symm

namespace relativePicardDegreeZeroFppfSheafι

/-- The degree-zero comparison recovers the Picard section represented by the inverse image
under the line-bundle kernel equivalence. -/
@[simp↓]
theorem hom_app_relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv_symm_apply_val
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 _)
    (c : (X.additiveStructureSheaf).H 1) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op (tangentTest k k))
      ((relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv f x₀ hx₀).symm c).val =
        (relativePicardToFppfSheaf f).app (op (tangentTest k k))
          (relativePicardAddPresheafMk f (op (tangentTest k k))
            ((lineBundleClassDualNumberRestrictionKerAddEquiv f).symm c).val.toMul) := by
  rw [relativePicardDegreeZeroFppfDualNumberRestrictionKerAddEquiv, AddEquiv.symm_trans_apply,
    hom_app_relativePicardDegreeZeroFppfRestrictionKerAddEquiv_symm_apply_val]
  exact relativePicardFppfDualNumberRestrictionKerAddEquiv_symm_apply_val f x₀ hx₀ _ c

end relativePicardDegreeZeroFppfSheafι

end TauCeti.AlgebraicGeometry
