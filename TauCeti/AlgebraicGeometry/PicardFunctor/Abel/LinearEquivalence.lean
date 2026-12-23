/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Local

/-!
# Divisors with the same image under the represented Abel morphism

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves, and let `D` and `P`
represent the functors `Divᵈ` and `Picᵈ` of `f`. The Abel morphism `D ⟶ P` sends the point
classifying a divisor `E` to the section of the fppf Picard sheaf defined by the class of `𝒪(E)`.
If `f` preserves global functions after every base change, then the relative Picard presheaf is
separated, so two `T`-valued points of `D` have the same image in `P` only if the line bundles of
their divisors on `X_T` differ by a line bundle from `T`. No section of `f` is assumed.

## Main results

* `TauCeti.AlgebraicGeometry.homEquiv_comp_abelMorphismOfDegree_val`: the Picard section classified
  by the image of a divisor `E` is the class of `𝒪(E)`.
* `TauCeti.AlgebraicGeometry.abelMap_app_eq_of_comp_abelMorphismOfDegree_eq`: two divisors with the
  same image in `P` have the same class in `Pic(X_T) / Pic(T)`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.2.5 and Definition 9.4.6.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {d : ℕ} {D P : Over S}
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
  (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P)

/-- The represented Abel morphism sends the point classifying a divisor `E` to the image of the
class of `𝒪(E)` in the Picard sheaf. -/
theorem homEquiv_comp_abelMorphismOfDegree_val {T : Over S} (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (divisorBundleClass f (rD.homEquiv q).val)) := by
  rw [homEquiv_comp_abelMorphismOfDegree, ← relativePicardToFppfSheafOfMul_app_mk]
  exact (abelMapOfDegreeToPicardDegreeFppf_app_val f (rD.homEquiv q)).trans
    (congrArg _ (abelMap_app_apply f _))

include rP in
/-- If `f` preserves global functions after every base change, then two divisors with the same image
under the represented Abel morphism have the same class in `Pic(X_T) / Pic(T)`, and not only in the
fppf Picard sheaf. No section of `f` is assumed. -/
theorem abelMap_app_eq_of_comp_abelMorphismOfDegree_eq
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop) {T : Over S}
    {a b : T ⟶ D} (h : a ≫ abelMorphismOfDegree f rD rP = b ≫ abelMorphismOfDegree f rD rP) :
    (abelMap f).app (op T) (ULift.up (rD.homEquiv a).val) =
      (abelMap f).app (op T) (ULift.up (rD.homEquiv b).val) := by
  rw [abelMap_app_apply, abelMap_app_apply]
  refine (relativePicardAddPresheafMk_eq_iff f (op T) _ _).mp ?_
  apply relativePicardToFppfSheaf_app_injective_of_bijective_appTop f (T := T)
    (fun r ↦ hΓ (Over.mk (r ≫ T.hom)))
  rw [← homEquiv_comp_abelMorphismOfDegree_val f rD rP,
    ← homEquiv_comp_abelMorphismOfDegree_val f rD rP, h]

end TauCeti.AlgebraicGeometry
