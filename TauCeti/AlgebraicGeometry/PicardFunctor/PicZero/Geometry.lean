/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Sum
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Surjective
import TauCeti.AlgebraicGeometry.Limits.FiberPower

/-!
# Universally closed and geometrically irreducible degree-zero Picard schemes

The ordered power of a pointed smooth proper geometrically connected curve covers its
degree-zero Picard scheme in every degree at least the genus. The map is the composite of
the ordered cover of effective divisors and the normalized Abel–Jacobi morphism. Universal
closedness and geometric irreducibility descend along this surjection. With separatedness
and local finite type, the degree-zero Picard scheme is proper.

## References

* The Stacks Project, *Picard schemes of curves*, Tag 0BA0.
-/

public section

open CategoryTheory Limits MonoidalCategory
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
  {D : ℕ → Over S}
  (rD : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (D n))
  {J : Over S}
  (rJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
  (d : ℕ)
  (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
    letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
    finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) ≤ d)

include rD hd in
private theorem surjective_tensorPow_comp_orderedAbelJacobi :
    Surjective (Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d).left := by
  rw [lift_π_comp_orderedAbelJacobi f hx₀ rJ rD d, Over.comp_left]
  have : Surjective (abelJacobiMorphismOfDegree f hx₀ rJ (rD d)).left :=
    abelJacobiMorphismOfDegree_surjective f (rD d) hx₀ rJ hd
  infer_instance

include rD hd in
/-- The ordered Abel–Jacobi morphism is surjective when the degree is at least the genus
on every geometric fibre. -/
theorem orderedAbelJacobi_surjective : Surjective (orderedAbelJacobi f hx₀ rJ d).left := by
  have := surjective_tensorPow_comp_orderedAbelJacobi f hx₀ rD rJ d hd
  exact Surjective.of_comp (Pi.lift (tensorPow.π (Over.mk f) d)).left _

include hx₀ rD rJ hd in
/-- The degree-zero Picard scheme is universally closed under the geometric genus bound. -/
theorem universallyClosed_picZero_of_representableBy : UniversallyClosed J.hom := by
  let a := Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d
  have : Surjective a.left := surjective_tensorPow_comp_orderedAbelJacobi f hx₀ rD rJ d hd
  have : IsProper (tensorPow (Over.mk f) d).hom :=
    @isProper_tensorPow_hom S (Over.mk f) ‹IsProper f› d
  have : UniversallyClosed (a.left ≫ J.hom) := by rw [Over.w]; infer_instance
  exact UniversallyClosed.of_comp_surjective a.left J.hom

include hx₀ rD rJ hd in
/-- The degree-zero Picard scheme has geometrically irreducible fibres under the geometric
genus bound. -/
theorem geometricallyIrreducible_picZero_of_representableBy : GeometricallyIrreducible J.hom := by
  let a := Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ rJ d
  have : Surjective a.left := surjective_tensorPow_comp_orderedAbelJacobi f hx₀ rD rJ d hd
  have := SmoothOfRelativeDimension.smooth 1 f
  have hf : GeometricallyIntegral (Over.mk f).hom := Smooth.geometricallyIntegral f
  have : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  have := geometricallyIntegral_tensorPow_hom (X := Over.mk f) d
  have : GeometricallyIrreducible (a.left ≫ J.hom) := by rw [Over.w]; infer_instance
  exact GeometricallyIrreducible.of_comp_of_surjective a.left J.hom

include hx₀ rD rJ hd in
/-- A separated, locally finite type degree-zero Picard scheme is proper under the geometric
genus bound. -/
theorem isProper_picZero_of_representableBy [IsSeparated J.hom] [LocallyOfFiniteType J.hom] :
    IsProper J.hom := by
  have := universallyClosed_picZero_of_representableBy f hx₀ rD rJ d hd
  exact ⟨⟩

end

end TauCeti.AlgebraicGeometry
