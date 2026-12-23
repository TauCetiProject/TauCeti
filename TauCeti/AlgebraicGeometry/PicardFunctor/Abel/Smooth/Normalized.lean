/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.Birational
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.HighDegree
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Smoothness and birationality of the normalized Abel–Jacobi maps

For a pointed curve over a field, an object `J` representing the degree-zero part of the Picard
functor also represents the degree-`d` part, and under this identification the normalized
Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)` from `Divᵈ` to `J` is the Abel morphism `E ↦ 𝒪(E)`
(`TauCeti.AlgebraicGeometry.exists_representableBy_abelMorphismOfDegree_eq`). The smoothness and
birationality theorems for the Abel morphism therefore hold for the normalized Abel–Jacobi morphism
to the Jacobian.

## Main results

* `TauCeti.AlgebraicGeometry.smooth_abelJacobiMorphismOfDegree_left_of_field`: for a pointed curve
  of genus `g` over a field, the normalized map is smooth for `d ≥ 2g - 1`.
* `TauCeti.AlgebraicGeometry.isModification_abelJacobiMorphismOfDegree_genus`: it is a
  modification for `d = g`.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Section 5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {x₀ : Spec (.of k) ⟶ C}
  (hx₀ : x₀ ≫ (C ↘ Spec (.of k)) = 𝟙 _) {d : ℕ} {D J : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy
    D)
  (hPic : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

/-- For a pointed smooth proper geometrically connected curve of genus `g` over a field and
`d > 2g - 2`, equivalently `d ≥ 2g - 1`, the normalized Abel–Jacobi map `E ↦ 𝒪(E - d • x₀)` from
effective divisors of degree `d` to the Jacobian is smooth. -/
theorem smooth_abelJacobiMorphismOfDegree_left_of_field
    (hd : 2 * (C.genus k : ℤ) - 2 < d) :
    Smooth (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ hPic rD).left := by
  obtain ⟨rP, h⟩ := exists_representableBy_abelMorphismOfDegree_eq _ hx₀ d hPic
  rw [← h rD]
  exact smooth_abelMorphismOfDegree_left_of_field k rD rP hd

variable {k} in
/-- For a pointed smooth proper geometrically connected curve of genus `g` over a field, with
Jacobian `J`, the normalized Abel–Jacobi map `E ↦ 𝒪(E - g • x₀)` from effective divisors of
degree `g` to `J` is a modification: proper, and an isomorphism over a dense open of `J` with
dense preimage. -/
theorem isModification_abelJacobiMorphismOfDegree_genus (hd : C.genus k = d) :
    IsModification (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ hPic rD).left := by
  obtain ⟨rP, h⟩ := exists_representableBy_abelMorphismOfDegree_eq _ hx₀ d hPic
  let := CommGrpObj.ofRepresentableBy J _ hPic.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  rw [← h rD]
  exact isModification_abelMorphismOfDegree_genus rD rP hd

end TauCeti.AlgebraicGeometry
