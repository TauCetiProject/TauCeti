/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.HighDegree

/-!
# Smoothness of the normalized Abel–Jacobi maps

For a family of curves with a section `x₀`, an object `J` representing the degree-zero part of the
Picard functor also represents the degree-`d` part, and under this identification the normalized
Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)` from `Divᵈ` to `J` is the Abel morphism `E ↦ 𝒪(E)`
(`TauCeti.AlgebraicGeometry.abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint`).
The smoothness theorem for the Abel morphism in large degree therefore holds for the normalized
Abel–Jacobi morphism to `J`, for instance to the Jacobian of a pointed curve over a field.

## Main results

* `TauCeti.AlgebraicGeometry.smooth_abelJacobiMorphismOfDegree_left`: for a family of curves with a
  section over a locally Noetherian base, the normalized map is smooth for `d ≥ 2g - 1`, where `g`
  is the genus of every geometric fibre.
* `TauCeti.AlgebraicGeometry.smooth_abelJacobiMorphismOfDegree_left_of_field`: for a pointed curve
  of genus `g` over a field, the normalized map is smooth for `d ≥ 2g - 1`.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Section 5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

section Family

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] [IsLocallyNoetherian S] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) {d : ℕ}
  {D J : Over S} [LocallyOfFiniteType D.hom]
  (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- **The normalized Abel–Jacobi map is smooth in large degree.** Let `f : X ⟶ S` be a smooth proper
family of geometrically connected curves with a section `x₀` over a locally Noetherian base,
preserving global functions after every base change, let `D` be locally of finite type over `S` and
represent `Divᵈ`, and let `J` represent the degree-zero part of the Picard functor. If `d > 2g - 2`,
equivalently `d ≥ 2g - 1`, for the genus `g` of every geometric fibre, then the map
`E ↦ 𝒪(E - d • x₀)` from `Divᵈ` to `J` is smooth. -/
theorem smooth_abelJacobiMorphismOfDegree_left
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      2 * (finrank K (Cohomology (InvertibleSheaf.trivial (pullback g f)).obj 1) : ℤ) - 2 < d) :
    Smooth (abelJacobiMorphismOfDegree f hx₀ hPic rD).left := by
  rw [← abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint]
  exact smooth_abelMorphismOfDegree_left f rD _ hΓ hd

end Family

section Field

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
  rw [← abelMorphismOfDegree_relativePicardDegreeRepresentableByOfBasePoint]
  exact smooth_abelMorphismOfDegree_left_of_field k rD _ hd

end Field

end TauCeti.AlgebraicGeometry
