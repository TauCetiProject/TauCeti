/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.BoundarySequence
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct

/-!
# Picard degree of a vector bundle

For an additive degree map on the Picard group of a scheme, `FiniteLocallyFreeSheaf.picardDegree`
evaluates it on the determinant of a finite locally free sheaf.
`picardDegree_add_of_shortExact` gives additivity for short exact sequences of underlying modules.

Under the hypotheses of `LineBundleClass.primeDivisorClassEquiv`, if the boundary point has
weight one and principal divisors have weighted degree zero, `picardDegree_eq_weightedDegree`
computes this degree from any Weil divisor representing the determinant.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  after Proposition II.2.10.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  §5.5.1.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open LineBundleClass Scheme.CartierDivisor

noncomputable section

variable {X : Scheme.{u}} (δ : Additive (LineBundleClass X) →+ ℤ)

/-- The degree of the determinant with respect to the Picard group homomorphism `δ`. -/
def picardDegree (E : FiniteLocallyFreeSheaf X) : ℤ :=
  δ (Additive.ofMul (mk (det E)))

/-- Picard degree evaluates the chosen homomorphism on the determinant class. -/
theorem picardDegree_def (E : FiniteLocallyFreeSheaf X) :
    picardDegree δ E = δ (Additive.ofMul (mk (det E))) := (rfl)

/-- The Picard degree agrees with the given degree map on line bundles. -/
@[simp]
theorem picardDegree_toFiniteLocallyFree (L : InvertibleSheaf X) :
    picardDegree δ ((InvertibleSheaf.toFiniteLocallyFree X).obj L) =
      δ (Additive.ofMul (mk L)) := by
  rw [picardDegree_def, mk_det_toFiniteLocallyFree]

/-- A bundle with zero underlying module has degree zero. -/
theorem picardDegree_eq_zero_of_isZero {E : FiniteLocallyFreeSheaf X} (hE : IsZero E.obj) :
    picardDegree δ E = 0 := by
  rw [picardDegree_def, mk_det_eq_one_of_isZero hE, ofMul_one, map_zero]

/-- Picard degree is additive in short exact sequences of the underlying modules. -/
theorem picardDegree_add_of_shortExact {E F G : FiniteLocallyFreeSheaf X}
    {f : E.obj ⟶ F.obj} {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}
    (h : (ShortComplex.mk f g hz).ShortExact) :
    picardDegree δ F = picardDegree δ E + picardDegree δ G := by
  simp only [picardDegree_def, mk_det_of_shortExact h, ofMul_mul, map_add]

/-- Suppose a nonempty open with trivial Picard group misses one prime divisor and all its
units extend globally. On an integral Noetherian scheme with factorial stalks, if the missing
point has weight one and principal divisors have weighted degree zero, the degree normalized
by that point is the weighted degree of any divisor representing the determinant. -/
theorem picardDegree_eq_weightedDegree [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {U : X.Opens} [Nonempty U] [Subsingleton (LineBundleClass U.toScheme)]
    (hunits : Function.Surjective (Units.map
      ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom : Γ(X, ⊤) →* Γ(X, U))))
    (η : CodimensionOnePoint X)
    (hη : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x = η)
    {w : CodimensionOnePoint X → ℤ}
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w) (hηw : w η = 1)
    (E : FiniteLocallyFreeSheaf X) {D : SchemeWeilDivisor X}
    (hD : weilToLineBundleClassHom X D = Additive.ofMul (mk (det E))) :
    picardDegree (primeDivisorClassEquiv hunits η hη).symm.toAddMonoidHom E =
      WeilDivisor.weightedDegree w D := by
  rw [picardDegree_def, ← hD, AddEquiv.coe_toAddMonoidHom,
    primeDivisorClassEquiv_symm_weilToLineBundleClassHom hunits η hη hw hηw]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
