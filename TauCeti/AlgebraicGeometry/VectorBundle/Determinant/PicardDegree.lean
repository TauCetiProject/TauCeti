/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct

/-!
# Picard degree of a vector bundle

For an additive degree map on the Picard group of a scheme, `FiniteLocallyFreeSheaf.picardDegree`
evaluates it on the determinant of a finite locally free sheaf.
`picardDegree_add_of_shortExact` gives additivity for short exact sequences of underlying modules.
`picardDegree_congr` gives invariance under isomorphisms of underlying modules.
`picardDegree_biprod` and `picardDegree_biproduct` compute degrees of binary and finite sums.

On an integral Noetherian scheme with factorial stalks, suppose that the weighted degree of
every principal divisor is zero. Then `picardDegree_eq_weightedDegree` computes the degree
defined by `LineBundleClass.weightedDegree` from any Weil divisor representing the determinant.
Under the hypotheses of `LineBundleClass.primeDivisorClassEquiv`, a boundary point of weight
one makes this degree map the inverse of that equivalence.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  after Proposition II.2.10.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  §5.5.1.
-/

public section

open CategoryTheory Limits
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

/-- A finite free bundle has degree zero. -/
@[simp]
theorem picardDegree_free (I : Type u) [Finite I] :
    picardDegree δ (free X I) = 0 := by
  rw [picardDegree_def, mk_det_free, ofMul_one, map_zero]

open scoped ZeroObject in
/-- The zero bundle has degree zero. -/
@[simp]
theorem picardDegree_zero : picardDegree δ (0 : FiniteLocallyFreeSheaf X) = 0 :=
  picardDegree_eq_zero_of_isZero δ
    ((Scheme.Modules.isFiniteLocallyFree X).ι.map_isZero (isZero_zero _))

/-- Picard degree is additive in short exact sequences of the underlying modules. -/
theorem picardDegree_add_of_shortExact {E F G : FiniteLocallyFreeSheaf X}
    {f : E.obj ⟶ F.obj} {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}
    (h : (ShortComplex.mk f g hz).ShortExact) :
    picardDegree δ F = picardDegree δ E + picardDegree δ G := by
  simp only [picardDegree_def, mk_det_of_shortExact h, ofMul_mul, map_add]

/-- Isomorphic underlying modules give the same Picard degree. -/
theorem picardDegree_congr {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    picardDegree δ E = picardDegree δ F := by
  rw [picardDegree_def, picardDegree_def, mk_det_congr e]

/-- The degree of a finite direct sum is the sum of the degrees. -/
@[simp]
theorem picardDegree_biproduct {J : Type*} [Fintype J] (F : J → FiniteLocallyFreeSheaf X) :
    picardDegree δ (⨁ F) = ∑ j, picardDegree δ (F j) := by
  simp only [picardDegree_def, mk_det_biproduct, ofMul_prod, map_sum]

/-- The degree of a binary direct sum is the sum of the two degrees. -/
@[simp]
theorem picardDegree_biprod (E F : FiniteLocallyFreeSheaf X) :
    picardDegree δ (E ⊞ F) = picardDegree δ E + picardDegree δ F :=
  picardDegree_add_of_shortExact δ
    ((ShortComplex.Splitting.ofHasBinaryBiproduct E F).map
      (Scheme.Modules.isFiniteLocallyFree X).ι).shortExact

/-- On an integral Noetherian scheme with factorial stalks, if the weighted degree of every
principal divisor vanishes, the Picard degree for that weight equals the weighted degree of
any Weil divisor representing the determinant. -/
theorem picardDegree_eq_weightedDegree [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {w : CodimensionOnePoint X → ℤ}
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w)
    (E : FiniteLocallyFreeSheaf X) {D : SchemeWeilDivisor X}
    (hD : weilToLineBundleClassHom X D = Additive.ofMul (mk (det E))) :
    picardDegree (LineBundleClass.weightedDegree w hw) E = WeilDivisor.weightedDegree w D := by
  rw [picardDegree_def, ← hD, weightedDegree_weilToLineBundleClassHom]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
