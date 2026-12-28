/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth.Locus
public import TauCeti.AlgebraicGeometry.MarkedModel.RegularProper

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Regular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing

/-!
# Weierstrass equations with regular projective model

Let `W` be a Weierstrass curve with nonzero discriminant over a Dedekind domain `O`. The projective
model `projModel W ⟶ Spec O` is proper and flat with irreducible fibres, and it is smooth over the
primes not dividing the discriminant. Its fibre over a prime `p` dividing the discriminant has at
most one singular point. If this point is the reduction of a pair `(x, y)` of elements of `O`, then
the total space is regular there as soon as the value `F(x, y)` of the Weierstrass polynomial does
not lie in `p²`. This is the criterion of the first step of Tate's algorithm.

If the discriminant does not lie in `p²`, the singular point is a node with coordinates in the
residue field, so it is the reduction of such a pair, and `F(x, y)` does not lie in `p²`. So a
Weierstrass equation whose discriminant is not divisible by the square of any prime has a regular
projective model.

A Weierstrass equation with regular projective model gives a regular proper model
(`TauCeti.RegularProperModel`) of its generic fibre.

## Main definitions

* `WeierstrassCurve.regularProperModel`: the projective model of a Weierstrass curve over `O`, when
  its local rings are regular, as a regular proper model of the curve over the fraction field.

## Main results

* `WeierstrassCurve.isRegularLocalRing_stalk_tautologicalPoint_of_evalEval_notMem_sq`: regularity at
  a point `(x, y)` of the fibre over `p`, over any regular ring, if `F(x, y)` is not in the square
  of the maximal ideal of the localization at `p`.
* `WeierstrassCurve.isRegularLocalRing_stalk_projModel_of_forall_exists_isSingular`: the projective
  model is regular if every fibre over a prime dividing the discriminant has a singular point
  `(x, y)` with `F(x, y) ∉ p²`.
* `WeierstrassCurve.isRegularLocalRing_stalk_projModel_of_forall_Δ_notMem_sq`: the projective model
  is regular if the discriminant is not divisible by the square of any prime.

## References

* [J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*][silverman1994], IV.9.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, 10.2.
-/

public section

open CategoryTheory AlgebraicGeometry IsDedekindDomain TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section Regular

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- Over a regular base ring, the projective model is regular at every point where it is smooth. -/
theorem isRegularLocalRing_stalk_projModel_of_mem_smoothLocus [IsRegularRing R] {x : W.projModel}
    (hx : x ∈ W.projModelOver.smoothLocus) : IsRegularLocalRing (W.projModel.presheaf.stalk x) :=
  (isRegularLocalRing_stalk_iff_of_isOpenImmersion W.projModelOver.smoothLocus.ι ⟨x, hx⟩).mpr
    (isRegularLocalRing_stalk_of_smooth
      (W.projModelOver.smoothLocus.ι ≫ W.projModelOver) ⟨x, hx⟩)

/-- **Regularity at a point of a fibre.** Let `P` be a point of the affine chart of the projective
model over a regular ring `R` at which the functions `X - x` and `Y - y` vanish, for some
`x, y ∈ R`, and let `p = P ∩ R`. If the value `F(x, y)` of the Weierstrass polynomial does not lie
in the square of the maximal ideal of `R_p`, then the model is regular at `P`. For `p` maximal the
condition is that `F(x, y)` does not lie in `p²`. -/
theorem isRegularLocalRing_stalk_tautologicalPoint_of_evalEval_notMem_sq [IsRegularRing R]
    {P : Ideal W.toAffine.CoordinateRing} [hP : P.IsPrime] {x y : R}
    (hPxy : Affine.CoordinateRing.XYIdeal W.toAffine x (.C y) ≤ P)
    (hxy : algebraMap R (Localization.AtPrime (P.under R)) (W.toAffine.polynomial.evalEval x y) ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime (P.under R)) ^ 2) :
    IsRegularLocalRing (W.projModel.presheaf.stalk (W.tautologicalPoint ⟨P, hP⟩)) :=
  let x : Spec (.of W.toAffine.CoordinateRing) := ⟨P, hP⟩
  (isRegularLocalRing_stalk_iff_of_isOpenImmersion W.tautologicalPoint x).mpr
    ((isRegularLocalRing_stalk_Spec_iff _ x).mpr
      (Affine.CoordinateRing.isRegularLocalRing_atPrime_of_evalEval_notMem_sq hPxy hxy))

variable {W} [IsDedekindDomain R]

/-- **A criterion for regularity of a Weierstrass model.** Let `W` be a Weierstrass curve with
nonzero discriminant over a Dedekind domain. Suppose that for every prime `p` dividing the
discriminant there are `x, y ∈ R` reducing to a singular point of the fibre over `p` such that the
value `F(x, y)` of the Weierstrass polynomial does not lie in `p²`. Then the projective model of `W`
is regular. -/
theorem isRegularLocalRing_stalk_projModel_of_forall_exists_isSingular (hΔ : W.Δ ≠ 0)
    (h : ∀ p : HeightOneSpectrum R, W.Δ ∈ p.asIdeal → ∃ x y : R,
      (W.map (Ideal.Quotient.mk p.asIdeal)).toAffine.IsSingular (Ideal.Quotient.mk _ x)
        (Ideal.Quotient.mk _ y) ∧ W.toAffine.polynomial.evalEval x y ∉ p.asIdeal ^ 2)
    (x : W.projModel) : IsRegularLocalRing (W.projModel.presheaf.stalk x) := by
  by_cases hx : x ∈ W.projModelOver.smoothLocus
  · exact W.isRegularLocalRing_stalk_projModel_of_mem_smoothLocus hx
  obtain ⟨P, rfl, hX, hY⟩ := W.exists_tautologicalPoint_eq_of_notMem_smoothLocus hx
  have := P.isPrime
  have hΔP : W.Δ ∈ P.asIdeal.under R := Affine.CoordinateRing.Δ_mem_under hX hY
  have hP0 : P.asIdeal.under R ≠ ⊥ := fun h0 ↦ hΔ (by simpa [h0] using hΔP)
  obtain ⟨a, b, hs, hab⟩ := h ⟨P.asIdeal.under R, inferInstance, hP0⟩ hΔP
  refine W.isRegularLocalRing_stalk_tautologicalPoint_of_evalEval_notMem_sq
    (Affine.CoordinateRing.XYIdeal_le_of_isSingular P.isPrime.isRadical hX hY hs) ?_
  have : (P.asIdeal.under R).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  rwa [← Ideal.mem_comap, ← Ideal.under_def,
    IsLocalization.AtPrime.under_maximalIdeal_pow (P.asIdeal.under R)]

/-- **A Weierstrass equation with squarefree discriminant has a regular model.** Let `W` be a
Weierstrass curve with nonzero discriminant over a Dedekind domain. If the discriminant is not
divisible by the square of any prime, then the projective model of `W` is regular. The residue
fields need not be perfect. -/
theorem isRegularLocalRing_stalk_projModel_of_forall_Δ_notMem_sq (hΔ : W.Δ ≠ 0)
    (h : ∀ p : HeightOneSpectrum R, W.Δ ∉ p.asIdeal ^ 2) (x : W.projModel) :
    IsRegularLocalRing (W.projModel.presheaf.stalk x) := by
  refine isRegularLocalRing_stalk_projModel_of_forall_exists_isSingular hΔ (fun p hpΔ ↦ ?_) x
  obtain ⟨a, b, hab⟩ := Affine.exists_isSingular_of_Δ_notMem_sq (W := W.toAffine) hpΔ (h p)
  exact ⟨a, b, hab, Affine.evalEval_notMem_sq_of_Δ_notMem_sq hab (h p)⟩

end Regular

section Model

variable {O : Type u} [CommRing O] (W : WeierstrassCurve O) (F : Type u) [Field F] [Algebra O F]
  [∀ x : W.projModel, IsRegularLocalRing (W.projModel.presheaf.stalk x)]

/-- **The regular proper model given by a Weierstrass equation.** If the projective model of a
Weierstrass curve `W` over `O` is regular, it is a regular proper model of the projective model of
the base change of `W` to `F`. -/
-- The body is exposed so that the total space is `W.projModel` by definition.
@[expose] noncomputable def regularProperModel :
    RegularProperModel O F (W.map (algebraMap O F)).projModel
      ((W.map (algebraMap O F)).projModel ↘ Spec (.of F)) :=
  .ofIsPullback W.projModelOver (W.isPullback_projModelBaseChange (algebraMap O F))

@[simp]
theorem regularProperModel_X : (W.regularProperModel F).X = W.projModel :=
  (rfl)

@[simp]
theorem regularProperModel_toBase : (W.regularProperModel F).toBase = W.projModelOver :=
  (rfl)

/-- The inclusion of the generic fibre in the regular proper model of a Weierstrass equation is the
base change morphism of projective models. -/
@[simp]
theorem genericFibreInclusion_regularProperModel :
    (W.regularProperModel F).genericFibreInclusion = W.projModelBaseChange (algebraMap O F) :=
  RegularProperModel.genericFibreInclusion_ofIsPullback ..

/-- Every fibre of the regular proper model of a Weierstrass equation is irreducible. -/
instance irreducibleSpace_fiber_regularProperModel (s : Spec (.of O)) :
    IrreducibleSpace ((W.regularProperModel F).toBase.fiber s) :=
  inferInstanceAs (IrreducibleSpace (W.projModelOver.fiber s))

end Model

end WeierstrassCurve
