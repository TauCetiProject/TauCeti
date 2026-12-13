/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineLine
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.OpenChart
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

/-!
# Coefficient charts for divisors on the projective line

Over an affine base, a degree-`n` relative effective Cartier divisor supported in a
standard affine chart of the projective line is given by a unique monic equation in
that chart.

## References

* The Stacks Project, *Hilbert scheme of points*, Tag 0B9A.
-/

public section

open CategoryTheory AlgebraicGeometry _root_.Polynomial TauCeti.Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

/-- The lower coefficients of a monic polynomial of degree `n` parameterize the finite relative
effective Cartier divisors of rank `n` supported in the indicated standard chart. -/
noncomputable def coeffEquivDivisorInChart (i : Fin 2) (n : ℕ) :
    (Fin n → R) ≃ {D : (projectiveLine R).IdealSheafData //
      D.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)) ∧
      IsFinite (D.subschemeι ≫ (projectiveLine R ↘ Spec (.of R))) ∧
      (D.subschemeι ≫ (projectiveLine R ↘ Spec (.of R))).finrank = (fun _ ↦ n) ∧
      (D.support : Set (projectiveLine R)) ⊆ Set.range (polynomialChartι R i)} :=
  (TauCeti.Polynomial.coeffEquivAffineLineDivisor R n).trans (by
    refine (Equiv.subtypeEquivRight fun I ↦ ?_).trans
      (finiteRelativeEffectiveCartierOpenChartEquiv
        (polynomialChartι R i) (projectiveLine R ↘ Spec (.of R)) (fun _ ↦ n))
    rw [polynomialChartι_over])

/-- The coefficient chart extends the zero divisor of the monic equation into the projective
line. -/
lemma coeffEquivDivisorInChart_apply (i : Fin 2) (n : ℕ) (c : Fin n → R) :
    (coeffEquivDivisorInChart R i n c).val =
      (monicOfCoeff c).zeroIdealSheaf.map (polynomialChartι R i) := by
  rw [coeffEquivDivisorInChart, Equiv.trans_apply, Equiv.trans_apply,
    finiteRelativeEffectiveCartierOpenChartEquiv_apply]
  exact congrArg (·.map (polynomialChartι R i)) (coeffEquivAffineLineDivisor_apply R n c)

/-- The inverse coefficient chart recovers the lower coefficients of a monic equation
whose zero subscheme extends to the given divisor. -/
lemma coeffEquivDivisorInChart_symm_apply (i : Fin 2) (n : ℕ)
    (D : {D : (projectiveLine R).IdealSheafData //
      D.IsRelativeEffectiveCartier (projectiveLine R ↘ Spec (.of R)) ∧
      IsFinite (D.subschemeι ≫ (projectiveLine R ↘ Spec (.of R))) ∧
      (D.subschemeι ≫ (projectiveLine R ↘ Spec (.of R))).finrank = (fun _ ↦ n) ∧
      (D.support : Set (projectiveLine R)) ⊆ Set.range (polynomialChartι R i)})
    {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hpD : p.zeroIdealSheaf.map (polynomialChartι R i) = D.val) :
    (coeffEquivDivisorInChart R i n).symm D = fun k : Fin n ↦ p.coeff k := by
  nontriviality R
  apply (coeffEquivDivisorInChart R i n).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, coeffEquivDivisorInChart_apply, monicOfCoeff_coeff hp hdeg, hpD]

/-- The chart of divisors supported in a standard open of the projective line commutes with
arbitrary change of the coefficient ring. -/
lemma comap_coeffEquivDivisorInChart {A : Type u} [CommRing A] [Algebra R A]
    (i : Fin 2) (n : ℕ) (c : Fin n → R) :
    (coeffEquivDivisorInChart R i n c).val.comap (baseChangeProjection R A) =
      (coeffEquivDivisorInChart A i n (fun k ↦ algebraMap R A (c k))).val := by
  rw [coeffEquivDivisorInChart_apply, coeffEquivDivisorInChart_apply]
  let D := (monicOfCoeff c).zeroIdealSheaf
  have hfinite : IsFinite (D.subschemeι ≫ polynomialChartι R i ≫
      (projectiveLine R ↘ Spec (.of R))) := by
    rw [polynomialChartι_over]
    exact (monic_monicOfCoeff c).isFinite_zeroIdealSheaf
  have := D.isClosedImmersion_subschemeι_comp_of_universallyClosed (polynomialChartι R i)
    (projectiveLine R ↘ Spec (.of R))
  rw [D.comap_map_of_isPullback_of_isClosedImmersion_comp (polynomialChartι R i)
    (isPullback_polynomialChartι_baseChangeProjection R A i), zeroIdealSheaf_map,
    map_monicOfCoeff]

end TauCeti.AlgebraicGeometry.projectiveLine
