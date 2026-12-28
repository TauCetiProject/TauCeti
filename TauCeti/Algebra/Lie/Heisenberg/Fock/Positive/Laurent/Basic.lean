/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The positive oscillator factor in the inverse Laurent variable

Evaluate the positive exponential polynomial at the inverse monomial, on every Fock state.
-/

public section
noncomputable section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Interpret the full annihilation polynomial at the inverse Laurent variable. -/
def positiveExponentialLaurent (B : LinearMap.BilinForm R H) (h : H) :
    HeisenbergFockSpace R H →ₐ[R] HahnSeries ℤ (HeisenbergFockSpace R H) :=
  (LaurentPolynomial.toLaurentSeriesAlgHom R).comp
    ((LaurentPolynomial.invert.restrictScalars R).toAlgHom.comp
      ((Polynomial.toLaurentAlg.restrictScalars R).comp (positiveExponential B h)))

/-- The full positive Laurent factor evaluates its polynomial at the inverse monomial. -/
theorem positiveExponentialLaurent_apply (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    positiveExponentialLaurent B h p =
      (positiveExponential B h p).eval₂ HahnSeries.C (HahnSeries.single (-1) 1) := by
  simpa only [positiveExponentialLaurent, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.restrictScalars_apply, AlgHom.restrictScalars_apply, Polynomial.toLaurentAlg_apply,
    LaurentPolynomial.coe_toLaurentSeriesAlgHom] using
      LaurentPolynomial.toLaurentSeries_invert_toLaurent (positiveExponential B h p)

/-- Zero Heisenberg parameter leaves the annihilation factor as a constant Laurent series. -/
@[simp]
theorem positiveExponentialLaurent_zero (B : LinearMap.BilinForm R H)
    (p : HeisenbergFockSpace R H) :
    positiveExponentialLaurent B 0 p = HahnSeries.C p := by
  simp [positiveExponentialLaurent_apply]

/-- Every Laurent coefficient is the corresponding inverse-variable polynomial coefficient. -/
theorem positiveExponentialLaurent_coeff (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    (positiveExponentialLaurent B h p).coeff n =
      if n ≤ 0 then (positiveExponential B h p).coeff (-n).toNat else 0 := by
  rw [positiveExponentialLaurent_apply, ← LaurentPolynomial.toLaurentSeries_invert_toLaurent,
    LaurentPolynomial.coeff_toLaurentSeries, LaurentPolynomial.invert_apply]
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn]
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr hn)] using
      LaurentPolynomial.coeff_toLaurent_natCast (positiveExponential B h p) (-n).toNat
  · rw [ite_eq_right hn, LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg _ (by omega)]

/-- At exponent `-m`, the Laurent coefficient is the polynomial coefficient of degree `m`. -/
@[simp]
theorem positiveExponentialLaurent_coeff_neg_natCast (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (m : ℕ) :
    (positiveExponentialLaurent B h p).coeff (-(m : ℤ)) =
      (positiveExponential B h p).coeff m := by
  simp [positiveExponentialLaurent_coeff]

/-- Every state has a finite interval of possibly nonzero Laurent coefficients. -/
theorem exists_coeff_positiveExponentialLaurent_eq_zero (B : LinearMap.BilinForm R H)
    (h : H) (p : HeisenbergFockSpace R H) :
    ∃ N : ℕ, ∀ n : ℤ, n < -(N : ℤ) ∨ 0 < n →
      (positiveExponentialLaurent B h p).coeff n = 0 := by
  refine ⟨(positiveExponential B h p).natDegree, fun n hn ↦ ?_⟩
  rw [positiveExponentialLaurent_coeff]
  by_cases h0 : n ≤ 0
  · rw [ite_eq_left h0]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  · exact ite_eq_right h0

/-- The canonical contraction polynomial becomes a finite sum of inverse Laurent monomials. -/
theorem positiveExponentialContraction_eval_inverse (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) :
    (positiveExponentialContraction B h v).eval₂ HahnSeries.C (HahnSeries.single (-1) 1) =
      v.sum (fun j k ↦
        HahnSeries.single (-((j + 1 : ℕ) : ℤ))
          (algebraMap R (HeisenbergFockSpace R H) (B h k))) := by
  classical
  rw [positiveExponentialContraction_apply]
  simp [
    Finsupp.sum, eval₂_finsetSum, HahnSeries.C_apply, HahnSeries.single_pow,
    HahnSeries.single_mul_single]

/-- The generator commutator is the inverse-variable Laurent contraction times the
positive Laurent factor applied to the state. -/
theorem positiveExponentialLaurent_creation (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) (p : HeisenbergFockSpace R H) :
    HahnSeries.C (ι R (ℕ →₀ H) v) * positiveExponentialLaurent B h p -
        positiveExponentialLaurent B h (ι R (ℕ →₀ H) v * p) =
      (positiveExponentialContraction B h v).eval₂ HahnSeries.C
          (HahnSeries.single (-1) 1) * positiveExponentialLaurent B h p := by
  have he := congrArg
    (fun f : Polynomial (HeisenbergFockSpace R H) ↦
      f.eval₂ HahnSeries.C (HahnSeries.single (-1) 1))
    (positiveExponential_creation B h v p)
  simpa only [eval₂_sub, eval₂_mul, eval₂_C, ← positiveExponentialLaurent_apply] using he

end TauCeti.HeisenbergFockSpace
