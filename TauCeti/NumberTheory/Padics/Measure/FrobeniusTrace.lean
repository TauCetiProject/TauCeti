/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.PowerSeries.Frobenius.Psi
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Frobenius trace and bounded averaging

On integral `p`-adic power series, the algebra trace for Frobenius substitution is
`p` times `TauCeti.psiSeries`, the averaging operator transported from measures by the
Amice transform. In particular the zeroth coordinate in `PowerSeries.frobeniusBasis`
recovers bounded averaging without inverting `p`. Both operators take values in the base
power series ring, before applying Frobenius substitution. For every homomorphism
`ι : ℤ_[p] →+* R` into a p-adically complete commutative ring on which p acts regularly,
`PowerSeries.map_psiSeries` identifies the image of `psiSeries p f` under coefficient
extension with `frobeniusPsi` of the extended series.

The comparison on polynomials uses the powers of `1 + X`. Continuity for the coefficient
topology then gives the identity on all series. Since the trace is linear over Frobenius
substitution, so is `TauCeti.psiSeries`: this is the projection formula
`TauCeti.psiSeries_phi_mul`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.5, equation (3-9), and the discussion following Lemma 10.8.
-/

public section

open TauCeti PowerSeries
open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

local notation "τ" => @Algebra.trace ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ _ _ (frobeniusAlgebra ℤ_[p] p)

/-- On polynomials the integral Frobenius trace is `p` times bounded averaging. -/
theorem Polynomial.trace_frobeniusAlgebra_coe_eq_mul_psiSeries (P : Polynomial ℤ_[p]) :
    τ P = p * psiSeries p P := by
  -- Taylor expansion about -1 writes the polynomial in powers of 1 + X.
  rw [← Polynomial.sum_taylor_eq P (-1), Polynomial.sum_def, Polynomial.coe_sum,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_neg, map_one, sub_neg_eq_add, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one, add_comm X]
  conv_lhs => rw [← frobeniusSubst_C p, trace_frobeniusAlgebra_frobeniusSubst_mul]
  rw [trace_frobeniusAlgebra_one_add_X_pow p PadicInt.isSMulRegular_natCast_p]
  conv_rhs => rw [← PowerSeries.smul_eq_C_mul, map_smul, psiSeries_one_add_X_pow,
    PowerSeries.smul_eq_C_mul]
  simp [mul_ite, mul_left_comm]

namespace PowerSeries

/-- The trace of multiplication in the Frobenius algebra equals `p` times the integral
measure operator `psiSeries` for every prime `p`. -/
theorem trace_frobeniusAlgebra_eq_mul_psiSeries (f : ℤ_[p]⟦X⟧) :
    τ f = p * psiSeries p f := by
  have hτ := continuous_trace_frobeniusAlgebra p
    (R := ℤ_[p]) PadicInt.isSMulRegular_natCast_p
  exact congrFun ((WithPiTopology.denseRange_toPowerSeries ℤ_[p]).equalizer hτ
    (continuous_const.mul continuous_psiSeries)
    (funext Polynomial.trace_frobeniusAlgebra_coe_eq_mul_psiSeries)) f

/-- Over the p-adic integers, the Frobenius coordinate operator agrees with averaging
on Amice transforms. -/
theorem frobeniusPsi_eq_psiSeries (f : ℤ_[p]⟦X⟧) :
    frobeniusPsi p PadicInt.isSMulRegular_natCast_p f = psiSeries p f :=
  (frobeniusPsi_eq_iff p PadicInt.isSMulRegular_natCast_p f _).mpr
    (trace_frobeniusAlgebra_eq_mul_psiSeries f)

/-- For every homomorphism `ι : ℤ_[p] →+* R` into a p-adically complete commutative
ring on which p acts regularly, mapping the coefficients of `psiSeries p f` gives
`frobeniusPsi` of the mapped series. -/
theorem map_psiSeries {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (hp : IsSMulRegular R (p : R)) (ι : ℤ_[p] →+* R) (f : ℤ_[p]⟦X⟧) :
    map ι (psiSeries p f) = frobeniusPsi p hp (map ι f) := by
  rw [← frobeniusPsi_eq_psiSeries, map_frobeniusPsi p _ hp]

end PowerSeries

/-- **Projection formula for `ψ`**: `ψ` is linear over Frobenius substitution,
`ψ (G((1 + T) ^ p - 1) F) = G ψ F`. -/
theorem TauCeti.psiSeries_phi_mul (G F : ℤ_[p]⟦X⟧) :
    psiSeries p (G.subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) * F) = G * psiSeries p F := by
  rw [← frobeniusSubst_apply, ← frobeniusPsi_eq_psiSeries, ← frobeniusPsi_eq_psiSeries,
    frobeniusPsi_frobeniusSubst_mul]
