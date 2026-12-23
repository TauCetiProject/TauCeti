/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Square lower bounds for the extended Schatten gauge

For bounded operators between real or complex Hilbert spaces, the Schatten gauge of the
Gram operator controls the square of the gauge at twice the exponent:
`‖X‖₂ₚ² ≤ ‖X† X‖ₚ`. More generally, the same bound holds at every exponent `q ≥ 2p`.
The statements allow infinite gauges and include the compact endpoint at infinity.
The corresponding estimate for `X X†` follows by taking adjoints.

These are the square lower bounds for the sesquilinear pairing `(X, Y) ↦ X† Y` used in
Cotlar's doubling argument for Schatten-valued Hilbert transforms. They strengthen the
membership implication for Gram operators to a quantitative estimate with constant one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4 (Cotlar's doubling argument).
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProduct

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The extended Schatten gauge of a Gram operator bounds the square of the Schatten
`q`-gauge whenever `2p ≤ q`. No Schatten membership or compactness is assumed. -/
theorem sq_schattenGauge_le_of_two_mul_le (hpq : 2 * p ≤ q) (X : E →L[𝕜] F) :
    schattenGauge q X ^ 2 ≤ schattenGauge p (X† ∘L X) := by
  by_cases hp : p = ∞
  · subst p
    obtain rfl : q = ∞ := top_le_iff.mp (by simpa using hpq)
    by_cases hX : IsCompactOperator X
    · rw [schattenGauge_top_of_isCompactOperator hX,
        schattenGauge_top_of_isCompactOperator (hX.clm_comp (X†))]
      exact le_of_eq (by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          norm_adjoint_comp_self, pow_two])
    · rw [schattenGauge_top_of_not_isCompactOperator
        (fun h ↦ hX h.of_adjoint_comp_self)]
      exact le_top
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have : Fact (1 ≤ 2 * p) :=
    ⟨(Fact.out : 1 ≤ p).trans (le_mul_of_one_le_left zero_le (by norm_num))⟩
  have hsq : schattenGauge (2 * p) X ^ 2 ≤ schattenGauge p (X† ∘L X) := by
    apply (ENNReal.rpow_le_rpow_iff hpR).mp
    have hpow : (schattenGauge (2 * p) X ^ 2) ^ p.toReal =
        schattenGauge (2 * p) X ^ (2 * p).toReal := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    rw [hpow, rpow_schattenGauge_of_ne_top _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp),
      rpow_schattenGauge_of_ne_top p hp]
    apply tsum_le_tsum
    intro n
    have hn : (X.singularValue n : ℝ≥0∞) ^ 2 ≤
        ((X† ∘L X).singularValue n : ℝ≥0∞) := by
      exact_mod_cast X.sq_singularValue_le_singularValue_adjoint_comp_self n
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.rpow_mul,
      ENNReal.rpow_two] using ENNReal.rpow_le_rpow hn hpR.le
  exact (pow_le_pow_left₀ (by positivity) (schattenGauge_le_of_le (2 * p) hpq X) 2).trans hsq

/-- The extended Schatten gauge of `X X†` bounds the square of the Schatten `q`-gauge
whenever `2p ≤ q`, including infinite gauges and the compact endpoint. -/
theorem sq_schattenGauge_le_comp_adjoint_of_two_mul_le (hpq : 2 * p ≤ q)
    (X : E →L[𝕜] F) :
    schattenGauge q X ^ 2 ≤ schattenGauge p (X ∘L X†) := by
  simpa only [schattenGauge_adjoint, adjoint_adjoint] using
    sq_schattenGauge_le_of_two_mul_le p hpq (X†)

end TauCeti
