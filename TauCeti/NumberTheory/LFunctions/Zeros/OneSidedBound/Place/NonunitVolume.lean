/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LocalField.Haar.Pi
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Nonunit volume at the auxiliary places of a cyclotomic host

For the product of completions at any subset of the primes above the auxiliary modulus,
normalize additive Haar measure by giving the product of integer rings mass one. At most
`b⁻⁹` of that mass consists of nonunits. The bound controls the loss when restricting
finite-place Bessel integrals to tuples of integral units.

This is the estimate `New.Filling.volume_integers_diff_intUnits_le` from
[lsernau/grh-lean, `New/Spanning/Frames/FixedLines.lean` at `72fead1`][source], using the
bound on the number of primes in each fibre of the rational prime below a place.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FixedLines.lean
-/

public noncomputable section

open IsDedekindDomain MeasureTheory Module NumberField Set ValuativeRel
open scoped ENNReal NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The inverse-ninth-power error at the auxiliary places is at most one half, since
`b⁹ ≥ 2`. -/
theorem two_le_b_pow_nine : 2 ≤ D.b ^ 9 := by
  have hb : (2 : ℝ) ≤ D.b := by
    linarith [Real.log_le_self (Nat.cast_nonneg D.b), D.sixty_four_le_log_b]
  exact (Nat.cast_le.mp hb).trans (Nat.le_self_pow (by decide) D.b)

private theorem rationalPrimeBelow_eq_p₀_or_p₁ {w : HeightOneSpectrum (𝓞 E)}
    (hw : ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal) :
    rationalPrimeBelow w = D.p₀ ∨ rationalPrimeBelow w = D.p₁ := by
  have hdvd := (w.asIdeal_dvd_span_natCast_iff (D.p₀ * D.p₁)).mp
    (Ideal.dvd_span_singleton.mpr hw)
  have hp := prime_rationalPrimeBelow w
  exact (hp.dvd_mul.mp hdvd).imp (Nat.prime_dvd_prime_iff_eq hp D.prime_p₀).mp
    (Nat.prime_dvd_prime_iff_eq hp D.prime_p₁).mp

private theorem card_le_b_of_forall_mem_auxiliary_modulus
    (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hT : ∀ w ∈ T, ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal) : T.card ≤ D.b := by
  classical
  let S : Finset ℕ := {D.p₀, D.p₁}
  have hmem : ∀ w ∈ T, rationalPrimeBelow w ∈ S := by
    intro w hw
    simpa [S] using D.rationalPrimeBelow_eq_p₀_or_p₁ (hT w hw)
  have hcard : T.card ≤ 2 * finrank ℚ E := by
    rw [← Finset.filter_true_of_mem hmem, ← Finset.sum_card_fiberwise_eq_card_filter T S]
    calc
      _ ≤ ∑ _ ∈ S, finrank ℚ E :=
        Finset.sum_le_sum fun p _ ↦ card_filter_rationalPrimeBelow_le_finrank T p
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simp [S, D.p₀_ne_p₁])
  have hx : (4 : ℝ) ≤ x := calc
    4 ≤ Real.log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
    _ ≤ Real.log (D.b : ℝ) ^ 100 := le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hx₁ : 4 ≤ D.x₁ := (Nat.cast_le.mp hx).trans
    ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁)
  calc
    T.card ≤ 2 * finrank ℚ E := hcard
    _ = 4 * (P.q₁ (22 * D.e)).totient := by rw [P.finrank_hostField]; omega
    _ ≤ P.q₁ (22 * D.e) * D.x₁ := by
      simpa only [mul_comm 4] using Nat.mul_le_mul (Nat.totient_le _) hx₁
    _ ≤ D.b := Nat.le_of_dvd D.b_pos D.order_mul_dvd_b

/-- In a product of completions at distinct places above the auxiliary modulus `p₀p₁`,
the tuples that are integral but not units of the product of integer rings have additive
Haar volume at most `1 / b⁹`, when the product of integer rings has mass one.
This includes any subset of the chosen places and their conjugates. -/
theorem measure_nonunits_le_inv_pow_nine (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hT : ∀ w ∈ T, ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal)
    (μ : Measure (∀ w : T, w.val.adicCompletion E)) [μ.IsAddLeftInvariant]
    (hμ : μ (univ.pi fun w : T ↦ (𝒪[w.val.adicCompletion E] : Set (w.val.adicCompletion E))) = 1) :
    μ ((fun z : ∀ w : T, 𝒪[w.val.adicCompletion E] ↦
      fun w ↦ (z w : w.val.adicCompletion E)) '' {z | ¬ IsUnit z}) ≤ ((D.b : ℝ≥0∞) ^ 9)⁻¹ := by
  classical
  let K (w : T) := w.val.adicCompletion E
  let (w : T) : Finite (𝓞 E ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  rw [(Measure.eq_pi_localAddHaar_iff (K := K) μ).mpr hμ]
  refine pi_localAddHaar_nonunits_le_inv_pow K ?_ ?_
  · simpa only [Fintype.card_coe] using D.card_le_b_of_forall_mem_auxiliary_modulus T hT
  · intro w
    rw [w.val.natCard_residueField_adicCompletion_eq_absNorm]
    have hp : D.b ^ 10 ≤ rationalPrimeBelow w.val := by
      rcases D.rationalPrimeBelow_eq_p₀_or_p₁ (hT w.val w.property) with h | h
      · exact h ▸ D.p₀_mem.1
      · exact h ▸ D.p₁_mem.1
    have hnorm := rationalPrimeBelow_pow_le_absNorm (𝔭 := w.val)
      (Ideal.inertiaDeg_pos w.val.asIdeal ℤ)
    exact hp.trans (by simpa only [pow_one] using hnorm)

end TauCeti.OneSidedBound.AdmissibleData
