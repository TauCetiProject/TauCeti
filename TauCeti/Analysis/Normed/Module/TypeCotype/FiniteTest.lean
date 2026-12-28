/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteType
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.Block
import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Analysis.SpecificLimits.PowerSaving

/-!
# Nontrivial type and finite cotype from a strict gain at one length

The fixed-length constants `TauCeti.TypeCotype.typeAt E ν 2 2 N` and
`TauCeti.TypeCotype.cotypeAt E ν 2 2 N` of a unit coefficient law are at most `√N`. This file
shows that a strict improvement on this trivial bound at a single positive length `N` already
forces a finite type constant `TauCeti.TypeCotype.tau E ν p p` for some `1 < p ≤ 2`, respectively
a finite cotype constant `TauCeti.TypeCotype.cot E ν q q` for some finite `q ≥ 2`, and
conversely. This holds for real signs on real normed spaces and for uniform phases on complex
normed spaces.

For real signs, the constants at sequence exponent and moment two are the finite constants of
`TauCeti.rademacherTypeConstant` and of the cotype-two tests of
`TauCeti.exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le`. The real criteria therefore
follow from the real finite tests in `RademacherSum/FiniteTest.lean`, after changing the moment
of the uniform constants by Kahane's inequality.

For complex phases, realification compares the phase and real-sign constants up to a factor
`π / 2` (`TauCeti.TypeCotype.typeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw`). The factor
destroys a strict inequality at length `N`, but the phase constants are submultiplicative in the
length (`TauCeti.TypeCotype.typeAt_mul_le`). Their ratio to the square root therefore decays
geometrically along the powers of `N` (`TauCeti.exists_mul_lt_sqrt_pow_of_map_mul_le_mul`), and
some power `N ^ k` carries a strict gain for real signs.

## Main results

* `TauCeti.TypeCotype.exists_tau_rademacherMeasure_lt_top_iff_exists_hasType` and
  `TauCeti.TypeCotype.exists_cot_rademacherMeasure_lt_top_iff_exists_hasCotype`: nontrivial
  real-sign type and finite real-sign cotype, read through the uniform constants, agree with the
  predicates `TauCeti.HasType` and `TauCeti.HasCotype`.
* `TauCeti.TypeCotype.exists_tau_rademacherMeasure_lt_top_iff_exists_typeAt_lt_sqrt` and
  `TauCeti.TypeCotype.exists_cot_rademacherMeasure_lt_top_iff_exists_cotypeAt_lt_sqrt`: the finite
  tests for real signs.
* `TauCeti.TypeCotype.exists_tau_phaseLaw_lt_top_iff_exists_typeAt_lt_sqrt` and
  `TauCeti.TypeCotype.exists_cot_phaseLaw_lt_top_iff_exists_cotypeAt_lt_sqrt`: the finite tests
  for uniform phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 7.3.19–7.3.20, pp. 102–103.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E]

section Real

variable [NormedSpace ℝ E]

/-- At sequence exponent and moment two, the fixed-length real-sign type constant is the finite
type-two constant `TauCeti.rademacherTypeConstant`. -/
theorem typeAt_rademacherMeasure_two_two (n : ℕ) :
    typeAt E rademacherMeasure 2 2 n = ENNReal.ofReal (rademacherTypeConstant E n) := by
  refine le_antisymm (typeAt_le_iff.mpr fun x ↦ ?_) ?_
  · rw [Measure.lawNorm_rademacherMeasure_two,
      ← ENNReal.ofReal_mul (rademacherTypeConstant_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (rademacherSecondMoment_le_typeConstant_mul x)
  have hfin : typeAt E rademacherMeasure 2 2 n ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n))
    (typeAt_two_le_sqrt (isUnitLaw_rademacherMeasure.ae_norm_eq_one.mono fun _ h ↦ h.le))
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal
    ((rademacherTypeConstant_le_iff_of_norm_le_one).mpr fun x hx ↦ ?_)
  have h := lawNorm_le_typeAt_mul (ν := rademacherMeasure) (p := 2) (s := 2) x
  rw [Measure.lawNorm_rademacherMeasure_two, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h.trans (mul_le_of_le_one_right ENNReal.toReal_nonneg hx)

/-- At sequence exponent and moment two, the fixed-length real-sign cotype constant is at most
`A` exactly when every tuple of that length satisfies the cotype-two test `‖x‖₂ ≤ A R₂(x)`. -/
theorem cotypeAt_rademacherMeasure_two_two_le_ofReal_iff {n : ℕ} {A : ℝ} :
    cotypeAt E rademacherMeasure 2 2 n ≤ ENNReal.ofReal A ↔
      ∀ x : Fin n → E, ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x := by
  rw [(isUnitLaw_rademacherMeasure.memLp_id 2).cotypeAt_le_iff ENNReal.ofReal_ne_top]
  refine forall_congr' fun x ↦ ?_
  rw [Measure.lawNorm_rademacherMeasure_two,
    ← ENNReal.ofReal_mul' (rademacherSecondMoment_nonneg x)]
  refine ⟨fun h ↦ ?_, ENNReal.ofReal_le_ofReal⟩
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
  · exact h
  · have hx : x = 0 := by
      simpa using PiLp.norm_eq_zero_iff.mp (h.antisymm (norm_nonneg _))
    simp [hx, rademacherSecondMoment_zero]

/-- Real-sign type `p` for some `1 < p ≤ 2`, at moment `p`, is the same as Rademacher type in
the sense of `TauCeti.HasType` at some real exponent `1 < s ≤ 2`. -/
theorem exists_tau_rademacherMeasure_lt_top_iff_exists_hasType :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E rademacherMeasure p p < ∞) ↔
      ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  constructor
  · rintro ⟨p, hp, hp₂, hτ⟩
    have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp₂
    have hs : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp'
    have h2 : tau E rademacherMeasure p 2 < ∞ := by
      simpa [ENNReal.ofReal_toReal hp'] using
        (tau_rademacherMeasure_lt_top_iff (E := E) (p := p) hs two_pos).mp
          (by rwa [ENNReal.ofReal_toReal hp'])
    refine ⟨p.toReal, ?_, ?_, (tau E rademacherMeasure p 2).toNNReal, ?_⟩
    · simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
    · simpa using (ENNReal.toReal_le_toReal hp' ENNReal.ofNat_ne_top).mpr hp₂
    · rw [ENNReal.ofReal_toReal hp', ← tau_rademacherMeasure_two_le_iff_hasType,
        ENNReal.coe_toNNReal h2.ne]
  · rintro ⟨s, hs, hs₂, T, hT⟩
    refine ⟨.ofReal s, ENNReal.one_lt_ofReal.mpr hs, ?_, ?_⟩
    · simpa using ENNReal.ofReal_le_ofReal hs₂
    · refine (tau_mono_moment ?_).trans_lt
        ((tau_rademacherMeasure_two_le_iff_hasType.mpr hT).trans_lt ENNReal.coe_lt_top)
      simpa using ENNReal.ofReal_le_ofReal hs₂

/-- Real-sign cotype `q` for some finite `q ≥ 2`, at moment `q`, is the same as Rademacher
cotype in the sense of `TauCeti.HasCotype` at some real exponent `q ≥ 2`. -/
theorem exists_cot_rademacherMeasure_lt_top_iff_exists_hasCotype :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞) ↔
      ∃ q : ℝ, 2 ≤ q ∧ ∃ K : ℝ≥0, HasCotype E (.ofReal q) K := by
  constructor
  · rintro ⟨q, hq, hq', hc⟩
    have hq₀ : 0 < q.toReal :=
      ENNReal.toReal_pos (two_pos.trans_le hq).ne' hq'.ne
    have h2 : cot E rademacherMeasure q 2 < ∞ := by
      simpa [ENNReal.ofReal_toReal hq'.ne] using
        (cot_rademacherMeasure_lt_top_iff (E := E) (q := q) hq₀ two_pos).mp
          (by rwa [ENNReal.ofReal_toReal hq'.ne])
    refine ⟨q.toReal, ?_, (cot E rademacherMeasure q 2).toNNReal, ?_⟩
    · simpa using (ENNReal.toReal_le_toReal ENNReal.ofNat_ne_top hq'.ne).mpr hq
    · rw [ENNReal.ofReal_toReal hq'.ne, ← cot_rademacherMeasure_two_le_iff_hasCotype,
        ENNReal.coe_toNNReal h2.ne]
  · rintro ⟨q, hq, K, hK⟩
    have hq' : (2 : ℝ≥0∞) ≤ .ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
    exact ⟨.ofReal q, hq', ENNReal.ofReal_lt_top, (cot_anti_moment hq').trans_lt
      ((cot_rademacherMeasure_two_le_iff_hasCotype.mpr hK).trans_lt ENNReal.coe_lt_top)⟩

/-- **The finite test for real-sign type.** A real normed space has finite real-sign type
constant at some exponent `1 < p ≤ 2` exactly when, at some positive length `N`, its type
constant at sequence exponent and moment two is strictly smaller than `√N`. -/
theorem exists_tau_rademacherMeasure_lt_top_iff_exists_typeAt_lt_sqrt :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E rademacherMeasure p p < ∞) ↔
      ∃ N : ℕ, 0 < N ∧ typeAt E rademacherMeasure 2 2 N < ENNReal.ofReal √N := by
  rw [exists_tau_rademacherMeasure_lt_top_iff_exists_hasType,
    exists_nontrivialType_iff_exists_typeConstant_lt_sqrt]
  refine exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  rw [typeAt_rademacherMeasure_two_two, ENNReal.ofReal_lt_ofReal_iff (by positivity)]

/-- **The finite test for real-sign cotype.** A real normed space has finite real-sign cotype
constant at some finite exponent `q ≥ 2` exactly when, at some positive length `N`, its cotype
constant at sequence exponent and moment two is strictly smaller than `√N`. -/
theorem exists_cot_rademacherMeasure_lt_top_iff_exists_cotypeAt_lt_sqrt :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞) ↔
      ∃ N : ℕ, 0 < N ∧ cotypeAt E rademacherMeasure 2 2 N < ENNReal.ofReal √N := by
  rw [exists_cot_rademacherMeasure_lt_top_iff_exists_hasCotype,
    exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le]
  refine exists_congr fun N ↦ and_congr_right fun hN ↦ ⟨fun ⟨A, hA, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (cotypeAt_rademacherMeasure_two_two_le_ofReal_iff.mpr h).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hA)
  · have hfin : cotypeAt E rademacherMeasure 2 2 N ≠ ∞ := h.ne_top
    refine ⟨(cotypeAt E rademacherMeasure 2 2 N).toReal, ?_,
      cotypeAt_rademacherMeasure_two_two_le_ofReal_iff.mp (ENNReal.ofReal_toReal hfin).ge⟩
    rwa [← ENNReal.ofReal_lt_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfin]

end Real

section Complex

variable [NormedSpace ℂ E]

/-- **The finite test for phase type.** A complex normed space has finite type constant for
uniform phases at some exponent `1 < p ≤ 2` exactly when, at some positive length `N`, its phase
type constant at sequence exponent and moment two is strictly smaller than `√N`. -/
theorem exists_tau_phaseLaw_lt_top_iff_exists_typeAt_lt_sqrt :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E phaseLaw p p < ∞) ↔
      ∃ N : ℕ, 0 < N ∧ typeAt E phaseLaw 2 2 N < ENNReal.ofReal √N := by
  constructor
  · rintro ⟨p, hp, hp₂, hτ⟩
    obtain ⟨N, hN, h⟩ := exists_tau_rademacherMeasure_lt_top_iff_exists_typeAt_lt_sqrt.mp
      ⟨p, hp, hp₂, (tau_rademacherMeasure_le_pi_div_two_mul_phaseLaw hp.le).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hτ)⟩
    exact ⟨N, hN, typeAt_phaseLaw_le_rademacherMeasure.trans_lt h⟩
  · rintro ⟨N, hN, h⟩
    obtain ⟨k, -, hk⟩ := exists_mul_lt_sqrt_pow_of_map_mul_le_mul
      (typeAt_mul_le (E := E) isUnitLaw_phaseLaw le_rfl) h
      (C := ENNReal.ofReal (Real.pi / 2)) ENNReal.ofReal_ne_top
    obtain ⟨p, hp, hp₂, hτ⟩ := exists_tau_rademacherMeasure_lt_top_iff_exists_typeAt_lt_sqrt.mpr
      ⟨N ^ k, pow_pos hN k,
        (typeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw one_le_two).trans_lt hk⟩
    exact ⟨p, hp, hp₂, tau_phaseLaw_le_rademacherMeasure.trans_lt hτ⟩

/-- **The finite test for phase cotype.** A complex normed space has finite cotype constant for
uniform phases at some finite exponent `q ≥ 2` exactly when, at some positive length `N`, its
phase cotype constant at sequence exponent and moment two is strictly smaller than `√N`. -/
theorem exists_cot_phaseLaw_lt_top_iff_exists_cotypeAt_lt_sqrt :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞) ↔
      ∃ N : ℕ, 0 < N ∧ cotypeAt E phaseLaw 2 2 N < ENNReal.ofReal √N := by
  constructor
  · rintro ⟨q, hq, hq', hc⟩
    obtain ⟨N, hN, h⟩ := exists_cot_rademacherMeasure_lt_top_iff_exists_cotypeAt_lt_sqrt.mp
      ⟨q, hq, hq', (cot_rademacherMeasure_le_pi_div_two_mul_phaseLaw
        (one_le_two.trans hq)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)⟩
    exact ⟨N, hN, cotypeAt_phaseLaw_le_rademacherMeasure.trans_lt h⟩
  · rintro ⟨N, hN, h⟩
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    obtain ⟨k, -, hk⟩ := exists_mul_lt_sqrt_pow_of_map_mul_le_mul
      (cotypeAt_mul_le (E := E) isUnitLaw_phaseLaw le_rfl) h
      (C := ENNReal.ofReal (Real.pi / 2)) ENNReal.ofReal_ne_top
    obtain ⟨q, hq, hq', hc⟩ :=
      exists_cot_rademacherMeasure_lt_top_iff_exists_cotypeAt_lt_sqrt.mpr
        ⟨N ^ k, pow_pos hN k,
          (cotypeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw one_le_two).trans_lt hk⟩
    exact ⟨q, hq, hq', cot_phaseLaw_le_rademacherMeasure.trans_lt hc⟩

end Complex

end TauCeti.TypeCotype
