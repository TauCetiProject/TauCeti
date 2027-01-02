/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Endpoints
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Optimal type-one and cotype-infinity constants

A probability law supported on the scalar unit sphere has type-one constant at most one
at every moment. On a nonzero space it equals one at every nonzero moment. If the law is also
invariant under negation, its cotype-infinity constant equals one at every moment at least one.
In particular these formulas cover real signs and complex uniform phases, and include the
essential-supremum moment. The constants on the zero space are zero, as in the basic API.

For a sign-symmetric law with a finite nonzero scalar moment, the optimal cotype constant at any
sequence exponent is an admissible multiplier even when it is infinite, because a tuple with
vanishing random norm is zero (`MeasureTheory.MemLp.ofReal_norm_toLp_le_cot_mul_of_eLpNorm_ne_zero`,
and `MeasureTheory.MemLp.ofReal_norm_toLp_le_cotypeAt_card_mul_of_eLpNorm_ne_zero` at fixed
length). This covers sign-symmetric unimodular laws at every nonzero moment
(`TauCeti.TypeCotype.ofReal_norm_toLp_le_cot_mul_of_ae_norm_eq_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

section TypeBounds

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {n : ℕ}

/-- A law supported on the closed unit ball has fixed-length type-one constant at most
one, at every moment. -/
theorem typeAt_one_le_one_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) :
    typeAt E ν 1 s n ≤ 1 := by
  rw [typeAt_le_iff]
  intro x
  simpa only [one_mul, PiLp.norm_eq_of_L1] using
    lawNorm_le_sum_norm_of_ae_norm_le_one hν x

/-- A law supported on the closed unit ball has uniform type-one constant at most one,
at every moment. -/
theorem tau_one_le_one_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) :
    tau E ν 1 s ≤ 1 := by
  rw [tau_def]
  exact iSup_le fun _ ↦ typeAt_one_le_one_of_ae_norm_le_one hν

/-- On a nonzero space, a unimodular probability law has optimal type-one constant one
at every nonzero moment, including infinity. -/
theorem tau_one_eq_one_of_ae_norm_eq_one [Nontrivial E]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) : tau E ν 1 s = 1 := by
  have hm : eLpNorm id s ν = 1 := by
    rw [eLpNorm_congr_norm_ae measurable_id.aestronglyMeasurable
      (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (by simpa using hν)]
    simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero ν)]
  refine le_antisymm (tau_one_le_one_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le)) ?_
  simpa only [hm] using
    eLpNorm_le_tau (E := E) (ν := ν) (p := 1) (s := s) one_ne_zero

end TypeBounds

section Cotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞} {n : ℕ}

/-- A sign-symmetric unimodular probability law has fixed-length cotype-infinity
constant at most one at every moment at least one. -/
theorem cotypeAt_top_le_one_of_ae_norm_eq_one
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s) : cotypeAt E ν ∞ s n ≤ 1 := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  simp only [one_mul, PiLp.norm_toLp]
  simp only [ofReal_norm, eNorm_eq_nnNorm, Pi.nnNorm_def,
    Finset.sup_univ_eq_ciSup]
  rw [ENNReal.coe_iSup (Set.finite_range _).bddAbove]
  exact iSup_le fun i ↦ eNorm_le_lawNorm_of_ae_norm_eq_one hν hs x i

/-- A sign-symmetric unimodular probability law has uniform cotype-infinity constant
at most one at every moment at least one. -/
theorem cot_top_le_one_of_ae_norm_eq_one
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s) : cot E ν ∞ s ≤ 1 := by
  rw [cot_def]
  exact iSup_le fun _ ↦ cotypeAt_top_le_one_of_ae_norm_eq_one hν hs

/-- For a sign-symmetric probability law with a finite nonzero scalar moment, the optimal
fixed-length cotype constant is an admissible multiplier at every sequence exponent, even when it
is infinite: a tuple with vanishing random norm is zero. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cotypeAt_card_mul_of_eLpNorm_ne_zero
    (hν : MemLp id s ν) (h0 : eLpNorm id s ν ≠ 0) {ι : Type*} [Fintype ι] {q : ℝ≥0∞}
    (x : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s (Fintype.card ι) * lawNorm ν s x := by
  rcases ne_or_eq (cotypeAt E ν q s (Fintype.card ι)) ∞ with hc | hc
  · exact (hν.cotypeAt_card_le_iff (ι := ι) hc).1 le_rfl x
  rcases eq_or_ne (lawNorm ν s x) 0 with hx | hx
  · rw [(lawNorm_eq_zero_iff h0).1 hx, PiLp.norm_eq_zero_iff.mpr (by simp), ENNReal.ofReal_zero]
    exact zero_le
  · rw [hc, ENNReal.top_mul hx]
    exact le_top

/-- For a sign-symmetric probability law with a finite nonzero scalar moment, the optimal
cotype constant is an admissible multiplier at every sequence exponent, even when it is
infinite: a tuple with vanishing random norm is zero. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cot_mul_of_eLpNorm_ne_zero
    (hν : MemLp id s ν) (h0 : eLpNorm id s ν ≠ 0) {ι : Type*} [Fintype ι] {q : ℝ≥0∞}
    (x : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cot E ν q s * lawNorm ν s x :=
  (hν.ofReal_norm_toLp_le_cotypeAt_card_mul_of_eLpNorm_ne_zero h0 x).trans
    (mul_le_mul' (cotypeAt_le_cot _) le_rfl)

omit [ν.IsNegInvariant] in
/-- A unimodular law has scalar moment one at every nonzero exponent. -/
private theorem eLpNorm_id_eq_one_of_ae_norm_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) :
    eLpNorm id s ν = 1 := by
  rw [eLpNorm_congr_norm_ae measurable_id.aestronglyMeasurable
    (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (by simpa using hν)]
  simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero ν)]

/-- For a sign-symmetric unimodular probability law and a nonzero moment, the optimal
fixed-length cotype constant is an admissible multiplier at every sequence exponent, even when it
is infinite. -/
theorem ofReal_norm_toLp_le_cotypeAt_card_mul_of_ae_norm_eq_one {ι : Type*} [Fintype ι]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) {q : ℝ≥0∞} (x : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s (Fintype.card ι) * lawNorm ν s x :=
  (MemLp.of_bound aestronglyMeasurable_id 1 (hν.mono fun _ hz ↦ hz.le))
    |>.ofReal_norm_toLp_le_cotypeAt_card_mul_of_eLpNorm_ne_zero
      (by rw [eLpNorm_id_eq_one_of_ae_norm_eq_one hν hs]; exact one_ne_zero) x

/-- For a sign-symmetric unimodular probability law and a nonzero moment, the optimal
cotype constant is an admissible multiplier at every sequence exponent, even when it is
infinite. -/
theorem ofReal_norm_toLp_le_cot_mul_of_ae_norm_eq_one {ι : Type*} [Fintype ι]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) {q : ℝ≥0∞} (x : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cot E ν q s * lawNorm ν s x :=
  (ofReal_norm_toLp_le_cotypeAt_card_mul_of_ae_norm_eq_one hν hs x).trans
    (mul_le_mul' (cotypeAt_le_cot _) le_rfl)

/-- On a nonzero space, a sign-symmetric unimodular law has optimal cotype-infinity
constant one at every moment at least one, including infinity. -/
theorem cot_top_eq_one_of_ae_norm_eq_one [Nontrivial E]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s) : cot E ν ∞ s = 1 := by
  have hm := eLpNorm_id_eq_one_of_ae_norm_eq_one hν (ne_zero_of_lt (zero_lt_one.trans_le hs))
  refine le_antisymm (cot_top_le_one_of_ae_norm_eq_one hν hs) ?_
  simpa only [hm, inv_one] using
    inv_eLpNorm_le_cot (E := E) (ν := ν) (s := s) ENNReal.top_ne_zero

end Cotype

end TauCeti.TypeCotype
