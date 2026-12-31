/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.GeneralSpin
public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Gibbs.Potential.HighTemperature
import TauCeti.Probability.Gibbs.Potential.Oscillation

/-!
# Dobrushin's condition for the specification of a potential

On the full shift over a countable site type `I`, for an absolutely summable potential `Φ`
over a finite spin space, Dobrushin's interdependence
coefficient `c_{ij}` of its Gibbsian specification is at most half the summed oscillations
`δ(Φ_B) = sup |Φ_B(ω) - Φ_B(η)|` of the energies of the sets containing both `i` and `j`:
`c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)` (`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`), and even
`c_{ij} ≤ tanh (½ ∑_{B ∋ i, j} δ(Φ_B))` (`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`).
Since `c_{ii} = 0`, summing over `j` counts each set `B ∋ i` once for each of its other `|B| - 1`
sites (`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`), provided the weighted oscillation
series `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is summable. These are the counting-measure cases of the
bounds for an arbitrary a priori measure in `TauCeti.Probability.Gibbs.Potential.Oscillation`: the
finite-spin kernels are the Gibbs kernels for the counting measure
(`TauCeti.Potential.gibbsKernelWith_count`), and over finite spins every energy is bounded, so the
extended oscillations there are the real ones.

For nonempty finite spin spaces, at high temperature
this gives existence and uniqueness of the Gibbs measure on the full shift: if
the weighted sup-norm series `∑_{B ∋ i} (|B| - 1) ‖Φ_B‖∞` is summable and bounded by a
uniform `b` at every site, and `|β| b < 1`, then `δ(βΦ_B) ≤ 2 |β| ‖Φ_B‖∞`
gives `∑_{B ∋ i} (|B| - 1) δ(βΦ_B) ≤ 2 |β| b < 2`, which is the oscillation criterion for `βΦ` of
`TauCeti.Probability.Gibbs.Potential.HighTemperature`
(`TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`).

## Main statements

* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`:
  `c_{ij} ≤ tanh (½ ∑_{B ∋ i, j} δ(Φ_B))`.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`: `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.
* `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`:
  `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, assuming the weighted oscillation series
  is summable at `i`.
* `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`: uniqueness of the Gibbs measure
  on the full shift for a nonempty finite spin space and a potential `Φ`,
  when the weighted sup-norm series is summable at every site, each sum is at most
  a uniform real bound `b`, and `|β| b < 1`.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (8.8) and Example (8.13).
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (2017), Section 6.5.

The single-site estimate, now proved for an arbitrary a priori measure, is adapted from
B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
`MSSS/Lattice/Gibbs/Dobrushin.lean` (`dobrushinCoeff_gibbsKernel_le`, `tsum_neighborOscillation`,
`gibbsSet_subsingleton_of_oscillation`), with the log-odds estimate replaced by the Lipschitz bound
of the sigmoid.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

namespace Potential

variable {I S : Type*} {Φ : Potential I S}

/-- Over finite spins the extended oscillations of the sets containing `i` and `j` sum to the
real sum of their oscillations, which converges. -/
private theorem tsum_oscENNReal_eq_ofReal_tsum_osc [Finite S] (hΦ : Φ.IsAbsSummable) (i j : I) :
    ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.oscENNReal B =
      ENNReal.ofReal (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B) := by
  have hs : Summable fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ Φ.osc B :=
    (((Φ.isAbsSummable_iff.1 hΦ i).comp_injective (Set.inclusion_injective
      (s := {B : Finset I | i ∈ B ∧ j ∈ B}) (t := {B : Finset I | i ∈ B})
        fun _ hB ↦ hB.1)).mul_left 2).of_nonneg_of_le (fun _ ↦ Φ.osc_nonneg _)
      fun B ↦ Φ.osc_le_two_mul_supNorm B
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Φ.osc_nonneg _) hs]
  exact tsum_congr fun B ↦ Φ.oscENNReal_eq_ofReal_osc (Φ.bddAbove_range_abs_apply B)

section Dobrushin

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **Dobrushin's coefficient of the specification of a potential on the full shift, sharp
form**: `c_{ij}` is at most the hyperbolic tangent of half the summed oscillations of the energies
of the sets containing both `i` and `j`. This is the counting-measure case of
`TauCeti.Potential.dobrushinCoeff_gibbsKernelWith_le_tanh`. -/
theorem dobrushinCoeff_gibbsKernel_le_tanh (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal (Real.tanh ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B)) := by
  classical
  have h := dobrushinCoeff_gibbsKernelWith_le_tanh Γ hΦ.isAdmissible_count i j
    (by rw [tsum_oscENNReal_eq_ofReal_tsum_osc hΦ]; exact ENNReal.ofReal_ne_top)
  simp only [gibbsKernelWith_count Γ hΦ, tsum_oscENNReal_eq_ofReal_tsum_osc hΦ,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Φ.osc_nonneg _)] at h
  rwa [one_div_mul_eq_div]

/-- **Dobrushin's coefficient of the specification of a potential on the full shift**: `c_{ij}` is
at most half
the summed oscillations of the energies of the sets containing both `i` and `j`. -/
theorem dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B) :=
  (dobrushinCoeff_gibbsKernel_le_tanh Γ hΦ i j).trans <| ENNReal.ofReal_le_ofReal <|
    Real.tanh_le_self <| mul_nonneg (by norm_num) <| tsum_nonneg fun _ ↦ Φ.osc_nonneg _

/-- **Dobrushin's row sums for a potential on the full shift**:
`∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, since
`c_{ii} = 0` and each set `B ∋ i` contains `|B| - 1` sites `j ≠ i`. The weighted oscillation
series on the right is assumed summable. This is the counting-measure case of
`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernelWith_le`. -/
theorem tsum_dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i : I)
    (hsum : Summable fun B : {B : Finset I // i ∈ B} ↦ (((B : Finset I).card : ℝ) - 1) * Φ.osc B) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal
        ((1 / 2) * ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.osc B) := by
  classical
  have h := tsum_dobrushinCoeff_gibbsKernelWith_le Γ hΦ.isAdmissible_count i
  simp only [gibbsKernelWith_count Γ hΦ] at h
  refine h.trans_eq ?_
  have hc (B : {B : Finset I // i ∈ B}) :
      (((B : Finset I).card - 1 : ℕ) : ℝ) = ((B : Finset I).card : ℝ) - 1 := by
    rw [Nat.cast_sub (Finset.one_le_card.2 ⟨i, B.property⟩), Nat.cast_one]
  -- Over finite spins every energy is bounded, so each term is real.
  have hterm (B : {B : Finset I // i ∈ B}) :
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B =
        ENNReal.ofReal ((((B : Finset I).card : ℝ) - 1) * Φ.osc B) := by
    rw [Φ.oscENNReal_eq_ofReal_osc (Φ.bddAbove_range_abs_apply _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc]
  have hnn (B : {B : Finset I // i ∈ B}) : 0 ≤ (((B : Finset I).card : ℝ) - 1) * Φ.osc B := by
    rw [← hc]
    exact mul_nonneg (Nat.cast_nonneg _) (Φ.osc_nonneg _)
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos, one_div_mul_eq_div]

end Dobrushin

section HighTemperature

/-- Summability with weight `|B| - 1` implies absolute summability, since only the singleton
at each site has weight less than one. -/
theorem isAbsSummable_of_weighted_summable
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) :
    Φ.IsAbsSummable := by
  rw [isAbsSummable_iff]
  intro i
  refine (hsum i).of_norm_bounded_eventually ?_
  refine (Filter.eventually_cofinite_ne (⟨{i}, by simp⟩ : {B : Finset I // i ∈ B})).mono
    fun B hB ↦ ?_
  have hc : 2 ≤ B.val.card := by
    by_contra! h
    exact hB (Subtype.ext (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr B.property) (by simpa using Nat.le_of_lt_succ h)).symm)
  rw [Real.norm_of_nonneg (Φ.supNorm_nonneg B)]
  exact le_mul_of_one_le_left (Φ.supNorm_nonneg B)
    (le_sub_iff_add_le.mpr (by norm_num; exact_mod_cast hc))

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **Uniqueness of the Gibbs measure at high temperature.** Let `Φ` be a
potential on the full shift over countably many sites with a nonempty finite spin space. Assume
the weighted sup-norm series
`∑_{B ∋ i} (|B| - 1) ‖Φ_B‖∞` is summable at every site, with each sum at most a uniform
real bound `b`. If `|β| b < 1`, the potential `βΦ` has exactly one Gibbs probability measure. This
is a sup-norm corollary of `TauCeti.Potential.existsUnique_isGibbs_of_oscillation` for counting
measure. The oscillation criterion is weaker since `δ(Φ_B) ≤ 2 ‖Φ_B‖∞`. -/
theorem existsUnique_isGibbs_of_highTemperature [Nonempty S] {b β : ℝ}
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)
    (hb : ∀ i : I,
      ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B ≤ b)
    (hβb : |β| * b < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧
        (gibbsSpecification Γ ((isAbsSummable_of_weighted_summable hsum).smul β)).IsGibbs μ := by
  classical
  have hΦ := isAbsSummable_of_weighted_summable hsum
  rw [← gibbsSpecificationWith_count Γ (hΦ.smul β)]
  refine existsUnique_isGibbs_of_oscillation Γ (hΦ.smul β).isAdmissible_count
    (fun i ↦ (Φ.smul β).bddAbove_range_abs_apply {i}) ?_
  refine (iSup_le fun i ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_ofNat.2 (by linarith : 2 * |β| * b < 2))
  have hc (B : {B : Finset I // i ∈ B}) : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨i, B.property⟩))
  have hnn (B : {B : Finset I // i ∈ B}) :
      0 ≤ 2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) :=
    mul_nonneg (by positivity) (mul_nonneg (hc B) (Φ.supNorm_nonneg B))
  calc ∑' B : {B : Finset I // i ∈ B},
        (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * (Φ.smul β).oscENNReal B
      ≤ ∑' B : {B : Finset I // i ∈ B},
          ENNReal.ofReal (2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)) := by
        refine tsum_le_tsum fun B ↦ ?_
        rw [(Φ.smul β).oscENNReal_eq_ofReal_osc ((Φ.smul β).bddAbove_range_abs_apply B),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_sub (Finset.one_le_card.2 ⟨i, B.property⟩), Nat.cast_one, osc_smul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (((B : Finset I).card : ℝ) - 1) * (|β| * Φ.osc B)
            ≤ (((B : Finset I).card : ℝ) - 1) * (|β| * (2 * Φ.supNorm B)) := by
              gcongr
              · exact hc B
              · exact Φ.osc_le_two_mul_supNorm B
          _ = _ := by ring
    _ = ENNReal.ofReal (∑' B : {B : Finset I // i ∈ B},
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn ((hsum i).mul_left _)).symm
    _ ≤ ENNReal.ofReal (2 * |β| * b) := by
        rw [tsum_mul_left]
        gcongr
        exact hb i

end HighTemperature

end Potential

end TauCeti
