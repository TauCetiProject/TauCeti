/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.Basic
public import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Probability.Gibbs.Dobrushin.GeneralSpin
import TauCeti.Probability.Gibbs.Potential.Existence
import TauCeti.Probability.Gibbs.Potential.Oscillation
import TauCeti.Probability.Gibbs.Potential.Quasilocal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Georgii's oscillation criterion and uniqueness at high temperature

Let `Φ` be a potential on countably many sites that is admissible for a nonzero σ-finite a priori
measure `ρ` on an arbitrary measurable spin space. Suppose that

`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`,

where `δ(Φ_B) ∈ [0, ∞]` is the oscillation `TauCeti.Potential.oscENNReal` of the energy `Φ_B`. Then
the Gibbsian specification of `Φ` is uniformly quasilocal and satisfies Dobrushin's condition
`sup_i ∑_j c_{ij} < 1`, so `Φ` has at most one Gibbs measure on the full shift. The self-potential
`Φ_{{i}}` enters the criterion with the factor `|B| - 1 = 0`, and `0 * ∞ = 0`, so it may be
unbounded.

Provided `βΦ` is admissible for `ρ`, the criterion applies to `βΦ` when
`|β| sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`. If the supremum is finite, this inequality holds
for sufficiently small `|β|`. On a standard Borel spin space the criterion also gives existence
for each admissible `βΦ`, since only interactions crossing a finite window affect the comparison
of its conditional laws at different boundaries.

## Main results

* `TauCeti.Potential.dobrushin_of_oscillation`: under the criterion, the specification is uniformly
  quasilocal and satisfies Dobrushin's condition.
* `TauCeti.Potential.gibbsSet_subsingleton_of_oscillation`: under the criterion, there is at most
  one Gibbs measure.
* `TauCeti.Potential.gibbsSet_subsingleton_smul`: the same for `βΦ` when it is admissible for `ρ`.
* `TauCeti.Potential.existsUnique_isGibbs_of_oscillation`: existence and uniqueness of the Gibbs
  measure under the criterion on a standard Borel spin space.
* `TauCeti.Potential.existsUnique_isGibbs_of_weighted_supNorm` gives existence and uniqueness
  for admissible `βΦ` under a weighted sup-norm bound.
* `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature` gives the finite-spin corollary
  under a weighted sup-norm bound.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Theorem (8.7) and Proposition (8.8), pp. 142–144, and Theorem (4.23)(a), p. 72.

M. Cipollina previously formalized the general-spin criterion in
[GibbsMeasure](https://github.com/or4nge19/GibbsMeasure/blob/5700da9/GibbsMeasure/Specification/Dobrushin.lean)
as `Dobrushin.isDobrushin_gibbsSpecificationOfSigmaFiniteAdmissible`. The proof here is
independent of that implementation and combines Tau Ceti's oscillation and quasilocality bounds.

For a finite a priori measure and an absolutely summable potential, the criterion is
`gibbsSet_subsingleton_of_oscillation` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [DecidableEq I] [Countable I] [MeasurableSpace E] {Φ : Potential I E}
  {ρ : Measure E} [NeZero ρ] (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

variable [SigmaFinite ρ]

/-- **Georgii's oscillation criterion** (Georgii, Proposition (8.8)): if
`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, the Gibbsian specification of an admissible potential is
uniformly quasilocal and satisfies Dobrushin's condition `sup_i ∑_j c_{ij} < 1`. -/
theorem dobrushin_of_oscillation (hΦ : Φ.IsAdmissible ρ)
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    (gibbsSpecificationWith Γ hΦ).IsUniformlyQuasilocal ∧
      ⨆ i, ∑' j, dobrushinCoeff (fun Λ ↦ ⇑((gibbsSpecificationWith Γ hΦ).kernel Λ)) i j < 1 := by
  refine ⟨isUniformlyQuasilocal_gibbsSpecificationWith_of_oscENNReal Γ hΦ fun i ↦
    ((le_iSup _ i).trans_lt (hosc.trans ENNReal.ofNat_lt_top)).ne, ?_⟩
  simpa only [gibbsSpecificationWith_kernel] using
    iSup_tsum_dobrushinCoeff_gibbsKernelWith_lt_one Γ hΦ hosc

/-- **Uniqueness from the oscillations.** If `sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, an admissible
potential has at most one Gibbs measure on the full shift. The self-potential may be unbounded. -/
theorem gibbsSet_subsingleton_of_oscillation (hΦ : Φ.IsAdmissible ρ)
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    (gibbsSpecificationWith Γ hΦ).gibbsSet.Subsingleton :=
  have h := dobrushin_of_oscillation Γ hΦ hosc
  Specification.gibbsSet_subsingleton_of_dobrushin _ h.1 h.2

/-- **Uniqueness at high temperature.** If `βΦ` is admissible and
`|β| sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, then `βΦ` has at most one Gibbs measure on the full
shift. Here `0 * ∞ = 0`. -/
theorem gibbsSet_subsingleton_smul {β : ℝ} (hΦ : (Φ.smul β).IsAdmissible ρ)
    (hosc : ENNReal.ofReal |β| * ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    (gibbsSpecificationWith Γ hΦ).gibbsSet.Subsingleton := by
  refine gibbsSet_subsingleton_of_oscillation Γ hΦ ?_
  simpa only [oscENNReal_smul, mul_left_comm, ENNReal.tsum_mul_left, ENNReal.mul_iSup] using hosc

/-- **Existence and uniqueness from the oscillations.** Over a standard Borel spin space with a
nonzero σ-finite a priori measure, an admissible potential satisfying
`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2` has exactly one Gibbs probability measure on the full
shift. -/
theorem existsUnique_isGibbs_of_oscillation [StandardBorelSpace E]
    (hΦ : Φ.IsAdmissible ρ)
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    ∃! μ : Measure (⊤ : Subshift Γ I E), IsProbabilityMeasure μ ∧
      (gibbsSpecificationWith Γ hΦ).IsGibbs μ := by
  obtain ⟨μ, hμ⟩ := gibbsSet_nonempty_of_oscENNReal (Γ := Γ) hΦ fun D ↦
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ ↦
      ((le_iSup _ i).trans_lt (hosc.trans ENNReal.ofNat_lt_top)).ne)
      (ENNReal.tsum_crossing_le_sum_tsum_card_sub_one_mul Φ.oscENNReal D)
  refine ⟨μ, ⟨inferInstance, Specification.mem_gibbsSet_iff.1 hμ⟩, fun ν ⟨_, hν⟩ ↦ ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (gibbsSet_subsingleton_of_oscillation Γ _ hosc
    (Specification.mem_gibbsSet_iff (μ := ⟨ν, inferInstance⟩).2 hν) hμ)

/-- A weighted sup-norm bound `b` gives existence and uniqueness for an admissible `βΦ`
when `|β| b < 1`. Only interactions involving at least two sites need to be bounded,
since the weight of a singleton is zero. -/
theorem existsUnique_isGibbs_of_weighted_supNorm [StandardBorelSpace E] {b β : ℝ}
    (hΦ : (Φ.smul β).IsAdmissible ρ)
    (hbdd : ∀ B : Finset I, B.Nontrivial → BddAbove (range fun ω ↦ |Φ B ω|))
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)
    (hb : ∀ i : I,
      ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B ≤ b)
    (hβb : |β| * b < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I E), IsProbabilityMeasure μ ∧
      (gibbsSpecificationWith Γ hΦ).IsGibbs μ := by
  refine existsUnique_isGibbs_of_oscillation Γ hΦ ?_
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
        rcases Finset.eq_singleton_or_nontrivial B.property with h | h
        · simp [h]
        rw [oscENNReal_smul, Φ.oscENNReal_eq_ofReal_osc (hbdd B h),
          ← ENNReal.ofReal_mul (abs_nonneg β),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_sub (Finset.one_le_card.2 ⟨i, B.property⟩), Nat.cast_one]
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

section FiniteSpin

variable {S : Type*} {Φ : Potential I S} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [TopologicalSpace S]

omit [DecidableEq I] in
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
  exact existsUnique_isGibbs_of_weighted_supNorm Γ (hΦ.smul β).isAdmissible_count
    (fun B _ ↦ Φ.bddAbove_range_abs_apply B) hsum hb hβb

end FiniteSpin

end TauCeti.Potential
