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

The criterion for the potential `βΦ` is `|β| sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2`, which holds at
high temperature, that is for small `|β|`, if the supremum is finite. For a standard Borel spin
space and a finite nonzero a priori measure, an admissible potential satisfying the criterion
also has a Gibbs measure if each one-site energy is bounded. Indeed, the oscillations control
the deviations from the energies at a fixed configuration, where admissibility gives summability.

## Main results

* `TauCeti.Potential.dobrushin_of_oscillation`: under the criterion, the specification is uniformly
  quasilocal and satisfies Dobrushin's condition.
* `TauCeti.Potential.gibbsSet_subsingleton_of_oscillation`: under the criterion, there is at most
  one Gibbs measure.
* `TauCeti.Potential.gibbsSet_subsingleton_smul`: the same for the potential `βΦ`.
* `TauCeti.Potential.existsUnique_isGibbs_of_oscillation`: existence and uniqueness of the Gibbs
  measure under the criterion and the additional existence hypotheses above.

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

section SigmaFinite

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

end SigmaFinite

omit [DecidableEq I] [Countable I] [TopologicalSpace E] [MeasurableSpace E] in
private theorem bddAbove_and_isAbsSummable_of_oscillation (η : I → E)
    (hs : ∀ i, Summable fun B : {B : Finset I // i ∈ B} ↦ Φ B η)
    (hself : ∀ i, BddAbove (range fun ω ↦ |Φ {i} ω|))
    (hfin : ∀ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B ≠ ∞) :
    (∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) ∧ Φ.IsAbsSummable := by
  classical
  let w (B : Finset I) := ((B.card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B
  have bound (i : I) (B : {B : Finset I // i ∈ B}) (hne : B.val ≠ {i}) (ω : I → E) :
      |Φ B ω| ≤ (w B).toReal + |Φ B η| := by
    have hc : 2 ≤ B.val.card := by
      by_contra! h
      exact hne (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr B.property) (by simpa using Nat.le_of_lt_succ h)).symm
    have hw : w B ≠ ∞ :=
      ne_top_of_le_ne_top (hfin i) (le_tsum (fun C : {C : Finset I // i ∈ C} ↦ w C) B)
    have hosc : Φ.oscENNReal B ≤ w B :=
      le_mul_of_one_le_left' (Nat.one_le_cast.mpr (by omega))
    calc
      |Φ B ω| = |Φ B ω - Φ B η + Φ B η| := by rw [sub_add_cancel]
      _ ≤ |Φ B ω - Φ B η| + |Φ B η| := abs_add_le _ _
      _ ≤ _ := add_le_add_left ((ENNReal.ofReal_le_iff_le_toReal hw).mp
        ((Φ.ofReal_abs_sub_le_oscENNReal B ω η).trans hosc)) _
  constructor
  · intro B
    obtain rfl | ⟨i, hi⟩ := B.eq_empty_or_nonempty
    · exact ⟨0, forall_mem_range.mpr fun ω ↦ by simp⟩
    by_cases h : B = {i}
    · exact h ▸ hself i
    exact ⟨_, forall_mem_range.mpr (bound i ⟨B, hi⟩ h)⟩
  rw [isAbsSummable_iff]
  intro i
  refine ((ENNReal.summable_toReal (hfin i)).add (hs i).abs).of_norm_bounded_eventually ?_
  refine (Filter.eventually_cofinite_ne (⟨{i}, by simp⟩ : {B : Finset I // i ∈ B})).mono
    fun B hB ↦ ?_
  rw [Real.norm_of_nonneg (Φ.supNorm_nonneg B)]
  exact Φ.supNorm_le (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (bound i B fun h ↦ hB (Subtype.ext h))

/-- **Existence and uniqueness from the oscillations.** Over a standard Borel spin space with a
finite nonzero a priori measure, an admissible potential with bounded one-site energies and
`sup_i ∑_{B ∋ i} (|B| - 1) δ(Φ_B) < 2` has exactly one Gibbs probability measure on the full
shift. -/
theorem existsUnique_isGibbs_of_oscillation [StandardBorelSpace E] [IsFiniteMeasure ρ]
    (hΦ : Φ.IsAdmissible ρ) (hself : ∀ i, BddAbove (range fun ω ↦ |Φ {i} ω|))
    (hosc : ⨆ i, ∑' B : {B : Finset I // i ∈ B},
      (((B : Finset I).card - 1 : ℕ) : ℝ≥0∞) * Φ.oscENNReal B < 2) :
    ∃! μ : Measure (⊤ : Subshift Γ I E), IsProbabilityMeasure μ ∧
      (gibbsSpecificationWith Γ hΦ).IsGibbs μ := by
  obtain ⟨e⟩ := Measure.nonempty_of_neZero ρ
  let η : I → E := fun _ ↦ e
  have hs (i : I) : Summable fun B : {B : Finset I // i ∈ B} ↦ Φ B η := by
    exact (hΦ.summable {i} η).comp_injective
      (i := fun B : {B : Finset I // i ∈ B} ↦ ⟨B.val, by simp⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  obtain ⟨hbdd, hsum⟩ := bddAbove_and_isAbsSummable_of_oscillation η hs hself fun i ↦
    ((le_iSup _ i).trans_lt (hosc.trans ENNReal.ofNat_lt_top)).ne
  obtain ⟨μ, hμ⟩ := gibbsSet_nonempty (Γ := Γ) Φ ρ hΦ.measurable hbdd hsum
  refine ⟨μ, ⟨inferInstance, Specification.mem_gibbsSet_iff.1 hμ⟩, fun ν ⟨_, hν⟩ ↦ ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (gibbsSet_subsingleton_of_oscillation Γ _ hosc
    (Specification.mem_gibbsSet_iff (μ := ⟨ν, inferInstance⟩).2 hν) hμ)

end TauCeti.Potential
