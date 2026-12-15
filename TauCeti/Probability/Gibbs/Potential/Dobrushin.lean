/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Softmax.Lipschitz
import Mathlib.Data.Finset.CastCard

/-!
# Dobrushin's condition for the specification of a potential

On the full shift over a countable site type `I`, for an absolutely summable potential `Φ`
over a finite spin space, Dobrushin's interdependence
coefficient `c_{ij}` of its Gibbsian specification is at most half the summed oscillations
`δ(Φ_B) = sup |Φ_B(ω) - Φ_B(η)|` of the energies of the sets containing both `i` and `j`:
`c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)` (`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`). The law of
the spin at `i` under the single-site kernel at `i` is the Boltzmann law of the energies
`H_{i}(ω^s)` of the configurations `ω^s` equal to `ω` except for the spin `s` at `i`; changing `ω`
at `j` moves each of these energies by at most `δ = ∑_{B ∋ i, j} δ(Φ_B)`, and a Boltzmann law moves
by at most `tanh (δ / 2) ≤ δ / 2` in total variation when its energies move by at most `δ`
(the imported `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le_tanh`), which gives the sharper bound
`c_{ij} ≤ tanh (½ ∑_{B ∋ i, j} δ(Φ_B))` (`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`).
The imported identity `TauCeti.Specification.dobrushinCoeff_self` gives `c_{ii} = 0`, so summing
over `j` counts each set `B ∋ i` once for each of its other `|B| - 1` sites
(`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`), provided the weighted oscillation
series `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is summable.

For nonempty finite discrete spins and an absolutely summable potential, at high temperature
this gives existence and uniqueness of the Gibbs measure on the full shift: if
the weighted sup-norm series `∑_{B ∋ i} (|B| - 1) ‖Φ_B‖∞` is summable and bounded by a
uniform `b` at every site, and `2 |β| b < 1`, then `δ(βΦ_B) ≤ 2 |β| ‖Φ_B‖∞`
gives `∑_j c_{ij} ≤ |β| b < 1`, and Dobrushin's uniqueness theorem applies to the potential `βΦ`
on the full shift
(`TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`).

## Main statements

* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh`:
  `c_{ij} ≤ tanh (½ ∑_{B ∋ i, j} δ(Φ_B))`.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`: `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.
* `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`:
  `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, assuming the weighted oscillation series
  is summable at `i`.
* `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`: uniqueness of the Gibbs measure
  on the full shift for nonempty finite discrete spins and an absolutely summable potential
  `Φ`, when the weighted sup-norm series is summable at every site, each sum is at most
  a uniform real bound `b`, and `2 |β| b < 1`.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (8.8) and Example (8.13).
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (2017), Section 6.5.

The single-site estimate is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`dobrushinCoeff_gibbsKernel_le`, `tsum_neighborOscillation`,
`gibbsSet_subsingleton_of_oscillation`), rewritten for `TauCeti.Potential.gibbsSpecification` and
with the
log-odds estimate replaced by the Lipschitz bound of the sigmoid.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

namespace Potential

variable {I S : Type*} {Φ : Potential I S}

section Dobrushin

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **Dobrushin's coefficient of the specification of a potential on the full shift, sharp
form**: `c_{ij}` is at most the hyperbolic tangent of half the summed oscillations of the energies
of the sets containing both `i` and `j`. -/
theorem dobrushinCoeff_gibbsKernel_le_tanh (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal (Real.tanh ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B)) := by
  classical
  have := Fintype.ofFinite S
  refine dobrushinCoeff_le fun ω ω' hωω' A _ ↦ ?_
  have : Nonempty S := ⟨ω.val i⟩
  have hA : {x : (⊤ : Subshift Γ I S) | x.val i ∈ A} =
      Subtype.val ⁻¹' {x : I → S | x i ∈ A.toFinset} := by
    ext
    simp
  -- The singleton `{i}` meets exactly the sets containing `i`.
  have hT : ∑' B : {B : Finset I // ¬Disjoint B {i} ∧ j ∈ B}, Φ.osc B =
      ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B :=
    (Equiv.subtypeEquivRight (p := fun B : Finset I ↦ ¬Disjoint B {i} ∧ j ∈ B)
      (q := fun B ↦ i ∈ B ∧ j ∈ B) fun B ↦ by simp [Finset.disjoint_singleton_right]).tsum_eq
      fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ Φ.osc B
  have hH (s : S) : |-Φ.hamiltonian {i} (update ω.val i s) -
      -Φ.hamiltonian {i} (update ω'.val i s)| ≤
        ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B := by
    rw [neg_sub_neg, ← hT]
    refine abs_hamiltonian_sub_le_tsum_osc {i} (hΦ.summable_supNorm {i})
      (fun B _ ↦ Φ.bddAbove_range_abs_apply B) fun k hk ↦ ?_
    by_cases hki : k = i
    · simp [hki]
    · simp [update_of_ne hki, hωω' k hk]
  rw [hA, gibbsKernel_apply_preimage, gibbsKernel_apply_preimage,
    gibbsDistribution_singleton_apply_setOf_mem _ _ _ _ A.toFinset.measurableSet,
    gibbsDistribution_singleton_apply_setOf_mem _ _ _ _ A.toFinset.measurableSet,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((abs_sum_exp_div_sub_sum_exp_div_le_tanh
    (fun s ↦ abs_le.1 (hH s)) _).trans_eq ?_)
  congr 1
  ring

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
series on the right is assumed summable. -/
theorem tsum_dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i : I)
    (hsum : Summable fun B : {B : Finset I // i ∈ B} ↦ (((B : Finset I).card : ℝ) - 1) * Φ.osc B) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal
        ((1 / 2) * ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.osc B) := by
  classical
  set e : Finset I → ℝ≥0∞ := fun B ↦ ENNReal.ofReal ((1 / 2) * Φ.osc B)
  -- The coefficient `c_{ij}` is at most the sum of `e B` over the sets `B ∋ i` with `j ∈ B \ {i}`.
  have hj (j : I) : dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0 := by
    obtain rfl | hij := eq_or_ne j i
    · have hdiag := Specification.dobrushinCoeff_self (gibbsSpecification Γ hΦ) j
      simp only [gibbsSpecification_kernel] at hdiag
      rw [hdiag]
      exact bot_le
    refine (dobrushinCoeff_gibbsKernel_le Γ hΦ i j).trans (le_of_eq ?_)
    have hs : Summable fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ (1 / 2) * Φ.osc B :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by norm_num) (Φ.osc_nonneg _))
        (fun B ↦ (by linarith [Φ.osc_le_two_mul_supNorm B] : (1 / 2) * Φ.osc B ≤ Φ.supNorm B))
        ((Φ.isAbsSummable_iff.1 hΦ i).comp_injective (Set.inclusion_injective
          (s := {B : Finset I | i ∈ B ∧ j ∈ B}) (t := {B : Finset I | i ∈ B}) fun _ hB ↦ hB.1))
    rw [← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by norm_num) (Φ.osc_nonneg _)) hs]
    calc
      _ = ∑' B, {B : Finset I | i ∈ B ∧ j ∈ B}.indicator e B :=
        tsum_subtype {B : Finset I | i ∈ B ∧ j ∈ B} e
      _ = ∑' B, {B : Finset I | i ∈ B}.indicator
          (fun B ↦ if j ∈ B.erase i then e B else 0) B := by
        refine tsum_congr fun B ↦ ?_
        by_cases hi : i ∈ B <;> by_cases hjB : j ∈ B <;> simp [hi, hjB, hij]
      _ = _ := (tsum_subtype {B : Finset I | i ∈ B}
        (fun B ↦ if j ∈ B.erase i then e B else 0)).symm
  calc ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j
      ≤ ∑' j, ∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0 :=
        tsum_le_tsum hj
    _ = ∑' B : {B : Finset I // i ∈ B}, ((B : Finset I).erase i).card * e B := by
        rw [tsum_comm]
        refine tsum_congr fun B ↦ ?_
        have hcount (F : Finset I) : (∑' j, if j ∈ F then e B else 0) = F.card * e B := by
          rw [tsum_eq_sum (s := F) fun j hj ↦ ite_eq_right hj]
          simp
        exact hcount _
    _ = _ := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg _ (hsum.mul_left _)]
        · refine tsum_congr fun B ↦ ?_
          have hc := (Finset.cast_card_erase_of_mem (R := ℝ) B.property).symm
          rw [hc, mul_left_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        · intro B
          exact mul_nonneg (by norm_num) (mul_nonneg
            (sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨i, B.property⟩)))
            (Φ.osc_nonneg _))

end Dobrushin

section HighTemperature

variable [Finite S] [MeasurableSpace S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **Uniqueness of the Gibbs measure at high temperature.** Let `Φ` be an absolutely summable
potential on the full shift over countably many sites with nonempty finite discrete spins. Assume
the weighted sup-norm series
`∑_{B ∋ i} (|B| - 1) ‖Φ_B‖∞` is summable at every site, with each sum at most a uniform
real bound `b`. If `2 |β| b < 1`, the potential `βΦ` has exactly one Gibbs probability measure. -/
theorem existsUnique_isGibbs_of_highTemperature [Nonempty S] [DiscreteMeasurableSpace S]
    [DiscreteTopology S] (hΦ : Φ.IsAbsSummable) {b β : ℝ}
    (hsum : ∀ i : I, Summable fun B : {B : Finset I // i ∈ B} ↦
      (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B)
    (hb : ∀ i : I,
      ∑' B : {B : Finset I // i ∈ B}, (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B ≤ b)
    (hβb : 2 * |β| * b < 1) :
    ∃! μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ (hΦ.smul β)).IsGibbs μ := by
  classical
  have hrow (i : I) : ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ (hΦ.smul β) Λ)) i j ≤
      ENNReal.ofReal (|β| * b) := by
    have hc (B : {B : Finset I // i ∈ B}) : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 :=
      sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨i, B.property⟩))
    have hle (B : {B : Finset I // i ∈ B}) :
        (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B ≤
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) := by
      have := hc B
      have := abs_nonneg β
      calc (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B
          ≤ (((B : Finset I).card : ℝ) - 1) * (|β| * (2 * Φ.supNorm B)) := by
            rw [osc_smul]
            gcongr
            exact Φ.osc_le_two_mul_supNorm B
        _ = _ := by ring
    have hs := ((hsum i).mul_left (2 * |β|)).of_nonneg_of_le
      (fun B ↦ mul_nonneg (hc B) ((Φ.smul β).osc_nonneg B)) hle
    refine (tsum_dobrushinCoeff_gibbsKernel_le Γ (hΦ.smul β) i hs).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc (1 / 2) * ∑' B : {B : Finset I // i ∈ B},
          (((B : Finset I).card : ℝ) - 1) * (Φ.smul β).osc B
        ≤ (1 / 2) * ∑' B : {B : Finset I // i ∈ B},
          2 * |β| * ((((B : Finset I).card : ℝ) - 1) * Φ.supNorm B) := by
          exact mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle ((hsum i).mul_left _))
            (by norm_num)
      _ = |β| * ∑' B : {B : Finset I // i ∈ B},
          (((B : Finset I).card : ℝ) - 1) * Φ.supNorm B := by
          rw [tsum_mul_left]
          ring
      _ ≤ |β| * b := by
          gcongr
          exact hb i
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (isQuasilocal_gibbsSpecification Γ (hΦ.smul β)) ?_
  simp only [gibbsSpecification_kernel]
  exact (iSup_le hrow).trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))

end HighTemperature

end Potential

end TauCeti
