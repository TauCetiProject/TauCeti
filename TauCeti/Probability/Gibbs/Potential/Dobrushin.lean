/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Dobrushin's condition for the specification of a potential

For an absolutely summable potential `Φ` over a finite spin space, Dobrushin's interdependence
coefficient `c_{ij}` of its Gibbsian specification is at most half the summed oscillations
`δ(Φ_B) = sup |Φ_B(ω) - Φ_B(η)|` of the energies of the sets containing both `i` and `j`:
`c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)` (`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`). The law of
the spin at `i` under the single-site kernel at `i` is the Boltzmann law of the energies
`H_{i}(ω^s)` of the configurations `ω^s` equal to `ω` except for the spin `s` at `i`; changing `ω`
at `j` moves each of these energies by at most `δ = ∑_{B ∋ i, j} δ(Φ_B)`, and a Boltzmann law moves
by at most `δ / 2` in total variation when its energies move by at most `δ`
(`TauCeti.abs_sum_exp_div_sub_sum_exp_div_le`). Since `c_{ii} = 0`, summing over `j` counts each set
`B ∋ i` once for each of its other `|B| - 1` sites
(`TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`), provided the weighted oscillation
series `∑_{B ∋ i} (|B| - 1) δ(Φ_B)` is summable.

At high temperature this gives uniqueness of the Gibbs measure: if
the weighted sup-norm series `∑_{B ∋ i} (|B| - 1) ‖Φ_B‖∞` is summable and bounded by a
uniform `b` at every site, and `2 |β| b < 1`, then `δ(βΦ_B) ≤ 2 |β| ‖Φ_B‖∞`
gives `∑_j c_{ij} ≤ |β| b < 1`, and Dobrushin's uniqueness theorem applies to the potential `βΦ`
(`TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`).

## Main statements

* `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le`: the Boltzmann probabilities of an event for two
  families of energies that differ by at most `δ` differ by at most `δ / 2`.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`: `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`.
* `TauCeti.Potential.dobrushinCoeff_gibbsKernel_self`: `c_{ii} = 0`.
* `TauCeti.Potential.tsum_dobrushinCoeff_gibbsKernel_le`:
  `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, assuming the weighted oscillation series
  is summable at `i`.
* `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`: uniqueness of the Gibbs measure
  of `βΦ` when the weighted sup-norm series is summable at every site, each sum is at most
  a uniform real bound `b`, and `2 |β| b < 1`.

## Implementation notes

When both an event `A` and its complement are nonempty, its Boltzmann probability with energies
`-f` is the sigmoid of `log ∑_{s ∈ A} exp (f s) - log ∑_{s ∉ A} exp (f s)`; both logarithms
move by at most `δ`, and the sigmoid is `1/4`-Lipschitz (`Real.lipschitzWith_sigmoid`).
The empty and full events have probabilities `0` and `1` and are handled directly.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (8.8) and Example (8.13).
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (2017), Section 6.5.

The single-site estimate is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`
(`dobrushinCoeff_gibbsKernel_le`, `tsum_neighborOscillation`,
`gibbsSet_subsingleton_of_oscillation`), rewritten for main's Gibbsian specification and with the
log-odds estimate replaced by the Lipschitz bound of the sigmoid.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

/-- **Boltzmann probabilities under a change of energies.** If two families of energies `-f` and
`-g` on a nonempty finite set differ by at most `δ`, then the Boltzmann probabilities
`∑_{s ∈ A} exp (f s) / ∑_s exp (f s)` and `∑_{s ∈ A} exp (g s) / ∑_s exp (g s)` of every event `A`
differ by at most `δ / 2`. -/
theorem abs_sum_exp_div_sub_sum_exp_div_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    {δ : ℝ} (h : ∀ s, |f s - g s| ≤ δ) (A : Finset ι) :
    |(∑ s ∈ A, Real.exp (f s)) / ∑ s, Real.exp (f s) -
        (∑ s ∈ A, Real.exp (g s)) / ∑ s, Real.exp (g s)| ≤ δ / 2 := by
  classical
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h (Classical.arbitrary ι))
  -- On a nonempty set, the logarithms of the sums of the weights differ by at most `δ`.
  have hlog (B : Finset ι) (hB : B.Nonempty) :
      |Real.log (∑ s ∈ B, Real.exp (f s)) - Real.log (∑ s ∈ B, Real.exp (g s))| ≤ δ := by
    have hle {f g : ι → ℝ} (hfg : ∀ s, f s ≤ g s + δ) :
        Real.log (∑ s ∈ B, Real.exp (f s)) ≤ Real.log (∑ s ∈ B, Real.exp (g s)) + δ := by
      rw [← Real.log_exp δ, ← Real.log_mul (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hB).ne'
        (Real.exp_pos δ).ne', Finset.sum_mul]
      refine Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hB)
        (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (hfg s)
    rw [abs_le]
    constructor
    · linarith [hle (f := g) (g := f) fun s ↦ by linarith [(abs_le.1 (h s)).1]]
    · linarith [hle (f := f) (g := g) fun s ↦ by linarith [(abs_le.1 (h s)).2]]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using (by linarith : (0 : ℝ) ≤ δ / 2)
  rcases Aᶜ.eq_empty_or_nonempty with hAc | hAc
  · rw [(Finset.compl_eq_empty_iff A).1 hAc,
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne']
    simpa using (by linarith : (0 : ℝ) ≤ δ / 2)
  -- The Boltzmann probability of `A` is the sigmoid of the log-odds of `A`.
  have hσ (F : ι → ℝ) : (∑ s ∈ A, Real.exp (F s)) / ∑ s, Real.exp (F s) =
      Real.sigmoid (Real.log (∑ s ∈ A, Real.exp (F s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (F s))) := by
    have hX := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hA
    have hY := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hAc
    rw [← Real.log_div hX.ne' hY.ne', Real.sigmoid_log (div_pos hX hY),
      ← Finset.sum_add_sum_compl A]
    field_simp
    ring
  rw [hσ f, hσ g]
  have hL := Real.lipschitzWith_sigmoid.dist_le_mul
    (Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (f s)))
    (Real.log (∑ s ∈ A, Real.exp (g s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at hL
  refine hL.trans ?_
  have h₁ := hlog A hA
  have h₂ := hlog Aᶜ hAc
  have h₃ := abs_sub (Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ A, Real.exp (g s)))
    (Real.log (∑ s ∈ Aᶜ, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))
  rw [show ∀ a b c d : ℝ, a - c - (b - d) = a - b - (c - d) from fun _ _ _ _ ↦ by ring] at h₃
  linarith

namespace Potential

variable {I S : Type*} {Φ : Potential I S}

section SingleSite

variable [MeasurableSpace S] [MeasurableSingletonClass S]

variable (Φ) in
/-- **The single-site Gibbs law.** Under `γ_{i}(· | ω)`, the spin at `i` lies in `A` with the
Boltzmann probability `∑_{s ∈ A} exp (-H_{i}(ω^s)) / ∑_s exp (-H_{i}(ω^s))`, where
`ω^s = Function.update ω i s`. -/
theorem gibbsDistribution_singleton_setOf_mem [Fintype S] [DecidableEq I] (i : I) (ω : I → S)
    (A : Finset S) :
    Φ.gibbsDistribution {i} ω {x | x i ∈ A} = ENNReal.ofReal
      ((∑ s ∈ A, Real.exp (-Φ.hamiltonian {i} (update ω i s))) /
        ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s))) := by
  have hZ : Φ.partitionFunction {i} ω = ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s)) := by
    rw [partitionFunction_eq_sum_updateFinset]
    exact Fintype.sum_equiv (Equiv.funUnique ({i} : Finset I) S) _ _ fun ζ ↦ by
      rw [updateFinset_singleton]
      rfl
  have hA : MeasurableSet {x : I → S | x i ∈ A} :=
    A.measurableSet.preimage (measurable_pi_apply i)
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_apply' _ _ hA,
    ← partitionFunction_def, Finset.sum_toFinset_setOf_forall_notMem_eq, Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    ← Finset.sum_indicator_subset _ (Finset.subset_univ A)]
  refine Fintype.sum_equiv (Equiv.funUnique ({i} : Finset I) S) _ _ fun ζ ↦ ?_
  rw [updateFinset_singleton]
  change _ = (A : Set S).indicator _ (ζ default)
  generalize ζ default = s
  by_cases hs : s ∈ A
  · simp [hs, hZ]
  · simp [hs]

end SingleSite

section Dobrushin

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- **Dobrushin's coefficient of the specification of a potential**: `c_{ij}` is at most half
the summed oscillations of the energies of the sets containing both `i` and `j`. -/
theorem dobrushinCoeff_gibbsKernel_le (hΦ : Φ.IsAbsSummable) (i j : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j ≤
      ENNReal.ofReal ((1 / 2) * ∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, Φ.osc B) := by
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
    refine hΦ.abs_hamiltonian_sub_le_tsum_osc {i}
      (fun B _ ↦ Φ.bddAbove_range_abs_apply B) fun k hk ↦ ?_
    by_cases hki : k = i
    · simp [hki]
    · simp [update_of_ne hki, hωω' k hk]
  rw [hA, gibbsKernel_apply_preimage, gibbsKernel_apply_preimage,
    gibbsDistribution_singleton_setOf_mem, gibbsDistribution_singleton_setOf_mem,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((abs_sum_exp_div_sub_sum_exp_div_le hH _).trans ?_)
  linarith

/-- The single-site kernel at `i` does not see the spin at `i` of the boundary condition, so
`c_{ii} = 0`. -/
theorem dobrushinCoeff_gibbsKernel_self (hΦ : Φ.IsAbsSummable) (i : I) :
    dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i i = 0 := by
  refine le_antisymm (dobrushinCoeff_le fun ω ω' h A _ ↦ ?_) bot_le
  have hA : {x : (⊤ : Subshift Γ I S) | x.val i ∈ A} = Subtype.val ⁻¹' {x : I → S | x i ∈ A} :=
    rfl
  rw [hA, gibbsKernel_apply_preimage, gibbsKernel_apply_preimage,
    Φ.gibbsDistribution_congr (η := ω'.val) fun k hk ↦ h k (by simpa using hk)]
  simp

/-- **Dobrushin's row sums for a potential**: `∑_j c_{ij} ≤ ½ ∑_{B ∋ i} (|B| - 1) δ(Φ_B)`, since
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
    · simp [dobrushinCoeff_gibbsKernel_self]
    refine (dobrushinCoeff_gibbsKernel_le Γ hΦ i j).trans (le_of_eq ?_)
    have hs : Summable fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ (1 / 2) * Φ.osc B :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by norm_num) (Φ.osc_nonneg _))
        (fun B ↦ (by linarith [Φ.osc_le_two_mul_supNorm B] : (1 / 2) * Φ.osc B ≤ Φ.supNorm B))
        ((Φ.isAbsSummable_iff.1 hΦ i).comp_injective (Set.inclusion_injective
          (s := {B : Finset I | i ∈ B ∧ j ∈ B}) (t := {B : Finset I | i ∈ B}) fun _ hB ↦ hB.1))
    rw [← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by norm_num) (Φ.osc_nonneg _)) hs]
    rw [show (∑' B : {B : Finset I // i ∈ B ∧ j ∈ B}, ENNReal.ofReal ((1 / 2) * Φ.osc B)) =
        ∑' B, {B : Finset I | i ∈ B ∧ j ∈ B}.indicator e B
        from tsum_subtype {B : Finset I | i ∈ B ∧ j ∈ B} e,
      show (∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0) =
        ∑' B, {B : Finset I | i ∈ B}.indicator (fun B ↦ if j ∈ B.erase i then e B else 0) B
        from tsum_subtype {B : Finset I | i ∈ B} fun B ↦ if j ∈ B.erase i then e B else 0]
    refine tsum_congr fun B ↦ ?_
    by_cases hi : i ∈ B <;> by_cases hjB : j ∈ B <;> simp [hi, hjB, hij]
  calc ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ hΦ Λ)) i j
      ≤ ∑' j, ∑' B : {B : Finset I // i ∈ B}, if j ∈ (B : Finset I).erase i then e B else 0 :=
        tsum_le_tsum hj
    _ = ∑' B : {B : Finset I // i ∈ B}, ((B : Finset I).erase i).card * e B := by
        rw [tsum_comm]
        refine tsum_congr fun B ↦ ?_
        rw [tsum_eq_sum (s := (B : Finset I).erase i) fun j hj ↦ ite_eq_right hj,
          Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg _ (hsum.mul_left _)]
        · refine tsum_congr fun B ↦ ?_
          have hc : (((B : Finset I).card : ℝ) - 1) = ((B : Finset I).erase i).card := by
            rw [← Finset.card_erase_add_one B.property]
            push_cast
            ring
          rw [hc, mul_left_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        · intro B
          have : (1 : ℝ) ≤ (B : Finset I).card := by
            exact_mod_cast Finset.card_pos.2 ⟨i, B.property⟩
          have := Φ.osc_nonneg B
          have : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 := by linarith
          positivity

/-- **Uniqueness of the Gibbs measure at high temperature.** Let `Φ` be an absolutely summable
potential over a finite spin space. Assume the weighted sup-norm series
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
  have hrow (i : I) : ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(gibbsKernel Γ (hΦ.smul β) Λ)) i j ≤
      ENNReal.ofReal (|β| * b) := by
    have hc (B : {B : Finset I // i ∈ B}) : (0 : ℝ) ≤ ((B : Finset I).card : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (B : Finset I).card := by
        exact_mod_cast Finset.card_pos.2 ⟨i, B.property⟩
      linarith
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

end Dobrushin

end Potential

end TauCeti
