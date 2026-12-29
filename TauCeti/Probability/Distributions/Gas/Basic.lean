/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.Probability.Distributions.BetaGas.Basic
import Mathlib.Data.EReal.BigOperators
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Independence.InfinitePi

/-!
# The finite Coulomb and Riesz gas

For `N + 1` particles in a finite-dimensional real inner product space, the Hamiltonian is
`½ ∑ᵢ ∑ⱼ≠ᵢ g(xᵢ - xⱼ) + (N + 1) ∑ᵢ V(xᵢ)`, where `g` is the extended-real Riesz gas kernel.
The Gibbs weight is `exp (-β (N + 1)^(-s / d) H)`, its integral is the partition function,
and the Gibbs measure is the corresponding measure normalized by the partition function. It has
unit mass when the partition function is positive and finite, and is zero otherwise.

The Hamiltonian and weight are symmetric in the particle labels. Since coordinate permutations
also preserve volume, the Gibbs measure is exchangeable. In one dimension at exponent zero,
its weight agrees almost everywhere with that of the beta gas for the potential `2V`; the
normalized measures agree when the beta-gas partition function is positive.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, (1.1.5)–(1.1.6)
  and §3.2.
-/

public section

noncomputable section

open MeasureTheory Module Real
open scoped ENNReal

namespace TauCeti

variable {E : Type*}

section Hamiltonian

variable [SeminormedAddGroup E]

/-- The Hamiltonian of `N` particles with interaction exponent `s` and external potential `V`. -/
def gasHamiltonian (s : ℝ) (V : E → ℝ) {N : ℕ} (x : Fin N → E) : EReal :=
  (2⁻¹ : ℝ) * ∑ i, ∑ j, (if i = j then 0 else gasKernel s (x i - x j))
    + ((N : ℝ) * ∑ i, V (x i) : ℝ)

/-- The defining formula for the gas Hamiltonian. -/
theorem gasHamiltonian_def (s : ℝ) (V : E → ℝ) {N : ℕ} (x : Fin N → E) :
    gasHamiltonian s V x =
      (2⁻¹ : ℝ) * ∑ i, ∑ j, (if i = j then 0 else gasKernel s (x i - x j))
        + ((N : ℝ) * ∑ i, V (x i) : ℝ) := (rfl)

/-- Relabelling the particles leaves the Hamiltonian unchanged. -/
@[simp] theorem gasHamiltonian_comp_perm (s : ℝ) (V : E → ℝ) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (x : Fin N → E) :
    gasHamiltonian s V (x ∘ σ) = gasHamiltonian s V x := by
  simp only [gasHamiltonian, Function.comp_apply]
  congr 2
  · calc
      (∑ i, ∑ j, if i = j then 0 else gasKernel s (x (σ i) - x (σ j))) =
          ∑ i, ∑ j, if i = σ j then 0 else gasKernel s (x i - x (σ j)) := by
        simpa only [Equiv.apply_eq_iff_eq] using
          (Equiv.sum_comp σ fun i ↦
            ∑ j, if i = σ j then 0 else gasKernel s (x i - x (σ j)))
      _ = _ := Finset.sum_congr rfl fun i _ ↦
        Equiv.sum_comp σ fun j ↦ if i = j then 0 else gasKernel s (x i - x j)
  · congr 1
    exact Equiv.sum_comp σ fun i ↦ V (x i)

/-- The Hamiltonian is measurable when the potential is measurable. -/
@[fun_prop] theorem measurable_gasHamiltonian [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableSub₂ E] (s : ℝ) {V : E → ℝ}
    (hV : Measurable V) (N : ℕ) :
    Measurable (gasHamiltonian s V : (Fin N → E) → EReal) := by
  classical
  unfold gasHamiltonian
  apply Measurable.add
  · apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases hij : i = j
    · simp only [hij, ite_true]
      fun_prop
    · simp only [hij, ite_false]
      exact (measurable_gasKernel s).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · fun_prop

end Hamiltonian

section Gibbs

variable [SeminormedAddCommGroup E] [Module ℝ E]

/-- The Gibbs weight of `N + 1` particles at inverse temperature `β`. -/
def gasWeight (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) (x : Fin (N + 1) → E) : ℝ≥0∞ :=
  EReal.exp (-(((β * (N + 1 : ℝ) ^ (-s / finrank ℝ E) : ℝ) : EReal) * gasHamiltonian s V x))

/-- The defining formula for the Gibbs weight. -/
theorem gasWeight_def (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) (x : Fin (N + 1) → E) :
    gasWeight s V β N x =
      EReal.exp (-(((β * (N + 1 : ℝ) ^ (-s / finrank ℝ E) : ℝ) : EReal) *
        gasHamiltonian s V x)) := (rfl)

/-- Relabelling the particles leaves the Gibbs weight unchanged. -/
@[simp] theorem gasWeight_comp_perm (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ)
    (σ : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → E) :
    gasWeight s V β N (x ∘ σ) = gasWeight s V β N x := by
  rw [gasWeight, gasWeight, gasHamiltonian_comp_perm]

/-- The Gibbs weight is measurable when the potential is measurable. -/
@[fun_prop] theorem measurable_gasWeight [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableSub₂ E] (s : ℝ) {V : E → ℝ}
    (hV : Measurable V) (β : ℝ) (N : ℕ) :
    Measurable (gasWeight s V β N) := by
  unfold gasWeight
  exact EReal.exp_monotone.measurable.comp
    ((measurable_const.mul (measurable_gasHamiltonian s hV (N + 1))).neg)

end Gibbs

section ConfigurationMeasure

variable [SeminormedAddCommGroup E] [Module ℝ E] [MeasureSpace E]

/-- The partition function of `N + 1` particles. -/
def gasPartitionFunction (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, gasWeight s V β N x

/-- The defining integral for the partition function. -/
theorem gasPartitionFunction_def (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) :
    gasPartitionFunction s V β N = ∫⁻ x, gasWeight s V β N x := (rfl)

/-- The Gibbs measure of `N + 1` particles, normalized by the partition function. It has unit
mass when the partition function is positive and finite, and is zero otherwise. -/
def gasMeasure (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) : Measure (Fin (N + 1) → E) :=
  (gasPartitionFunction s V β N)⁻¹ • volume.withDensity (gasWeight s V β N)

/-- The defining scaled density for the Gibbs measure. -/
theorem gasMeasure_def (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) :
    gasMeasure s V β N =
      (gasPartitionFunction s V β N)⁻¹ • volume.withDensity (gasWeight s V β N) := (rfl)

/-- On a volume-null-measurable set, the Gibbs measure is the integral of the weight over the set,
scaled by the inverse partition function. -/
theorem gasMeasure_apply (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ)
    {A : Set (Fin (N + 1) → E)} (hA : NullMeasurableSet A volume) :
    gasMeasure s V β N A =
      (gasPartitionFunction s V β N)⁻¹ * ∫⁻ x in A, gasWeight s V β N x := by
  rw [gasMeasure_def, smul_apply, smul_eq_mul, withDensity_apply₀ _ hA]

/-- The total mass of the Gibbs measure is the partition function times its inverse. -/
theorem gasMeasure_univ (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) :
    gasMeasure s V β N Set.univ =
      (gasPartitionFunction s V β N)⁻¹ * gasPartitionFunction s V β N := by
  rw [gasMeasure_apply s V β N MeasurableSet.univ.nullMeasurableSet,
    Measure.restrict_univ, gasPartitionFunction_def]

/-- The Gibbs measure vanishes when the partition function is zero. -/
@[simp] theorem gasMeasure_eq_zero_of_gasPartitionFunction_eq_zero (s : ℝ) (V : E → ℝ)
    (β : ℝ) (N : ℕ) (hZ : gasPartitionFunction s V β N = 0) :
    gasMeasure s V β N = 0 := by
  rw [← Measure.measure_univ_eq_zero, gasMeasure_univ, hZ, mul_zero]

/-- The Gibbs measure vanishes when the partition function is infinite. -/
@[simp] theorem gasMeasure_eq_zero_of_gasPartitionFunction_eq_top (s : ℝ) (V : E → ℝ)
    (β : ℝ) (N : ℕ) (hZ : gasPartitionFunction s V β N = ⊤) :
    gasMeasure s V β N = 0 := by
  simp [gasMeasure_def, hZ]

/-- The Gibbs measure is a probability measure exactly when the partition function is
nonzero and finite. -/
theorem isProbabilityMeasure_gasMeasure_iff (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) :
    IsProbabilityMeasure (gasMeasure s V β N) ↔
      gasPartitionFunction s V β N ≠ 0 ∧ gasPartitionFunction s V β N ≠ ⊤ := by
  rw [isProbabilityMeasure_iff, gasMeasure_univ]
  by_cases h0 : gasPartitionFunction s V β N = 0
  · simp [h0]
  by_cases ht : gasPartitionFunction s V β N = ⊤
  · simp [ht]
  simp [h0, ht, ENNReal.inv_mul_cancel h0 ht]

instance instIsZeroOrProbabilityMeasureGasMeasure (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ) :
    IsZeroOrProbabilityMeasure (gasMeasure s V β N) := by
  simpa only [gasMeasure_def, gasPartitionFunction_def, withDensity_apply _ .univ,
    Measure.restrict_univ] using
    (isZeroOrProbabilityMeasureSMul (μ := volume.withDensity (gasWeight s V β N)))

end ConfigurationMeasure

section Exchangeable

variable [SeminormedAddCommGroup E] [Module ℝ E] [MeasureSpace E]
  [SigmaFinite (volume : Measure E)]

/-- Coordinate permutations preserve the Gibbs measure. -/
theorem measurePreserving_comp_perm_gasMeasure (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ)
    (σ : Equiv.Perm (Fin (N + 1))) :
    MeasurePreserving (fun x : Fin (N + 1) → E ↦ x ∘ σ) (gasMeasure s V β N)
      (gasMeasure s V β N) := by
  have h := measurePreserving_comp_perm_withDensity_pi
    (ν := (volume : Measure E)) (f := gasWeight s V β N) (σ := σ)
    (fun x ↦ gasWeight_comp_perm s V β N σ x)
  rw [gasMeasure, volume_pi]
  exact h.smul_measure (gasPartitionFunction s V β N)⁻¹

/-- **Exchangeability**: the Gibbs measure is invariant under every permutation of the
coordinates. -/
@[simp] theorem gasMeasure_map_perm (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ)
    (σ : Equiv.Perm (Fin (N + 1))) :
    (gasMeasure s V β N).map (fun x ↦ x ∘ σ) = gasMeasure s V β N :=
  (measurePreserving_comp_perm_gasMeasure s V β N σ).map_eq

end Exchangeable

section Evaluation

open Finset

variable [SeminormedAddGroup E]

/-- A finite sum in `EReal` of terms different from `⊥` is different from `⊥`. -/
private theorem ereal_sum_ne_bot {ι : Type*} {t : Finset ι} {f : ι → EReal}
    (h : ∀ i ∈ t, f i ≠ ⊥) : ∑ i ∈ t, f i ≠ ⊥ :=
  Finset.sum_induction f (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) h

private theorem gasHamiltonian_eq_pairSum (s : ℝ) (V : E → ℝ) {N : ℕ} {x : Fin N → E}
    (hfinite : ∀ i j, i ≠ j →
      ((gasKernel s (x i - x j)).toReal : EReal) = gasKernel s (x i - x j)) :
    gasHamiltonian s V x =
      ((∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal +
        (N : ℝ) * ∑ i, V (x i) : ℝ) : EReal) := by
  classical
  have hterm (i j : Fin N) :
      (if i = j then (0 : EReal) else gasKernel s (x i - x j)) =
        ((if i = j then (0 : ℝ) else (gasKernel s (x i - x j)).toReal : ℝ) : EReal) := by
    split_ifs with hij
    · exact EReal.coe_zero.symm
    · exact (hfinite i j hij).symm
  rw [gasHamiltonian]
  simp_rw [hterm, ← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  have hdouble :
      (∑ i, ∑ j, if i = j then (0 : ℝ) else (gasKernel s (x i - x j)).toReal) =
        2 * ∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal := by
    calc
      _ = ∑ i, ∑ j ∈ univ.erase i, (gasKernel s (x i - x j)).toReal := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [eq_comm] using
          (Finset.sum_ite_eq_sum_erase (univ : Finset (Fin N)) i
            (fun j ↦ (gasKernel s (x i - x j)).toReal))
      _ = 2 • ∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal :=
        sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ fun i j ↦ by
          rw [← neg_sub (x i) (x j), gasKernel_neg]
      _ = _ := by simp [two_mul]
  rw [hdouble]
  ring

/-- At a collision-free configuration, the Hamiltonian is the sum of the external
field and the sum of the real kernel over increasing pairs. -/
theorem gasHamiltonian_of_injective (s : ℝ) (V : E → ℝ) {N : ℕ} {x : Fin N → E}
    (hx : Function.Injective x) :
    gasHamiltonian s V x =
      ((∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal +
        (N : ℝ) * ∑ i, V (x i) : ℝ) : EReal) :=
  gasHamiltonian_eq_pairSum s V fun _ _ hij ↦
    coe_toReal_gasKernel s (sub_ne_zero.mpr fun h ↦ hij (hx h))

/-- For a negative exponent, the real pair-sum formula holds even at collisions. -/
theorem gasHamiltonian_of_neg {s : ℝ} (hs : s < 0) (V : E → ℝ) {N : ℕ}
    (x : Fin N → E) :
    gasHamiltonian s V x =
      ((∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal +
        (N : ℝ) * ∑ i, V (x i) : ℝ) : EReal) := by
  apply gasHamiltonian_eq_pairSum
  intro i j _
  simp [gasKernel_of_neg hs]

/-- At a collision, the Hamiltonian is infinite for a nonnegative interaction exponent. -/
@[simp] theorem gasHamiltonian_eq_top_of_not_injective {s : ℝ} (hs : 0 ≤ s)
    (V : E → ℝ) {N : ℕ} {x : Fin N → E} (hx : ¬ Function.Injective x) :
    gasHamiltonian s V x = ⊤ := by
  classical
  obtain ⟨i, j, hcoll, hij⟩ := Function.not_injective_iff.mp hx
  let f := fun i j : Fin N ↦ if i = j then (0 : EReal) else gasKernel s (x i - x j)
  have hbot (i j : Fin N) : f i j ≠ ⊥ := by
    dsimp [f]
    split_ifs with hij
    · simp
    · by_cases hc : x i = x j
      · simp [hc, hs]
      · rw [← coe_toReal_gasKernel s (sub_ne_zero.mpr hc)]
        exact EReal.coe_ne_bot _
  have hsum (t : Finset (Fin N)) (i : Fin N) : ∑ j ∈ t, f i j ≠ ⊥ := by
    exact ereal_sum_ne_bot fun j _ ↦ hbot i j
  have hdouble (t : Finset (Fin N)) : ∑ i ∈ t, ∑ j, f i j ≠ ⊥ := by
    exact ereal_sum_ne_bot fun i _ ↦ hsum univ i
  have htop : f i j = ⊤ := by
    simp [f, hij, hcoll, hs]
  have hrow : ∑ j, f i j = ⊤ := by
    rw [← add_sum_erase _ _ (mem_univ j), htop, EReal.top_add_of_ne_bot (hsum _ i)]
  have htotal : ∑ i, ∑ j, f i j = ⊤ := by
    rw [← add_sum_erase _ _ (mem_univ i), hrow, EReal.top_add_of_ne_bot (hdouble _)]
  rw [gasHamiltonian_def, htotal, EReal.coe_mul_top_of_pos (by norm_num), EReal.top_add_coe]

end Evaluation

section WeightEvaluation

open Finset

variable [SeminormedAddCommGroup E] [Module ℝ E]

/-- At a collision-free configuration, the Gibbs weight is the real exponential of the
scaled real Hamiltonian, including the pair interaction and external potential. -/
theorem gasWeight_of_injective (s : ℝ) (V : E → ℝ) (β : ℝ) (N : ℕ)
    {x : Fin (N + 1) → E} (hx : Function.Injective x) :
    gasWeight s V β N x = ENNReal.ofReal (Real.exp
      (-(β * (N + 1 : ℝ) ^ (-s / finrank ℝ E) *
        (∑ i, ∑ j ∈ Ioi i, (gasKernel s (x i - x j)).toReal +
          (N + 1 : ℝ) * ∑ i, V (x i))))) := by
  rw [gasWeight_def, gasHamiltonian_of_injective s V hx]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe]

/-- At a collision, the Gibbs weight vanishes for a nonnegative exponent and positive
inverse temperature. -/
@[simp] theorem gasWeight_eq_zero_of_not_injective {s : ℝ} (hs : 0 ≤ s)
    (V : E → ℝ) {β : ℝ} (hβ : 0 < β) (N : ℕ) {x : Fin (N + 1) → E}
    (hx : ¬ Function.Injective x) : gasWeight s V β N x = 0 := by
  rw [gasWeight_def, gasHamiltonian_eq_top_of_not_injective hs V hx,
    EReal.coe_mul_top_of_pos (mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _))]
  simp

end WeightEvaluation

section LogGas

open Finset

/-- Almost everywhere, the one-dimensional logarithmic Gibbs weight is the beta-gas weight for
`2V`. The weights can differ at collisions when `β < 0`, on the Lebesgue-null collision
diagonal. -/
theorem gasWeight_zero_eq_ofReal_betaGasWeight_ae (V : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    (fun x ↦ gasWeight 0 V β N x) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (Probability.betaGasWeight (N + 1) β (fun t ↦ 2 * V t) x) := by
  rw [volume_pi]
  filter_upwards [Probability.ae_injective_pi fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)] with x hx
  rw [gasWeight_of_injective 0 V β N hx]
  simp only [neg_zero, zero_div, Real.rpow_zero, mul_one,
    toReal_gasKernel_zero, Finset.sum_neg_distrib, Real.norm_eq_abs]
  have harg :
      -(β * (-∑ i, ∑ j ∈ Ioi i, Real.log |x i - x j| +
        (N + 1 : ℝ) * ∑ i, V (x i))) =
        Real.log (Probability.betaGasWeight (N + 1) β (fun t ↦ 2 * V t) x) := by
    rw [Probability.log_betaGasWeight_of_injective (N + 1) β (fun t ↦ 2 * V t) hx]
    simp_rw [← Finset.mul_sum]
    push_cast
    ring
  rw [harg, Real.exp_log (Probability.betaGasWeight_pos (N + 1) β (fun t ↦ 2 * V t) hx)]

/-- The partition function of the one-dimensional logarithmic gas is the nonnegative real
partition function of the beta gas for `2V`, whenever the latter is positive. -/
theorem gasPartitionFunction_zero_eq_ofReal_betaGasPartitionFunction
    (V : ℝ → ℝ) (β : ℝ) (N : ℕ)
    (hZ : 0 < Probability.betaGasPartitionFunction (N + 1) β (fun t ↦ 2 * V t)) :
    gasPartitionFunction 0 V β N =
      ENNReal.ofReal (Probability.betaGasPartitionFunction (N + 1) β (fun t ↦ 2 * V t)) := by
  rw [gasPartitionFunction_def, Probability.ofReal_betaGasPartitionFunction _ _ _
    ((Probability.betaGasPartitionFunction_pos_iff _ _ _).mp hZ)]
  exact lintegral_congr_ae (gasWeight_zero_eq_ofReal_betaGasWeight_ae V β N)

/-- **Agreement with beta ensembles**: in dimension one and at exponent zero, the Gibbs measure
with potential `V` is the beta-gas measure with potential `2V`, provided the beta-gas partition
function is positive. -/
theorem gasMeasure_eq_betaGasMeasure (V : ℝ → ℝ) (β : ℝ) (N : ℕ)
    (hZ : 0 < Probability.betaGasPartitionFunction (N + 1) β (fun t ↦ 2 * V t)) :
    gasMeasure 0 V β N = Probability.betaGasMeasure (N + 1) β (fun t ↦ 2 * V t) := by
  rw [gasMeasure_def, gasPartitionFunction_zero_eq_ofReal_betaGasPartitionFunction V β N hZ,
    withDensity_congr_ae (gasWeight_zero_eq_ofReal_betaGasWeight_ae V β N),
    Probability.betaGasMeasure_eq_inv_smul_withDensity _ _ _ hZ]

end LogGas

end TauCeti
