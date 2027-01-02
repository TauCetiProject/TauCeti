/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Ising.Basic
public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.BigOperators.Finset.SymmDiff
import TauCeti.Algebra.Order.Pi
import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.Distributions.Rademacher.Int

/-!
# The random current representation of the Ising model

Expanding the Boltzmann weight `exp (∑ J_{xy} σ_x σ_y)` of the Ising model into powers of the
couplings and averaging over the spins gives, for every set `A` of sites, the *random current
representation* `∫ σ_A exp (-H_J) dρ^{⊗V} = ∑_{∂n = A} w_J(n)`: the sum of the weights of the
currents `n` with sources `A`. Here `σ_A = ∏_{x ∈ A} σ_x`, and `ρ` is the Ising single-site measure
`½ (δ₋₁ + δ₁)`. So the partition function is the sum over the currents without sources, and the
correlation `⟨σ_A⟩` is a quotient of two such sums. The series converge absolutely for every
coupling. For a ferromagnetic coupling all their terms are nonnegative, which gives Griffiths' first
inequality `0 ≤ ⟨σ_A⟩`.

## Main declarations

* `hasSum_currentWeight`: the weights of all currents sum to `∏_{{x,y}} exp J_{xy}`.
* `TauCeti.LatticeFieldTheory.sourcePartitionFunction J D`: the sum `Z_D` of the weights of the
  currents with sources `D`.
* `randomCurrent_representation`: the random current representation, as a convergent series;
  `integral_prod_mul_exp_neg_hamiltonian` is the same with `sourcePartitionFunction`.
* `integral_prod_gibbsMeasure_rademacherMeasure`: `⟨σ_A⟩ = Z_A / Z_∅`. For two sites, equal or not,
  `⟨σ_x σ_y⟩ = Z_{{x} ∆ {y}} / Z_∅` (`integral_mul_gibbsMeasure_rademacherMeasure`).
* `integral_prod_gibbsMeasure_rademacherMeasure_nonneg`: Griffiths' first inequality for Ising
  spins.
* `one_le_sourcePartitionFunction_empty`: `1 ≤ Z_∅` for a ferromagnetic coupling.
* `tsum_mul_ofReal_currentWeight_ne_zero_le`: removing one unit of current from a pair `e` with
  `J_e ≥ 0` bounds a sum of `G(n) max(w_J(n), 0)`, `G ≥ 0`, over the currents that are nonzero on
  `e` by `J_e` times such a sum with shifted sources.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (3.1)–(3.5).
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal symmDiff

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

/-! ### Summability of the weights -/

/-- **The weights of the currents sum to `∏_{{x,y}} exp J_{xy}`**, for every coupling. -/
theorem hasSum_currentWeight (J : Sym2 V → ℝ) :
    HasSum (currentWeight J) (∏ e : Edge V, Real.exp (J e)) := by
  have hexp (e : Edge V) :
      HasSum (fun k : ℕ ↦ J e ^ k / (k.factorial : ℝ)) (Real.exp (J e)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (J e)
  -- stated without the expected type, whose unification is slow
  have h := hasSum_prod_of_summable_norm (R := ℝ) hexp
    fun e ↦ (Real.summable_pow_div_factorial (J e)).norm
  simpa only [← currentWeight_def] using h

/-- The weights of the currents are summable. -/
theorem summable_currentWeight (J : Sym2 V → ℝ) : Summable (currentWeight J) :=
  (hasSum_currentWeight J).summable

/-- The weights of the currents with given sources are summable. -/
theorem summable_ite_sources_currentWeight (J : Sym2 V → ℝ) (D : Finset V) :
    Summable fun n : Current V ↦ if sources n = D then currentWeight J n else 0 := by
  refine ((summable_currentWeight J).indicator {n | sources n = D}).congr fun n ↦ ?_
  by_cases h : sources n = D <;> simp [h]

/-! ### The representation -/

/-- The Boltzmann weight of a spin configuration as a sum over currents. -/
private theorem hasSum_currentWeight_mul_prod_sources (J : Sym2 V → ℝ) (s : V → ℤˣ) :
    HasSum (fun n : Current V ↦ currentWeight J n * ∏ x ∈ sources n, ((s x : ℤ) : ℝ))
      (Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ))) := by
  have h := hasSum_currentWeight fun e ↦ J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul
  have hexp : ∏ e : Edge V, Real.exp (J e * (e.val.map fun x ↦ ((s x : ℤ) : ℝ)).mul) =
      Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) := by
    rw [← Real.exp_sum, hamiltonian_def, neg_neg]
    congr 1
    exact (sum_subtype {e : Sym2 V | ¬ e.IsDiag} (by simp)
      fun e ↦ J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul).symm
  rw [hexp] at h
  convert h using 1
  ext n
  have hcast (e : Edge V) :
      (e.val.map fun x ↦ ((s x : ℤ) : ℝ)).mul = (((e.val.map s).mul : ℤ) : ℝ) := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => simp
  rw [currentWeight_mul_left]
  congr 1
  simp only [hcast]
  exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) (prod_sources s n)

/-- **The random current representation.** For every coupling `J` and every set `A` of sites,
`∫ σ_A exp (-H_J) dρ^{⊗V}`, with `ρ` the Ising single-site measure, is the sum of the weights of the
currents with sources `A`. The series of real numbers converges absolutely
(`Summable.norm`). -/
theorem randomCurrent_representation (J : Sym2 V → ℝ) (A : Finset V) :
    HasSum (fun n : Current V ↦ if sources n = A then currentWeight J n else 0)
      (∫ σ, (∏ x ∈ A, σ x) * Real.exp (-hamiltonian J σ)
        ∂Measure.pi fun _ : V ↦ rademacherMeasure) := by
  rw [integral_pi_rademacherMeasure, smul_eq_mul]
  have h := (hasSum_sum (s := (univ : Finset (V → ℤˣ))) fun s _ ↦
    (hasSum_currentWeight_mul_prod_sources J s).mul_left (∏ x ∈ A, ((s x : ℤ) : ℝ))).mul_left
      ((2 : ℝ) ^ Fintype.card V)⁻¹
  convert h using 1
  ext n
  simp only [mul_left_comm _ (currentWeight J n)]
  rw [← mul_sum, sum_prod_units_mul_prod_units]
  simp only [eq_comm (a := A)]
  split_ifs
  · field_simp
  · simp

/-- The sum `Z_D` of the weights of the currents with sources `D`. It is the numerator of the Ising
correlation `⟨σ_D⟩`, see `integral_prod_gibbsMeasure_rademacherMeasure`. -/
def sourcePartitionFunction (J : Sym2 V → ℝ) (D : Finset V) : ℝ :=
  ∑' n : Current V, if sources n = D then currentWeight J n else 0

theorem sourcePartitionFunction_def (J : Sym2 V → ℝ) (D : Finset V) :
    sourcePartitionFunction J D =
      ∑' n : Current V, if sources n = D then currentWeight J n else 0 := by
  rw [sourcePartitionFunction]

theorem hasSum_sourcePartitionFunction (J : Sym2 V → ℝ) (D : Finset V) :
    HasSum (fun n : Current V ↦ if sources n = D then currentWeight J n else 0)
      (sourcePartitionFunction J D) := by
  rw [sourcePartitionFunction_def]
  exact (summable_ite_sources_currentWeight J D).hasSum

/-- The random current representation: `∫ σ_A exp (-H_J) dρ^{⊗V} = Z_A`. -/
theorem integral_prod_mul_exp_neg_hamiltonian (J : Sym2 V → ℝ) (A : Finset V) :
    ∫ σ, (∏ x ∈ A, σ x) * Real.exp (-hamiltonian J σ)
        ∂Measure.pi (fun _ : V ↦ rademacherMeasure) = sourcePartitionFunction J A :=
  (randomCurrent_representation J A).unique (hasSum_sourcePartitionFunction J A)

/-- The Ising partition function is the sum of the weights of the currents without sources. -/
theorem toReal_partitionFunction_eq_sourcePartitionFunction (J : Sym2 V → ℝ) :
    (partitionFunction J rademacherMeasure).toReal = sourcePartitionFunction J ∅ := by
  simp [toReal_partitionFunction, ← integral_prod_mul_exp_neg_hamiltonian]

/-- The sum of the weights of the currents without sources is positive, for every coupling: it is
the Ising partition function. -/
theorem sourcePartitionFunction_empty_pos (J : Sym2 V → ℝ) : 0 < sourcePartitionFunction J ∅ := by
  rw [← toReal_partitionFunction_eq_sourcePartitionFunction]
  exact ENNReal.toReal_pos partitionFunction_pos.ne'
    (isAdmissible_rademacherMeasure.partitionFunction_ne_top J)

/-- The Ising correlations as quotients of sums over currents: `⟨σ_A⟩ = Z_A / Z_∅`. -/
theorem integral_prod_gibbsMeasure_rademacherMeasure (J : Sym2 V → ℝ) (A : Finset V) :
    ∫ σ, ∏ x ∈ A, σ x ∂gibbsMeasure J rademacherMeasure =
      sourcePartitionFunction J A / sourcePartitionFunction J ∅ := by
  rw [integral_gibbsMeasure, toReal_partitionFunction_eq_sourcePartitionFunction,
    ← integral_prod_mul_exp_neg_hamiltonian J A, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- The two-point function of the Ising model as a quotient of sums over currents, for any two
sites. If they agree, both sides are `1`. -/
theorem integral_mul_gibbsMeasure_rademacherMeasure (J : Sym2 V → ℝ) (x y : V) :
    ∫ σ, σ x * σ y ∂gibbsMeasure J rademacherMeasure =
      sourcePartitionFunction J ({x} ∆ {y}) / sourcePartitionFunction J ∅ := by
  rw [← integral_prod_gibbsMeasure_rademacherMeasure]
  refine integral_congr_ae ?_
  filter_upwards [ae_gibbsMeasure_rademacherMeasure_mem_range J] with σ ⟨s, hs⟩
  have hsq (z : V) : σ z ^ 2 = 1 := by
    rcases Int.units_eq_one_or (s z) with h | h <;> simp [← hs, h]
  rw [prod_symmDiff _ fun z _ ↦ hsq z, prod_singleton, prod_singleton]

/-! ### Ferromagnetic couplings -/

/-- For a ferromagnetic coupling, the terms of the sum `Z_D` are nonnegative. -/
theorem ite_sources_currentWeight_nonneg (hJ : ∀ e : Edge V, 0 ≤ J e) (D : Finset V)
    (n : Current V) : 0 ≤ if sources n = D then currentWeight J n else 0 := by
  split_ifs
  exacts [currentWeight_nonneg hJ n, le_rfl]

/-- For a ferromagnetic coupling, the sums `Z_D` are nonnegative. -/
theorem sourcePartitionFunction_nonneg (hJ : ∀ e : Edge V, 0 ≤ J e) (D : Finset V) :
    0 ≤ sourcePartitionFunction J D := by
  rw [sourcePartitionFunction_def]
  exact tsum_nonneg (ite_sources_currentWeight_nonneg hJ D)

/-- For a ferromagnetic coupling, the weight of a current is at most the sum over the currents with
the same sources. -/
theorem currentWeight_le_sourcePartitionFunction (hJ : ∀ e : Edge V, 0 ≤ J e) (n : Current V) :
    currentWeight J n ≤ sourcePartitionFunction J (sources n) := by
  simpa using le_hasSum (hasSum_sourcePartitionFunction J (sources n)) n fun m _ ↦
    ite_sources_currentWeight_nonneg hJ _ m

/-- For a ferromagnetic coupling, `Z_∅ ≥ 1`: the zero current has weight `1`. -/
theorem one_le_sourcePartitionFunction_empty (hJ : ∀ e : Edge V, 0 ≤ J e) :
    1 ≤ sourcePartitionFunction J ∅ := by
  simpa using currentWeight_le_sourcePartitionFunction hJ 0

/-- **Removing one unit of current.** Let `J_e ≥ 0` for a pair `e`, and let `G` be a function of
a current with values in `[0, ∞]` that does not increase when one unit of current is added on `e`.
The sum of `G(n) max(w_J(n), 0)` over the currents `n` with sources `A` and `n_e ≠ 0` is at most
`J_e` times the sum of `G(n) max(w_J(n), 0)` over the currents with sources `A ∆ ∂e`, where `∂e`
consists of the two sites of `e`. The coupling may be negative on the other pairs. -/
theorem tsum_mul_ofReal_currentWeight_ne_zero_le {e : Edge V} (he : 0 ≤ J e) (A : Finset V)
    {G : Current V → ℝ≥0∞} (hG : ∀ n, G (n + Pi.single e 1) ≤ G n) :
    ∑' n : Current V, (if sources n = A ∧ n e ≠ 0 then
        G n * ENNReal.ofReal (currentWeight J n) else 0) ≤
      ENNReal.ofReal (J e) * ∑' n : Current V, (if sources n = A ∆ sources (Pi.single e 1) then
        G n * ENNReal.ofReal (currentWeight J n) else 0) := by
  have hiff (n : Current V) : sources n ∆ sources (Pi.single e 1) = A ↔
      sources n = A ∆ sources (Pi.single e 1) :=
    (symmDiff_left_involutive (sources (Pi.single e 1))).eq_iff
  have hweight (n : Current V) : ENNReal.ofReal (currentWeight J (n + Pi.single e 1)) ≤
      ENNReal.ofReal (J e) * ENNReal.ofReal (currentWeight J n) := by
    rw [currentWeight_add_single, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul he]
    exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by simp))
  rw [← (add_left_injective (Pi.single e 1)).tsum_eq, ← ENNReal.tsum_mul_left]
  · refine tsum_le_tsum fun n ↦ ?_
    simp only [sources_add, hiff, Pi.add_apply, Pi.single_eq_same, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, and_true, mul_ite, mul_zero]
    split_ifs
    · rw [mul_left_comm]
      exact mul_le_mul' (hG n) (hweight n)
    · exact le_rfl
  · intro n hn
    have hne : n e ≠ 0 := by
      intro h
      simp [h] at hn
    exact ⟨n - Pi.single e 1,
      tsub_add_cancel_of_le (Pi.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))⟩

/-- For a ferromagnetic coupling, `Z_D` is positive exactly when some current with sources `D` has
positive weight. -/
theorem sourcePartitionFunction_pos_iff_exists (hJ : ∀ e : Edge V, 0 ≤ J e) {D : Finset V} :
    0 < sourcePartitionFunction J D ↔ ∃ n, sources n = D ∧ 0 < currentWeight J n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hw⟩ ↦
    hw.trans_le (hn ▸ currentWeight_le_sourcePartitionFunction hJ n)⟩
  by_contra! hcon
  refine h.ne' ?_
  rw [sourcePartitionFunction_def]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  exacts [(hcon n hn).antisymm (currentWeight_nonneg hJ n), rfl]

/-- **Griffiths' first inequality for Ising spins.** For a ferromagnetic coupling, all the
correlations `⟨σ_A⟩` are nonnegative. -/
theorem integral_prod_gibbsMeasure_rademacherMeasure_nonneg (hJ : ∀ e : Edge V, 0 ≤ J e)
    (A : Finset V) : 0 ≤ ∫ σ, ∏ x ∈ A, σ x ∂gibbsMeasure J rademacherMeasure := by
  rw [integral_prod_gibbsMeasure_rademacherMeasure]
  exact div_nonneg (sourcePartitionFunction_nonneg hJ A) (sourcePartitionFunction_nonneg hJ ∅)

end TauCeti.LatticeFieldTheory
