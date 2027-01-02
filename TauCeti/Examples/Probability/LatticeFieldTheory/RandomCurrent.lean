/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Switching

import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.GaussianInequality
import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.SimonLieb

/-!
# Random currents on two sites

On two sites with coupling `J` there is one edge, and a current is a natural number `k` with weight
`J ^ k / k!`. It has both sites as sources if `k` is odd and no sources if `k` is even. So the sum
over the currents without sources is `cosh J`, the Ising partition function, and the sum over the
currents with both sites as sources is `sinh J`. For `J = 0` the latter is `0`, and there is no law
of a random current with these sources. A single site is never the set of sources of a current, see
`sourcePartitionFunction_singleton`.
Without the factorials the weights would not be summable for `|J| ≥ 1`.

The switching lemma with `A = B` the set of both sites and `J ≥ 0` says that two independent random
currents without sources have a sum containing a current with both sites as sources, that is, are
not both zero, with probability `tanh J ^ 2`.

For `Λ = {o}` and `y ≠ o` the Simon–Lieb inequality bounds `⟨σ_o σ_y⟩` by
`∑_{v ≠ o} J_{ov} ⟨σ_v σ_y⟩`. On two sites this is `tanh J ≤ J` for `J ≥ 0`, which is false
for `J < 0`: the coupling has to be ferromagnetic.

The Lebowitz inequality for the sites `0, 0, 1, 1` is `1 ≤ 1 + 2 tanh J ^ 2`.
-/

public section

noncomputable section

open Finset MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability
open scoped symmDiff

namespace TauCeti.Examples.RandomCurrent

/-- The only edge of two sites. -/
instance uniqueEdge : Unique (Edge (Fin 2)) where
  default := ⟨s(0, 1), by simp⟩
  uniq := by decide

theorem default_edge_val : (default : Edge (Fin 2)).val = s(0, 1) := (rfl)

/-- A current on two sites has both sites as sources if its value on the edge is odd, and no sources
otherwise. -/
theorem sources_fin_two (n : Current (Fin 2)) :
    sources n = if Odd (n default) then univ else ∅ := by
  have h (x : Fin 2) : x ∈ (default : Edge (Fin 2)).val := by
    rw [default_edge_val]
    fin_cases x <;> simp
  ext x
  rw [mem_sources, sum_filter, Fintype.sum_unique, ite_eq_left (h x)]
  split_ifs with hn <;> simp [hn]

/-- The weight of a current `k` on two sites is `J ^ k / k!`. -/
theorem currentWeight_fin_two (J : Sym2 (Fin 2) → ℝ) (n : Current (Fin 2)) :
    currentWeight J n = J s(0, 1) ^ n default / ((n default).factorial : ℝ) := by
  rw [currentWeight_def, Fintype.prod_unique, default_edge_val]

/-- A sum over the natural numbers as a sum over the currents on two sites. -/
private theorem hasSum_current {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun n : Current (Fin 2) ↦ f (n default)) a := by
  simpa only [Function.comp_def, Equiv.funUnique_apply] using
    (Equiv.funUnique (Edge (Fin 2)) ℕ).hasSum_iff.2 h

/-- The sum over the currents without sources on two sites is `cosh J`. -/
theorem sourcePartitionFunction_empty_fin_two (J : Sym2 (Fin 2) → ℝ) :
    sourcePartitionFunction J ∅ = Real.cosh (J s(0, 1)) := by
  have h : HasSum (fun k : ℕ ↦ if Odd k then 0 else J s(0, 1) ^ k / (k.factorial : ℝ))
      (Real.cosh (J s(0, 1))) := by
    refine ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff fun k hk ↦ ?_).1 ?_
    · exact ite_eq_left (Nat.not_even_iff_odd.1 fun ⟨m, hm⟩ ↦ hk ⟨m, by simp [hm, two_mul]⟩)
    · simpa [Function.comp_def, Nat.not_odd_iff_even.2 (even_two_mul _)] using
        Real.hasSum_cosh (J s(0, 1))
  refine (hasSum_sourcePartitionFunction J ∅).unique ?_
  convert hasSum_current h using 1
  ext n
  rw [sources_fin_two, currentWeight_fin_two]
  split_ifs <;> simp_all

/-- The sum over the currents with both of two sites as sources is `sinh J`. In particular it is `0`
without coupling. -/
theorem sourcePartitionFunction_univ_fin_two (J : Sym2 (Fin 2) → ℝ) :
    sourcePartitionFunction J univ = Real.sinh (J s(0, 1)) := by
  have h : HasSum (fun k : ℕ ↦ if Odd k then J s(0, 1) ^ k / (k.factorial : ℝ) else 0)
      (Real.sinh (J s(0, 1))) := by
    have hinj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simpa using h
    refine (hinj.hasSum_iff fun k hk ↦ ?_).1 ?_
    · exact ite_eq_right fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
    · simpa [Function.comp_def] using Real.hasSum_sinh (J s(0, 1))
  refine (hasSum_sourcePartitionFunction J univ).unique ?_
  convert hasSum_current h using 1
  ext n
  rw [sources_fin_two, currentWeight_fin_two]
  split_ifs <;> simp_all [eq_comm (a := (∅ : Finset (Fin 2)))]

/-- For a positive coupling there is a law of a random current with both sites as sources. -/
theorem isProbabilityMeasure_currentLaw_univ (J : Sym2 (Fin 2) → ℝ) (hJ : 0 < J s(0, 1)) :
    IsProbabilityMeasure (currentLaw J (univ : Finset (Fin 2))) := by
  refine isProbabilityMeasure_currentLaw (fun e ↦ ?_) ?_
  · rw [Unique.eq_default e, default_edge_val]
    exact hJ.le
  · rw [sourcePartitionFunction_univ_fin_two]
    exact Real.sinh_pos_iff.2 hJ

/-- The factorials in the weight of a current are needed for convergence: without them, the weights
of the currents on two sites with a coupling of absolute value at least `1` are not summable. -/
theorem not_summable_prod_pow (J : Sym2 (Fin 2) → ℝ) (hJ : 1 ≤ |J s(0, 1)|) :
    ¬ Summable fun n : Current (Fin 2) ↦ ∏ e : Edge (Fin 2), J e ^ n e := by
  intro h
  have h' : Summable fun k : ℕ ↦ J s(0, 1) ^ k := by
    refine ((Equiv.funUnique (Edge (Fin 2)) ℕ).summable_iff).1 (h.congr fun n ↦ ?_)
    rw [Fintype.prod_unique, default_edge_val, Function.comp_apply, Equiv.funUnique_apply]
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs] at h'
  exact h'.not_ge hJ

/-- The random current representation gives the two-point function `tanh J` of two Ising spins, in
agreement with the direct computation `IsingBlock.integral_mul_gibbsMeasure_fin_two`. -/
example (J : Sym2 (Fin 2) → ℝ) :
    ∫ σ, σ 0 * σ 1 ∂gibbsMeasure J rademacherMeasure = Real.tanh (J s(0, 1)) := by
  have h := integral_prod_gibbsMeasure_rademacherMeasure J univ
  rwa [sourcePartitionFunction_empty_fin_two, sourcePartitionFunction_univ_fin_two,
    ← Real.tanh_eq_sinh_div_cosh, funext fun σ : Fin 2 → ℝ ↦ Fin.prod_univ_two σ] at h

/-- On two sites, a current contains a current with both sites as sources exactly when it is not
zero. -/
theorem mem_subcurrentEvent_univ_fin_two {n : Current (Fin 2)} :
    n ∈ subcurrentEvent univ ↔ n ≠ 0 := by
  rw [mem_subcurrentEvent]
  constructor
  · rintro ⟨m, hm, hmu⟩ rfl
    rw [le_antisymm hm zero_le, sources_zero] at hmu
    exact univ_nonempty.ne_empty hmu.symm
  · intro hn
    have h : n default ≠ 0 := fun h ↦ hn (funext fun e ↦ by rw [Unique.eq_default e, h]; rfl)
    refine ⟨fun _ ↦ 1, fun e ↦ ?_, by simp [sources_fin_two]⟩
    rw [Unique.eq_default e]
    exact Nat.one_le_iff_ne_zero.2 h

/-- The switching lemma on two sites with `J ≥ 0`: two independent random currents without sources
are not both zero with probability `tanh J ^ 2`. -/
theorem measureReal_prod_currentLaw_add_ne_zero_eq_tanh_sq (J : Sym2 (Fin 2) → ℝ)
    (hJ : 0 ≤ J s(0, 1)) :
    ((currentLaw J ∅).prod (currentLaw J ∅)).real {p | p.1 + p.2 ≠ 0} =
      Real.tanh (J s(0, 1)) ^ 2 := by
  have hJ' (e : Edge (Fin 2)) : 0 ≤ J e := by rwa [Unique.eq_default e, default_edge_val]
  have hself : (univ : Finset (Fin 2)) ∆ univ = ∅ := symmDiff_self _
  have h := integral_prod_mul_integral_prod_eq_mul_currentLaw hJ' univ univ
  have : IsProbabilityMeasure (gibbsMeasure J rademacherMeasure) :=
    isProbabilityMeasure_gibbsMeasure_rademacherMeasure J
  simp only [hself, Fin.prod_univ_two, IsingBlock.integral_mul_gibbsMeasure_fin_two, prod_empty,
    integral_const, probReal_univ, smul_eq_mul, one_mul, mem_subcurrentEvent_univ_fin_two] at h
  rw [← h, sq]

/-- On two sites with `J ≥ 0`, the Simon–Lieb inequality is `tanh J ≤ J`. -/
example (J : Sym2 (Fin 2) → ℝ) (hJ : 0 ≤ J s(0, 1)) : Real.tanh (J s(0, 1)) ≤ J s(0, 1) := by
  have hJ' (e : Edge (Fin 2)) : 0 ≤ J e := by rwa [Unique.eq_default e, default_edge_val]
  have h := integral_mul_gibbsMeasure_rademacherMeasure_le_sum_compl_singleton hJ'
    (o := 0) (y := 1) one_ne_zero
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  rw [IsingBlock.integral_mul_gibbsMeasure_fin_two] at h
  simpa [hc, integral_mul_gibbsMeasure_rademacherMeasure,
    (sourcePartitionFunction_empty_pos _).ne'] using h

/-- The Lebowitz inequality for the sites `0, 0, 1, 1` is `1 ≤ 1 + 2 tanh J ^ 2`. -/
example (J : Sym2 (Fin 2) → ℝ) (hJ : 0 ≤ J s(0, 1)) :
    1 ≤ 1 + 2 * Real.tanh (J s(0, 1)) ^ 2 := by
  have hJ' (e : Edge (Fin 2)) : 0 ≤ J e := by rwa [Unique.eq_default e, default_edge_val]
  have h := integral_mul_mul_mul_gibbsMeasure_rademacherMeasure_le hJ' 0 0 1 1
  have hself (x : Fin 2) : ∫ σ, σ x * σ x ∂gibbsMeasure J rademacherMeasure = 1 := by
    simp [integral_mul_gibbsMeasure_rademacherMeasure, (sourcePartitionFunction_empty_pos J).ne']
  have hone : ∫ σ, σ 0 * σ 0 * σ 1 * σ 1 ∂gibbsMeasure J rademacherMeasure = 1 := by
    rw [← hself 0]
    refine integral_congr_ae ((ae_gibbsMeasure_rademacherMeasure_sq_eq_one J).mono fun σ hσ ↦ ?_)
    dsimp only
    rw [mul_assoc, ← sq (σ 1), hσ, mul_one]
  rw [hone, hself, hself, IsingBlock.integral_mul_gibbsMeasure_fin_two] at h
  linarith

end TauCeti.Examples.RandomCurrent
