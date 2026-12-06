/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.TimeAverage
import TauCeti.Probability.Moments.Variance

/-!
# Examples: the error of time averages

Worked cases of the spectral bound
`ProbabilityTheory.Kernel.IsReversible.spectralGap_mul_integral_sq_sum_le`,
`γ E[(Σ_{s < t} (f (X s) - E_π f)) ^ 2] ≤ 2 t Var_π f` for the chain started from `π`, and of the
error bound `ProbabilityTheory.Kernel.IsReversible.measureReal_timeAverage_deviation_le` for the
time average after a burn-in.

* At `t = 1` the spectral bound reads `γ Var_π f ≤ 2 Var_π f`, which also follows from `γ ≤ 2`.
* For the kernel all of whose rows are `π`, the chain of independent draws from `π`, the Dirichlet
  form is the variance. So `γ = 1` as soon as some function has nonzero variance, and the centred
  sum has second moment `t Var_π f`, half of the bound `2 t Var_π f / γ`.
* The length `t ≥ 1` cannot be dropped from the error bound. At `t = 0` the time average is the
  junk value `0 / 0 = 0`: for the constant function `1` on a one-point space, with `η = 1` and
  `ε = 1/2`, the burn-in and length hypotheses hold with `r = 0`, but the event `|0 - 1| ≥ 1` is
  certain.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 12.22 and Theorem 12.21.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped Matrix

namespace TauCeti.Examples.TimeAverage

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-! ### One step -/

-- At `t = 1` the spectral bound reads `γ Var_π f ≤ 2 Var_π f`.
example (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (f : S → ℝ) :
    κ.spectralGap π * Var[f; π] ≤ 2 * Var[f; π] := by
  -- The state at time `0` has law `π`, so the centred square has mean `Var_π f`.
  have hint : ∫ ω, (f (ω 0) - ∫ x, f x ∂π) ^ 2 ∂markovChainLaw π κ = Var[f; π] := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
    calc ∫ ω, (f (ω 0) - ∫ x, f x ∂π) ^ 2 ∂markovChainLaw π κ
        = ∫ y, (f y - ∫ x, f x ∂π) ^ 2 ∂(markovChainLaw π κ).map fun ω => ω 0 :=
          (integral_map (μ := markovChainLaw π κ) (measurable_pi_apply 0).aemeasurable
            (f := fun y => (f y - ∫ x, f x ∂π) ^ 2)
            Measurable.of_discrete.aestronglyMeasurable).symm
      _ = ∫ y, (f y - ∫ x, f x ∂π) ^ 2 ∂π := by rw [markovChainLaw_map_eval_zero]
  have h := hrev.spectralGap_mul_integral_sq_sum_le f 1
  simp only [Finset.sum_range_one, Nat.cast_one, mul_one] at h
  rwa [hint] at h

/-! ### Independent draws -/

section Independent

variable (π : Measure S) [IsProbabilityMeasure π]

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The kernel all of whose rows are `π` leaves `π` invariant. -/
theorem invariant_const : (Kernel.const S π).Invariant π := by
  rw [Kernel.Invariant, Measure.const_comp, measure_univ, one_smul]

/-- The Dirichlet form of the kernel all of whose rows are `π` is the variance under `π`. -/
theorem dirichletForm_const (f : S → ℝ) : (Kernel.const S π).dirichletForm π f = Var[f; π] := by
  have hm : ∑ x, π.real {x} * f x = ∫ x, f x ∂π := by
    simp [integral_fintype Integrable.of_finite]
  -- Both sides are `Σ_x π {x} f x ^ 2 - (E_π f) ^ 2`.
  have hexp : ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) ^ 2 = ∑ x, f x * f x * π.real {x} -
      2 * (∫ y, f y ∂π) * ∑ x, π.real {x} * f x + (∫ y, f y ∂π) ^ 2 * ∑ x, π.real {x} := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hcross : ∑ x, f x * (∫ y, f y ∂π) * π.real {x} =
      (∫ y, f y ∂π) * ∑ x, π.real {x} * f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [(invariant_const π).dirichletForm_eq_sum_sub_sum_mulVec, Kernel.transitionMatrix_mulVec,
    TauCeti.variance_fintype]
  simp only [Kernel.const_apply]
  rw [hexp, hcross, hm, sum_measureReal_singleton, coe_univ, probReal_univ]
  ring

-- The kernel all of whose rows are `π` has spectral gap `1` when some function has nonzero
-- variance.
example (h : ∃ f : S → ℝ, Var[f; π] ≠ 0) : (Kernel.const S π).spectralGap π = 1 := by
  obtain ⟨f, hf⟩ := h
  refine le_antisymm ?_ (Kernel.le_spectralGap ⟨f, hf⟩ fun g hg => ?_)
  · simpa [dirichletForm_const, hf] using
      Kernel.spectralGap_le_dirichletForm_div_variance (κ := Kernel.const S π) hf
  · rw [dirichletForm_const, div_self hg]

-- For independent draws the centred sum has second moment `t Var_π f`, half of the bound
-- `2 t Var_π f / γ` with `γ = 1`.
example [DecidableEq S] (f : S → ℝ) (t : ℕ) :
    ∫ ω, (∑ s ∈ range t, (f (ω s) - ∫ x, f x ∂π)) ^ 2 ∂markovChainLaw π (Kernel.const S π) =
      t * Var[f; π] := by
  set g : S → ℝ := fun x => f x - ∫ y, f y ∂π
  have hP : (Kernel.const S π).transitionMatrix = π.stationaryMatrix := by
    ext x y
    simp [Kernel.transitionMatrix_apply, Measure.stationaryMatrix_apply]
  have hg : ∫ x, g x ∂π = 0 := by
    simp [g, integral_sub Integrable.of_finite Integrable.of_finite]
  -- Two different times are uncorrelated, since `Π ^ k g = E_π g = 0` for `k ≥ 1`.
  have hterm (r s : ℕ) :
      ∑ x, π.real {x} * g x * ((π.stationaryMatrix ^ Nat.dist r s) *ᵥ g) x =
        if r = s then Var[f; π] else 0 := by
    split_ifs with hrs
    · subst hrs
      simp [TauCeti.variance_fintype, g, sq, mul_assoc]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero fun h => hrs (Nat.eq_of_dist_eq_zero h)
      rw [hk, IsIdempotentElem.pow_succ_eq k π.stationaryMatrix_mul_self,
        Measure.stationaryMatrix_mulVec, hg]
      simp
  rw [(invariant_const π).integral_sq_sum_markovChainLaw g t, hP]
  simp only [hterm, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

end Independent

/-! ### The length of the average -/

-- At `t = 0` the time average is `0 / 0 = 0`. For the constant function `1` on a one-point space,
-- with `η = 1`, `ε = 1/2` and `r = 0`, the burn-in and length hypotheses hold, but the event
-- `|0 - 1| ≥ 1` is certain.
example :
    (Kernel.id : Kernel Unit Unit).mixingTime (Measure.dirac ()) (1 / 2 / 2) ≤ (0 : ℕ) ∧
      4 * Var[fun _ : Unit => (1 : ℝ); Measure.dirac ()] ≤
        1 ^ 2 * (1 / 2) * (Kernel.id : Kernel Unit Unit).spectralGap (Measure.dirac ()) *
          (0 : ℕ) ∧
      (markovChainLaw (Measure.dirac ()) (Kernel.id : Kernel Unit Unit)).real
        {ω | 1 ≤ |(∑ s ∈ range 0, (fun _ : Unit => (1 : ℝ)) (ω (0 + s))) / (0 : ℕ) -
          ∫ y, (fun _ : Unit => (1 : ℝ)) y ∂Measure.dirac ()|} = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Kernel.mixingTime_le_iff, Kernel.tvToStationary_zero]
    norm_num
  · simp
  · simp

end TauCeti.Examples.TimeAverage
