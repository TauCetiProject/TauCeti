/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.Probability.Moments.Variance

/-!
# Solutions of the Poisson equation and the spectral gap

Let `κ` be a Markov kernel on a finite state space with a stationary probability `π`, and let `P`
be its transition matrix. A **solution of the Poisson equation** for `f` is a function `g` with
`g - P g = f - E_π f`. For every such solution the spectral gap `γ` bounds the spread of `g`:

`γ² Var_π g ≤ Var_π f`, and `π {x} (g x - E_π g)² γ² ≤ Var_π f` for every state `x`.

Neither irreducibility, aperiodicity nor reversibility is assumed, and `g` is any solution. The
proof writes the Dirichlet form as `E(g) = ⟨g - E_π g, f - E_π f⟩_π`, bounds it by Cauchy–Schwarz
by `√(Var_π g · Var_π f)`, and compares with the Poincaré inequality `γ Var_π g ≤ E(g)`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_sum_of_poisson`: the Dirichlet form of a
  solution `g` of the Poisson equation is `Σ_x π {x} (g x - E_π g) (f x - E_π f)`.
* `ProbabilityTheory.Kernel.Invariant.variance_le_of_poisson`: `γ² Var_π g ≤ Var_π f`, and the
  pointwise form `π {x} (g x - E_π g)² γ² ≤ Var_π f`.

## References

* D. A. Levin, Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society,
  2017, §13.1 (the Dirichlet form and the spectral gap).
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- For a stationary probability `π` of a Markov kernel and a solution `g` of the Poisson equation
`g - P g = f - E_π f`, the Dirichlet form of `g` is the covariance
`Σ_x π {x} (g x - E_π g) (f x - E_π f)` of `g` and `f` under `π`. -/
theorem Invariant.dirichletForm_eq_sum_of_poisson (hπ : κ.Invariant π) {f g : S → ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) :
    κ.dirichletForm π g =
      ∑ x, π.real {x} * (g x - ∫ y, g y ∂π) * (f x - ∫ y, f y ∂π) := by
  have h0 := TauCeti.sum_measureReal_mul_sub_integral (ν := π) f
  rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, ← sum_sub_distrib]
  calc ∑ x, (g x * g x * π.real {x} - g x * (κ.transitionMatrix *ᵥ g) x * π.real {x})
      = ∑ x, π.real {x} * g x * (f x - ∫ y, f y ∂π) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← hg x]
        ring
    _ = ∑ x, π.real {x} * (g x - ∫ y, g y ∂π) * (f x - ∫ y, f y ∂π) +
          (∫ y, g y ∂π) * ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := by rw [h0, mul_zero, add_zero]

/-- **The Poisson solution and the spectral gap.** Let `π` be a stationary probability of a Markov
kernel on a finite state space, with spectral gap `γ`, and let `g` solve the Poisson equation
`g - P g = f - E_π f`. Then `γ² Var_π g ≤ Var_π f`, and `π {x} (g x - E_π g)² γ² ≤ Var_π f` for
every state `x`. Neither irreducibility nor reversibility is assumed. -/
theorem Invariant.variance_le_of_poisson (hπ : κ.Invariant π) (f g : S → ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) :
    κ.spectralGap π ^ 2 * Var[g; π] ≤ Var[f; π] ∧
      ∀ x, π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 * κ.spectralGap π ^ 2 ≤ Var[f; π] := by
  -- Cauchy–Schwarz: `E(g) ^ 2 ≤ Var_π g · Var_π f`.
  have hCS : κ.dirichletForm π g ^ 2 ≤ Var[g; π] * Var[f; π] := by
    rw [hπ.dirichletForm_eq_sum_of_poisson hg, TauCeti.variance_fintype,
      TauCeti.variance_fintype]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ ↦ by positivity)
      (fun x _ ↦ by positivity) fun x _ ↦ le_of_eq (by ring)
  have hP := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π) g
  have hγ : 0 ≤ κ.spectralGap π := spectralGap_nonneg
  have hVg := variance_nonneg g π
  have hVf := variance_nonneg f π
  have hmain : κ.spectralGap π ^ 2 * Var[g; π] ≤ Var[f; π] := by
    rcases hVg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hVf
    -- `(γ Var_π g) ^ 2 ≤ E(g) ^ 2 ≤ Var_π g · Var_π f`; divide by `Var_π g > 0`.
    have hsq : (κ.spectralGap π * Var[g; π]) ^ 2 ≤ Var[g; π] * Var[f; π] :=
      (pow_le_pow_left₀ (mul_nonneg hγ hVg) hP 2).trans hCS
    refine le_of_mul_le_mul_right ?_ hpos
    calc κ.spectralGap π ^ 2 * Var[g; π] * Var[g; π] = (κ.spectralGap π * Var[g; π]) ^ 2 := by
          ring
      _ ≤ Var[g; π] * Var[f; π] := hsq
      _ = Var[f; π] * Var[g; π] := mul_comm _ _
  refine ⟨hmain, fun x ↦ ?_⟩
  have hx : π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 ≤ Var[g; π] := by
    rw [TauCeti.variance_fintype]
    exact single_le_sum (f := fun y ↦ π.real {y} * (g y - ∫ z, g z ∂π) ^ 2)
      (fun y _ ↦ by positivity) (mem_univ x)
  calc π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 * κ.spectralGap π ^ 2
      ≤ Var[g; π] * κ.spectralGap π ^ 2 := by gcongr
    _ ≤ Var[f; π] := by rw [mul_comm]; exact hmain

end ProbabilityTheory.Kernel
