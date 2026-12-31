/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.Dobrushin
public import TauCeti.Examples.Probability.MarkovChain.Inhomogeneous.Basic
public import TauCeti.Probability.MarkovChain.Inhomogeneous.Strong
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.Examples.Probability.MarkovChain.EigenvalueComparison
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Strong ergodicity of chains on two states

Checks of the Isaacson–Madsen theorem `TauCeti.IsWeaklyErgodic.isStronglyErgodic`.

* Summability of the distances between the stationary laws is needed for the existence of the limit:
  the chain on `Fin 2` that is reset to `0` at even times and to `1` at odd times is weakly ergodic
  (`TauCeti.Examples.Inhomogeneous.isWeaklyErgodic_reset`), but not strongly ergodic.
* Weak ergodicity is needed: the identity kernels have the constant stationary law at `0`, but the
  chain that starts at `1` never moves.
* The two-state chain with the jump probabilities `3/10` and `1/10` is strongly ergodic, with the
  mass `3/4` at `true` in the limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

namespace TauCeti.Examples.Inhomogeneous

open Dobrushin (threeTenths oneTenth)

/-- The alternating reset chain is not strongly ergodic: its laws alternate between two point
masses. -/
theorem not_isStronglyErgodic_reset (π : Measure (Fin 2)) : ¬IsStronglyErgodic reset π := by
  intro h
  have h₀ := h.isProbabilityMeasure
  have hlaw (n : ℕ) :
      inhomProd reset 0 (n + 1) 0 = Measure.dirac (if Even n then (0 : Fin 2) else 1) := by
    rw [inhomProd_succ, Kernel.const_comp', zero_add, Kernel.const_apply]
  have ht := (h.tendsto_tvDist 0 0).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, hlaw] at ht
  have htwo : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have he := ht.comp htwo
  have ho := ht.comp ((tendsto_add_atTop_nat 1).comp htwo)
  simp only [Function.comp_def, even_two_mul, Nat.even_add_one, not_true_eq_false, ite_true,
    ite_false] at he ho
  have h₁ : Measure.dirac 0 = π := eq_of_tendsto_tvDist (by simp) he
  have h₂ : Measure.dirac 1 = π := eq_of_tendsto_tvDist (by simp) ho
  simpa using dirac_eq_dirac_iff.1 (h₁.trans h₂.symm)

/-- The identity kernels leave the law at `0` invariant, but are not strongly ergodic. -/
theorem invariant_id_and_not_isStronglyErgodic_id (π : Measure (Fin 2)) :
    (Kernel.id : Kernel (Fin 2) (Fin 2)).Invariant (Measure.dirac 0) ∧
      ¬IsStronglyErgodic (fun _ ↦ (Kernel.id : Kernel (Fin 2) (Fin 2))) π :=
  ⟨by simp [Kernel.Invariant], fun h ↦ not_isWeaklyErgodic_id h.isWeaklyErgodic⟩

/-- The homogeneous two-state chain that jumps from `false` to `true` with probability `3/10` and
back with probability `1/10` is strongly ergodic, by the Isaacson–Madsen theorem with a
constant stationary law. -/
theorem isStronglyErgodic_twoStateChain :
    IsStronglyErgodic (fun _ ↦ twoStateChain threeTenths oneTenth)
      (twoStateEquilibrium threeTenths oneTenth) := by
  have hw : IsWeaklyErgodic fun _ ↦ twoStateChain threeTenths oneTenth := by
    refine isWeaklyErgodic_iff_exists_strictMono.2 ⟨id, strictMono_id, ?_⟩
    simp [summable_const_iff]
    norm_num
  exact hw.isStronglyErgodic (fun _ ↦
    twoStateChain_invariant_twoStateEquilibrium threeTenths oneTenth)
    (by simp [summable_zero]) (by simp)

/-- From every initial law the probability to be at `true` tends to `3/4`. -/
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    Tendsto (fun n ↦ (inhomProd (fun _ ↦ twoStateChain threeTenths oneTenth) 0 n ∘ₘ μ).real {true})
      atTop (𝓝 (3 / 4)) := by
  rw [← EigenvalueComparison.twoStateEquilibrium_threeTenths_oneTenth_real_true]
  exact isStronglyErgodic_twoStateChain.tendsto_measureReal_comp 0 μ {true}

end TauCeti.Examples.Inhomogeneous
