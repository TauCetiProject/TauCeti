/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.Inhomogeneous
public import TauCeti.Probability.MarkovChain.InhomogeneousStrong
public import TauCeti.Probability.MarkovChain.Examples.TwoState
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

namespace TauCeti.Examples.InhomogeneousStrong

open Inhomogeneous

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

/-- The probability `3/10` of the jump from `false` to `true`. -/
noncomputable abbrev up : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩

/-- The probability `1/10` of the jump from `true` to `false`. -/
noncomputable abbrev down : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩

/-- The homogeneous two-state chain is strongly ergodic, by the Isaacson–Madsen theorem with a
constant stationary law. -/
theorem isStronglyErgodic_twoStateChain :
    IsStronglyErgodic (fun _ ↦ twoStateChain up down) (twoStateEquilibrium up down) := by
  have hw : IsWeaklyErgodic fun _ ↦ twoStateChain up down := by
    refine isWeaklyErgodic_iff_exists_strictMono.2 ⟨id, strictMono_id, ?_⟩
    simp [summable_const_iff]
    norm_num
  exact hw.isStronglyErgodic (fun _ ↦ twoStateChain_invariant_twoStateEquilibrium up down)
    (by simp [summable_zero]) (by simp)

/-- The limit law has mass `3/4` at `true`. -/
example : (twoStateEquilibrium up down).real {true} = 3 / 4 := by
  rw [twoStateEquilibrium_real_true]
  norm_num

end TauCeti.Examples.InhomogeneousStrong
