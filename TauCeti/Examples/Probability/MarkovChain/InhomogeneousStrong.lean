/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.InhomogeneousStrong
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Strong ergodicity of chains on two states

Checks of the Isaacson–Madsen theorem `TauCeti.IsWeaklyErgodic.isStronglyErgodic`.

* Summability of the distances between the stationary laws is needed: the chain on `Bool` that is
  reset to `false` at even times and to `true` at odd times is weakly ergodic, but not strongly
  ergodic.
* Weak ergodicity is needed: the identity kernels have the constant stationary law at `false`, but
  the chain that starts at `true` never moves.
* The two-state chain with the jump probabilities `3/10` and `1/10` is strongly ergodic, with the
  mass `3/4` at `true` in the limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

namespace TauCeti.Examples.InhomogeneousStrong

/-- The kernel at time `k` that resets the chain to `false` for even `k` and to `true` for
odd `k`. -/
noncomputable abbrev reset (k : ℕ) : Kernel Bool Bool :=
  Kernel.const Bool (Measure.dirac (decide (Odd k)))

/-- The alternating reset chain is weakly ergodic. -/
theorem isWeaklyErgodic_reset : IsWeaklyErgodic reset := by
  refine isWeaklyErgodic_iff_exists_strictMono.2 ⟨id, strictMono_id, ?_⟩
  have h (j : ℕ) : (reset j).dobrushinCoeff = 0 :=
    (Kernel.tvBetweenStarts_one_eq_zero_iff _).2 fun _ _ ↦ rfl
  simp [h, summable_const_iff]

/-- The alternating reset chain is not strongly ergodic: its laws alternate between two point
masses. -/
theorem not_isStronglyErgodic_reset (π : Measure Bool) : ¬IsStronglyErgodic reset π := by
  intro h
  have h₀ := h.isProbabilityMeasure
  have hlaw (n : ℕ) : inhomProd reset 0 (n + 1) false = Measure.dirac (decide (Odd n)) := by
    rw [inhomProd_succ, Kernel.const_comp', zero_add]
    rfl
  have ht := (h.tendsto_tvDist 0 false).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, hlaw] at ht
  have htwo : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have he := ht.comp htwo
  have ho := ht.comp ((tendsto_add_atTop_nat 1).comp htwo)
  simp only [Function.comp_def, Nat.odd_mul, Nat.odd_add_one, show ¬Odd 2 by decide, false_and,
    not_false_eq_true, decide_true, decide_false] at he ho
  have h₁ : Measure.dirac false = π := eq_of_tendsto_tvDist (by simp) he
  have h₂ : Measure.dirac true = π := eq_of_tendsto_tvDist (by simp) ho
  have := congrArg (fun μ : Measure Bool ↦ μ {true}) (h₁.trans h₂.symm)
  simp at this

/-- The identity kernels leave the law at `false` invariant, but are not strongly ergodic. -/
theorem invariant_id_and_not_isStronglyErgodic_id (π : Measure Bool) :
    (Kernel.id : Kernel Bool Bool).Invariant (Measure.dirac false) ∧
      ¬IsStronglyErgodic (fun _ ↦ (Kernel.id : Kernel Bool Bool)) π := by
  refine ⟨by simp [Kernel.Invariant], fun h ↦ ?_⟩
  have h₀ := h.isProbabilityMeasure
  have hlaw (n : ℕ) (x : Bool) :
      inhomProd (fun _ ↦ (Kernel.id : Kernel Bool Bool)) 0 n x = Measure.dirac x := by
    rw [inhomProd_const, ← Kernel.one_def, one_pow, Kernel.one_apply]
  have h₁ := h.tendsto_tvDist 0 false
  have h₂ := h.tendsto_tvDist 0 true
  simp only [hlaw] at h₁ h₂
  have := congrArg (fun μ : Measure Bool ↦ μ {true})
    ((eq_of_tendsto_tvDist (by simp) h₁ : Measure.dirac false = π).trans
      (eq_of_tendsto_tvDist (by simp) h₂ : Measure.dirac true = π).symm)
  simp at this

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
