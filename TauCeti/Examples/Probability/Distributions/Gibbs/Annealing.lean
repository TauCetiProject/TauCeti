/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Metropolis.Annealing
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Simulated annealing on two and three states

On two states with the exchange proposal:

* for the energy `(0, 1)` and the schedule `β k = log (k + 1)` the chain finds the minimizer
  (`tendsto_measureReal_zero`), with `r = L = c = 1` and `b = 0`;
* for a constant energy, or for `β k = 0`, the chain exchanges the two states at every step, so it
  is not strongly ergodic. In the first case there is no state with a proposal of higher energy, in
  the second the inverse temperatures do not tend to infinity;
* for the energy `(0, 1)` and `β < 0` the Metropolis kernel is not Markov.

On the path `0 – 1 – 2` with the energies `0, 2, 1`, the state `2` is a local minimum. There
`r L = 4` for the centre `2`. For the faster schedule `β k = 2 log (k + 2)`, that is `c = 1 / 2`,
the chain that starts at `2` stays there forever with probability at least `1 / 2`
(`half_le_measureReal_two`), so it does not find the minimizer `0`.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace TauCeti.Examples.Annealing

/-! ### Two states -/

/-- The exchange proposal on two states. -/
noncomputable abbrev q : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

/-- The energy `(0, 1)` on two states. -/
noncomputable abbrev U : Fin 2 → ℝ := ![0, 1]

/-- Annealing with the schedule `log (k + 1)` on two states finds the minimizer `0`. -/
theorem tendsto_measureReal_zero (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    Tendsto (fun n ↦ (inhomProd (fun k ↦ metropolis q U (log (k + 1))) 0 n ∘ₘ μ).real {0})
      atTop (𝓝 1) := by
  have hmin : {x | ∀ y, U x ≤ U y} = {0} := by
    ext x
    fin_cases x <;> simp [Fin.forall_fin_two]
  have hecc : (SimpleGraph.fromRel fun x y ↦ 0 < q x y).eccent 0 ≤ (1 : ℕ) := by
    refine iSup_le fun y ↦ ?_
    fin_cases y
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 (by simp)).le
  have h := tendsto_measureReal_argmin_metropolis (q := q) (U := U) (z := 0) (y₀ := 1) (r := 1)
    (L := 1) (c := 1) (b := 0) (β := fun k ↦ log (k + 1)) (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two]) (by simp) (by simp) hecc
    (by norm_num [Fin.forall_fin_two]) (by simp) (by simp)
    (fun j k hjk ↦ log_le_log (by positivity) (by gcongr))
    (tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (by simp) μ
  rwa [hmin] at h

/-- If `β = 0` or the energy is constant, the Metropolis chain of the exchange proposal exchanges
the two states. -/
theorem metropolis_eq_dirac {V : Fin 2 → ℝ} {β : ℝ} (hβ : β = 0 ∨ V 0 = V 1) (x : Fin 2) :
    metropolis q V β x = Measure.dirac (x + 1) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [acceptRejectKernel_apply_singleton, acceptRejectMatrix_apply]
  rcases hβ with rfl | hV <;> fin_cases x <;> fin_cases y <;> simp [*]

/-- If at every time `β k = 0` or the energy is constant, then annealing with the exchange proposal
is not strongly ergodic. -/
theorem not_isStronglyErgodic {V : Fin 2 → ℝ} {β : ℕ → ℝ} (hβ : ∀ k, β k = 0 ∨ V 0 = V 1)
    (ν : Measure (Fin 2)) : ¬IsStronglyErgodic (fun k ↦ metropolis q V (β k)) ν := by
  intro h
  have h₀ := h.isProbabilityMeasure
  have hlaw (n : ℕ) : inhomProd (fun k ↦ metropolis q V (β k)) 0 n 0 =
      Measure.dirac (Fin.ofNat 2 n) := by
    induction n with
    | zero => simp [Kernel.id_apply]
    | succ n ih =>
      have hn : Fin.ofNat 2 (n + 1) = Fin.ofNat 2 n + 1 := Fin.ext (by simp [Fin.val_add])
      rw [inhomProd_succ, Kernel.comp_apply, ih, Measure.dirac_bind (Kernel.measurable _),
        zero_add, metropolis_eq_dirac (hβ n), hn]
  have ht := h.tendsto_tvDist 0 0
  simp only [hlaw] at ht
  have htwo : Tendsto (fun n : ℕ ↦ n * 2) atTop atTop := tendsto_id.atTop_mul_const' two_pos
  have he := ht.comp htwo
  have ho := ht.comp ((tendsto_add_atTop_nat 1).comp htwo)
  have hz (n : ℕ) : Fin.ofNat 2 (n * 2) = 0 := Fin.ext (by simp)
  have ho' (n : ℕ) : Fin.ofNat 2 (n * 2 + 1) = 1 := Fin.ext (by simp [Nat.add_mod])
  simp only [Function.comp_def, hz, ho'] at he ho
  have h₁ : Measure.dirac 0 = ν := eq_of_tendsto_tvDist (by simp) he
  have h₂ : Measure.dirac 1 = ν := eq_of_tendsto_tvDist (by simp) ho
  have := congrArg (fun μ : Measure (Fin 2) ↦ μ {1}) (h₁.trans h₂.symm)
  simp at this

/-- For a negative inverse temperature the Metropolis kernel is not Markov: the uphill move from
the minimizer has the mass `exp (-β) > 1`. -/
theorem not_isMarkovKernel_metropolis {β : ℝ} (hβ : β < 0) :
    ¬IsMarkovKernel (metropolis q U β) := by
  intro h
  have h₁ : metropolis q U β 0 {1} ≤ 1 := prob_le_one
  rw [acceptRejectKernel_apply_singleton, acceptRejectMatrix_apply] at h₁
  simp at h₁
  linarith

/-! ### Three states -/

/-- The proposal on the path `0 – 1 – 2`: a step to each neighbour has probability `1 / 2`. -/
noncomputable abbrev q₃ : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]

/-- The energies `0, 2, 1`, with a local minimum at the state `2`. -/
noncomputable abbrev U₃ : Fin 3 → ℝ := ![0, 2, 1]

/-- At time `k` the chain leaves the local minimum with probability `1 / (2 (k + 2) ^ 2)`. -/
theorem metropolis_real_two (k : ℕ) :
    (metropolis q₃ U₃ (2 * log (k + 2)) 2).real {2} = 1 - 1 / (2 * (k + 2 : ℝ) ^ 2) := by
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hexp : exp (-(2 * log (k + 2))) = ((k + 2 : ℝ) ^ 2)⁻¹ := by
    rw [exp_neg, two_mul, exp_add, exp_log hk, sq]
  rw [metropolis_real_singleton U₃ (by simp [Fin.forall_fin_succ])
    (by simp [Fin.sum_univ_three]; norm_num)
    (mul_nonneg zero_le_two (log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))),
    metropolisMatrix_apply_self, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  norm_num [hexp]
  ring

/-- With the schedule `2 log (k + 2)` the chain that starts at the local minimum `2` is there at
every time with probability at least `1 / 2`. -/
theorem half_le_measureReal_two (n : ℕ) :
    1 / 2 ≤ (inhomProd (fun k ↦ metropolis q₃ U₃ (2 * log (k + 2))) 0 n 2).real {2} := by
  have (k : ℕ) : IsMarkovKernel (metropolis q₃ U₃ (2 * log (k + 2))) :=
    isMarkovKernel_metropolis U₃ (by simp [Fin.forall_fin_succ])
      (by simp [Fin.forall_fin_succ, Fin.sum_univ_three]; norm_num)
      (mul_nonneg zero_le_two (log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))
  suffices h : 1 / 2 + 1 / (2 * (n + 1 : ℝ)) ≤
      (inhomProd (fun k ↦ metropolis q₃ U₃ (2 * log (k + 2))) 0 n 2).real {2} from
    (le_add_of_nonneg_right (by positivity)).trans h
  induction n with
  | zero => norm_num [Kernel.id_apply, measureReal_def]
  | succ n ih =>
    set Q := inhomProd (fun k ↦ metropolis q₃ U₃ (2 * log (k + 2))) 0 n
    have hstep : (Q 2).real {2} * (metropolis q₃ U₃ (2 * log (n + 2)) 2).real {2} ≤
        (inhomProd (fun k ↦ metropolis q₃ U₃ (2 * log (k + 2))) 0 (n + 1) 2).real {2} := by
      rw [inhomProd_succ, zero_add, Kernel.comp_apply, measureReal_def, measureReal_def,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.singleton_mul_apply_le_bind_apply _ (Kernel.aemeasurable _) _)
    refine le_trans ?_ hstep
    rw [metropolis_real_two]
    have h₁ : (Q 2).real {2} ≤ 1 := measureReal_le_one
    have h₂ : (Q 2).real {2} * (1 / (2 * (n + 2 : ℝ) ^ 2)) ≤ 1 / (2 * (n + 2 : ℝ) ^ 2) :=
      mul_le_of_le_one_left (by positivity) h₁
    have h₃ : 1 / (2 * (n + 2 : ℝ) ^ 2) ≤ 1 / (2 * (n + 1 : ℝ)) - 1 / (2 * (n + 2 : ℝ)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg this this]
    push_cast
    rw [add_assoc (n : ℝ), one_add_one_eq_two]
    linarith

end TauCeti.Examples.Annealing
