/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit

/-!
# Interpolating time changes on a finite grid

Time changes converging pointwise to the identity on a finite grid admit interpolants
of vanishing log-slope that agree with them on the grid.

The construction follows the finite grid argument of S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3, Proposition 5.3
and (5.17), pp. 119–120. As in `OrderIso.exists_logSlope_lt_forall_apply_mem`, we
interpolate by composing kinks in order of increasing time.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace OrderIso

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0 ≃o ℝ≥0}

/-- If time changes converge pointwise to the identity on a finite grid, they can be matched
exactly on that grid by time changes whose log-slopes tend to zero. -/
theorem exists_tendsto_logSlope_eqOn (F : Finset ℝ≥0)
    (hr : ∀ t ∈ F, Tendsto (fun i ↦ r i t) l (𝓝 t)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ i, EqOn (m i) (r i) F := by
  induction F using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ ↦ .refl _, ?_, by simp⟩
    simp only [logSlope_refl]
    exact tendsto_const_nhds
  | insert a s has ih =>
    obtain ⟨m, hm, he⟩ := ih fun t ht ↦ hr t (Finset.mem_insert_of_mem ht)
    rcases eq_zero_or_pos a with rfl | ha
    · refine ⟨m, hm, fun i t ht ↦ ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [← bot_eq_zero', map_bot]
      · exact he i ht
    -- Bend after the last matched time, using zero if this is the first point.
    let c := s.sup id
    have hc : c < a := (Finset.sup_lt_iff ha).2 has
    have hmc (i) : m i c = r i c := by
      simp only [c, map_finset_sup, Function.comp_id]
      exact Finset.sup_congr rfl fun _ ht ↦ he i ht
    let σ (i) := (r i a - m i c) / (m i a - m i c)
    have hden (i) := tsub_pos_of_lt ((m i).strictMono hc)
    have hnum (i) : m i c < r i a := by rw [hmc]; exact (r i).strictMono hc
    have hσ (i) : 0 < σ i := div_pos (tsub_pos_of_lt (hnum i)) (hden i)
    have hlim : Tendsto σ l (𝓝 1) := by
      have h₁ := tendsto_apply_of_tendsto_logSlope hm c
      have h₂ := tendsto_apply_of_tendsto_logSlope hm a
      have h₃ := hr a (Finset.mem_insert_self a s)
      simpa only [σ, Pi.div_def, div_self (tsub_pos_of_lt hc).ne'] using
        (h₃.sub h₁).div (h₂.sub h₁) (tsub_pos_of_lt hc).ne'
    let k (i) := NNReal.kinkOrderIso (m i c) (σ i) (hσ i)
    have hk : Tendsto (fun i ↦ (k i).logSlope) l (𝓝 0) := by
      simpa only [k, logSlope_kinkOrderIso, NNReal.coe_one, Real.log_one, abs_zero,
        ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
          ((NNReal.tendsto_coe.2 hlim).log (by simp)).abs
    refine ⟨fun i ↦ (m i).trans (k i), ?_, fun i t ht ↦ ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hm.add hk) (fun _ ↦ zero_le) (fun _ ↦ logSlope_trans_le _ _)
    rw [trans_apply]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [NNReal.kinkOrderIso_of_ge ((m i).monotone hc.le), div_mul_cancel₀ _ (hden i).ne',
        add_tsub_cancel_of_le (hnum i).le]
    · have htc : t ≤ c := Finset.le_sup (f := id) ht
      rw [NNReal.kinkOrderIso_of_le ((m i).monotone htc)]
      exact he i ht

end OrderIso
