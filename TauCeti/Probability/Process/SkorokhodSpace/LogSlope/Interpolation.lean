/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit

/-!
# Modifying time changes on the half-line

Two constructions relate the time penalties used in the J1 topology. Time changes converging
pointwise to the identity admit interpolants of vanishing log-slope on any fixed finite grid.
In the other direction, time changes of vanishing log-slope can be made uniformly close to the
identity on the whole half-line while eventually preserving each bounded initial interval.

The constructions follow the finite grid and translation ideas of S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3, Proposition 5.3
and (5.17)–(5.18), pp. 119–120. As in `OrderIso.exists_logSlope_lt_forall_apply_mem`, we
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

/-- A time change can be modified beyond `T` so its distance from the identity remains
constant from `T` onwards. -/
theorem exists_eqOn_Iic_edist_eq (e : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, EqOn m e (Iic T) ∧ ∀ t, edist (m t) t = edist (e (min t T)) (min t T) := by
  let f (r : ℝ≥0 ≃o ℝ≥0) (c t : ℝ≥0) := r (min t c) + (t - c)
  have inv (r : ℝ≥0 ≃o ℝ≥0) (c t : ℝ≥0) : f r.symm (r c) (f r c t) = t := by
    rcases le_total t c with h | h
    · simp [f, min_eq_left h, tsub_eq_zero_of_le h, min_eq_left (r.monotone h),
        tsub_eq_zero_of_le (r.monotone h)]
    · simp only [f, min_eq_right h, min_eq_right le_self_add, symm_apply_apply,
        add_tsub_cancel_left, add_tsub_cancel_of_le h]
  have mono (r : ℝ≥0 ≃o ℝ≥0) (c : ℝ≥0) : Monotone (f r c) := fun _ _ h ↦
    add_le_add (r.monotone (min_le_min_right c h)) (tsub_le_tsub_right h c)
  let m := Equiv.toOrderIso
    { toFun := f e T
      invFun := f e.symm (e T)
      left_inv := inv e T
      right_inv := fun t ↦ by simpa using inv e.symm (e T) t }
    (mono e T) (mono e.symm (e T))
  have hm (t) : m t = e (min t T) + (t - T) := rfl
  refine ⟨m, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [hm, min_eq_left (mem_Iic.1 ht), tsub_eq_zero_of_le (mem_Iic.1 ht), add_zero]
  · simp only [hm, edist_dist, NNReal.dist_eq, NNReal.coe_add]
    have h := congrArg NNReal.toReal (tsub_add_min (a := t) (b := T))
    rw [NNReal.coe_add] at h
    congr 2
    linarith

/-- Time changes of vanishing log-slope approach the identity uniformly on bounded intervals. -/
theorem tendsto_iSup_Iic_edist_of_tendsto_logSlope
    (hr : Tendsto (fun i ↦ (r i).logSlope) l (𝓝 0)) (T : ℝ≥0) :
    Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (r i t) t) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ ENNReal.ofReal (T * (Real.exp (r i).logSlope.toReal - 1)))
      l (𝓝 0) := by
    have hγ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hr
    simpa using ENNReal.tendsto_ofReal ((hγ.rexp.sub_const 1).const_mul (T : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hr.eventually_lt_const ENNReal.zero_lt_top] with i hi
  refine iSup₂_le fun t ht ↦ ?_
  rw [edist_dist, NNReal.dist_eq]
  exact ENNReal.ofReal_le_ofReal (((r i).abs_sub_le_mul_exp_logSlope hi.ne t).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht)
      (sub_nonneg.2 (Real.one_le_exp ENNReal.toReal_nonneg))))

/-- Time changes approaching the identity uniformly on bounded intervals can be replaced by
globally uniformly convergent ones, eventually unchanged on each such interval. -/
theorem exists_tendsto_iSup_edist_eqOn_Iic
    (hr : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (r i t) t) l (𝓝 0)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ ⨆ t, edist (m i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, ∀ᶠ i in l, EqOn (m i) (r i) (Iic T) := by
  -- Continue by translation at the largest integer horizon satisfying its own error bound.
  -- If these horizons are unbounded, the original clock already works on the half-line.
  let S (i) := {n : ℕ | (⨆ t ∈ Iic (n : ℝ≥0), edist (r i t) t) ≤ (n : ℝ≥0∞)⁻¹}
  have adapt (i) : ∃ m : ℝ≥0 ≃o ℝ≥0, ∀ n ∈ S i,
      (⨆ t, edist (m t) t) ≤ (n : ℝ≥0∞)⁻¹ ∧ EqOn m (r i) (Iic (n : ℝ≥0)) := by
    have bound {n : ℕ} (hn : n ∈ S i) {t : ℝ≥0} (ht : t ≤ n) :
        edist (r i t) t ≤ (n : ℝ≥0∞)⁻¹ :=
      iSup₂_le_iff.1 (mem_ofPred.1 hn) t ht
    by_cases hb : BddAbove (S i)
    · have hN := Nat.sSup_mem (s := S i) ⟨0, by simp [S]⟩ hb
      obtain ⟨m, he, hd⟩ := (r i).exists_eqOn_Iic_edist_eq ↑(sSup (S i) : ℕ)
      refine ⟨m, fun n hn ↦ ⟨?_, he.mono (Iic_subset_Iic.2 (Nat.cast_le.2 (le_csSup hb hn)))⟩⟩
      refine iSup_le fun t ↦ ?_
      rw [hd]
      exact (bound hN (min_le_right _ _)).trans (ENNReal.inv_le_inv.2
        (Nat.cast_le.2 (le_csSup hb hn)))
    refine ⟨r i, fun n _ ↦ ⟨iSup_le fun t ↦ ?_, fun _ _ ↦ rfl⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    obtain ⟨N, hN, hlt⟩ := not_bddAbove_iff.1 hb (max k n)
    exact (bound hN (hk.trans (Nat.cast_le.2 ((le_max_left _ _).trans hlt.le)))).trans
      (ENNReal.inv_le_inv.2 (Nat.cast_le.2 ((le_max_right _ _).trans hlt.le)))
  choose m hm using adapt
  have hs (n : ℕ) : ∀ᶠ i in l, n ∈ S i :=
    (hr n).eventually_le_const (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨m, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const hε).exists
    exact (hs n).mono fun i hi ↦ (hm i n hi).1.trans hn
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (hs n).mono fun i hi ↦ (hm i n hi).2.mono (Iic_subset_Iic.2 hn)

end OrderIso
