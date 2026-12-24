/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit

import TauCeti.Topology.Order.FiniteFamily
import TauCeti.Topology.Order.Monotone.GeneralizedInverse

/-!
# Interpolating time changes on a finite grid

Targets fixing zero and strictly increasing on a finite grid with zero adjoined admit interpolants
of vanishing log-slope that agree with them on the grid when they converge pointwise to the
identity. In particular, time changes converging pointwise to the identity admit such interpolants.
Without monotonicity, targets fixing zero and converging pointwise to the identity on the grid admit
time changes of vanishing log-slope that eventually agree with them there
(`Finset.exists_tendsto_logSlope_eventually_eqOn`). This applies to the infima of the upper level
sets of monotone functions converging to a strictly increasing one
(`Finset.exists_tendsto_logSlope_eventually_apply_eq_csInf`).

The construction follows the finite grid argument of S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3, Proposition 5.3
and (5.17), pp. 119–120. As in `OrderIso.exists_logSlope_lt_forall_apply_mem`, we
interpolate by composing kinks in order of increasing time.
-/

public section

open Filter OrderIso Set
open scoped ENNReal NNReal Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0 ≃o ℝ≥0}

/-- If targets fix zero, are strictly increasing on a finite grid with zero adjoined and converge
pointwise to the identity there, they can be matched exactly by time changes whose log-slopes tend
to zero. -/
theorem Finset.exists_tendsto_logSlope_eqOn_of_strictMonoOn {f : ι → ℝ≥0 → ℝ≥0}
    (F : Finset ℝ≥0) (hf : ∀ i, StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0)))
    (hf0 : ∀ i, f i 0 = 0) (hr : ∀ t ∈ F, Tendsto (fun i ↦ f i t) l (𝓝 t)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ i, EqOn (m i) (f i) F := by
  induction F using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ ↦ .refl _, ?_, by simp⟩
    simp only [logSlope_refl]
    exact tendsto_const_nhds
  | insert a s has ih =>
    obtain ⟨m, hm, he⟩ := ih (fun i ↦ (hf i).mono <| by
      exact Set.insert_subset_insert (by simp)) fun t ht ↦ hr t (Finset.mem_insert_of_mem ht)
    have hm0 (i) : m i 0 = 0 := by simpa only [bot_eq_zero'] using (m i).map_bot
    rcases eq_zero_or_pos a with rfl | ha
    · refine ⟨m, hm, fun i t ht ↦ ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact (hm0 i).trans (hf0 i).symm
      · exact he i ht
    -- Bend after the last matched time, using zero if this is the first point.
    let c := s.sup id
    have hc : c < a := (Finset.sup_lt_iff (bot_eq_zero'.trans_lt ha)).2 has
    have hs : c ∈ insert 0 (s : Set ℝ≥0) := by
      have h := Finset.sup_mem_of_nonempty (f := id) (Finset.insert_nonempty 0 s)
      simpa [c, Finset.sup_insert] using h
    have hmc (i) : m i c = f i c := by
      rcases hs with hc0 | hc
      · rw [hc0, hm0, hf0]
      · exact he i hc
    let σ (i) := (f i a - m i c) / (m i a - m i c)
    have hden (i) := tsub_pos_of_lt ((m i).strictMono hc)
    have hnum (i) := (hmc i).trans_lt (hf i (Set.insert_subset_insert (by simp) hs) (by simp) hc)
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

/-- If time changes converge pointwise to the identity on a finite grid, they can be matched
exactly on that grid by time changes whose log-slopes tend to zero. -/
theorem Finset.exists_tendsto_logSlope_eqOn (F : Finset ℝ≥0)
    (hr : ∀ t ∈ F, Tendsto (fun i ↦ r i t) l (𝓝 t)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ i, EqOn (m i) (r i) F := by
  exact F.exists_tendsto_logSlope_eqOn_of_strictMonoOn
    (fun i ↦ (r i).strictMono.strictMonoOn _)
    (fun i ↦ by simpa only [← bot_eq_zero'] using (r i).map_bot) hr

/-- If targets eventually fix zero and converge pointwise to the identity on a finite grid, some
time changes whose log-slopes tend to zero eventually agree with them on the grid. No monotonicity
is assumed: the targets are eventually strictly increasing on the grid. -/
theorem Finset.exists_tendsto_logSlope_eventually_eqOn {f : ι → ℝ≥0 → ℝ≥0} (F : Finset ℝ≥0)
    (hf0 : ∀ᶠ i in l, f i 0 = 0) (hf : ∀ t ∈ F, Tendsto (fun i ↦ f i t) l (𝓝 t)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ᶠ i in l, EqOn (m i) (f i) F := by
  classical
  have hgood : ∀ᶠ i in l, f i 0 = 0 ∧ StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0)) := by
    refine hf0.and <| strictMonoOn_id.eventually_of_tendsto (F.finite_toSet.insert 0) ?_
    rintro t (rfl | ht)
    · exact tendsto_const_nhds.congr' (hf0.mono fun _ hi ↦ hi.symm)
    · exact hf t ht
  -- Use the identity at the indices where the targets are not suitable.
  let g (i : ι) : ℝ≥0 → ℝ≥0 :=
    if f i 0 = 0 ∧ StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0)) then f i else id
  have hgf : ∀ᶠ i in l, g i = f i := hgood.mono fun _ hi ↦ ite_eq_left hi
  obtain ⟨m, hm, hmg⟩ := F.exists_tendsto_logSlope_eqOn_of_strictMonoOn (f := g) (l := l)
    (fun i ↦ by
      by_cases hi : f i 0 = 0 ∧ StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0))
      · simpa only [g, ite_eq_left hi] using hi.2
      · simpa only [g, ite_eq_right hi] using strictMonoOn_id)
    (fun i ↦ by
      by_cases hi : f i 0 = 0 ∧ StrictMonoOn (f i) (insert 0 (F : Set ℝ≥0))
      · simpa only [g, ite_eq_left hi] using hi.1
      · simp only [g, ite_eq_right hi, id_eq])
    fun t ht ↦ (hf t ht).congr' (hgf.mono fun _ hi ↦ (congrFun hi t).symm)
  exact ⟨m, hm, hgf.mono fun i hi ↦ hi ▸ hmg i⟩

/-- Let monotone functions `z i` with values in a linear order converge to a strictly increasing `g`
at the points of a dense set. On any finite set `F` of times, some time changes whose log-slopes
tend to zero eventually send each nonzero `u ∈ F` to the infimum of the times `s` with
`g u ≤ z i s`. The time `0` is excluded because time changes fix it, while that infimum may be
positive for `u = 0`. -/
theorem Finset.exists_tendsto_logSlope_eventually_apply_eq_csInf {Y : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [OrderClosedTopology Y] {z : ι → ℝ≥0 → Y} {g : ℝ≥0 → Y} {S : Set ℝ≥0}
    (F : Finset ℝ≥0) (hz : ∀ᶠ i in l, Monotone (z i)) (hS : Dense S)
    (hzg : ∀ t ∈ S, Tendsto (fun i ↦ z i t) l (𝓝 (g t))) (hg : StrictMono g) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ u ∈ F, u ≠ 0 → m i u = sInf {s | g u ≤ z i s} := by
  let f (i : ι) (u : ℝ≥0) : ℝ≥0 := if u = 0 then 0 else sInf {s | g u ≤ z i s}
  have hf (u : ℝ≥0) : Tendsto (fun i ↦ f i u) l (𝓝 u) := by
    rcases eq_or_ne u 0 with rfl | hu
    · simpa [f] using tendsto_const_nhds
    simp only [f, hu, ite_false]
    refine hS.tendsto_csInf_setOf_le hzg hz (fun s hs ↦ hg hs) (fun s hs ↦ hg hs) ?_
    obtain ⟨c, hcS, huc⟩ := hS.exists_gt u
    filter_upwards [(hzg c hcS).eventually_const_lt (hg huc)] with i hi
    exact ⟨c, hi.le⟩
  obtain ⟨m, hm, he⟩ := F.exists_tendsto_logSlope_eventually_eqOn (f := f) (l := l)
    (.of_forall fun i ↦ by simp [f]) fun u _ ↦ hf u
  refine ⟨m, hm, he.mono fun i hi u hu hu0 ↦ ?_⟩
  simpa only [f, hu0, ite_false] using hi hu
