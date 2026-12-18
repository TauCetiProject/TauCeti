/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
public import TauCeti.Probability.Process.SkorokhodSpace.StepPath

import TauCeti.Data.Fin.Crossing
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Topology.EMetricSpace.Truncated
import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# J1 convergence by uniformly small time changes

`TauCeti.Cadlag.tendsto_iff_exists_orderIso` characterizes J1 convergence on the half-line
by time changes approaching the identity uniformly on the whole half-line and aligning the
paths uniformly on bounded intervals. For sufficiency even pointwise convergence of the time
changes is enough (`TauCeti.Cadlag.tendsto_of_tendsto_orderIso`).

The log-slope criterion gives a neighborhood basis using a single bounded horizon at a time.
On such a horizon it suffices to interpolate the time changes at the endpoints of a partition
of small oscillation of the limit path. Conversely, a translation beyond a growing horizon
turns locally small displacement into globally small displacement.

The module also gives the J1 continuity of finite step paths with fixed jump times and proves
`TauCeti.Cadlag.tendsto_gridStepPath`: the grid paths defined in `StepPath` converge to the
original path, using the same small-oscillation partition and interpolation machinery.

## Main declarations

* `TauCeti.Cadlag.tendsto_iff_exists_orderIso`: the characterization of J1 convergence by time
  changes with uniformly small displacement and aligned paths.
* `TauCeti.Cadlag.tendsto_of_tendsto_orderIso`: pointwise convergence of the time changes suffices
  for the reverse implication.
* `TauCeti.Cadlag.continuous_finStepPath`: fixed-jump step paths depend continuously on their
  finite-dimensional values.
* `TauCeti.Cadlag.tendsto_gridStepPath`: convergence in J1 of approximations on the grid of
  mesh `1 / (m + 1)`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3 and Remark 5.4, pp. 119–120, and (7.4)–(7.6), pp. 127–128.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  §12, Lemma 1, p. 122, and Theorem 16.1, p. 168.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}

/-- Every positive error bound admits a finite partition whose cells have smaller path
oscillation. -/
private theorem exists_partition_edist_lt (y : Cadlag E) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (v : ℕ) (p : Fin (v + 1) → ℝ≥0), p 0 = 0 ∧ p (Fin.last v) = T + 1 ∧
      StrictMono p ∧ ∀ (j : Fin v), ∀ s ∈ Ico (p j.castSucc) (p j.succ), ∀ r ∈ Ico (p j.castSucc)
        (p j.succ), edist (y s) (y r) < ε := by
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hε one_pos)
  have hδ1 := ENNReal.ofReal_le_one.1 (hδε.le.trans (min_le_right _ _))
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ :=
    letI := PseudoEMetricSpace.truncatedPseudoMetricSpace E
    y.isCadlag.exists_partition_dist_lt (ENNReal.ofReal_pos.1 hδ) (T + 1)
  exact ⟨v, p, hp0.trans bot_eq_zero', hpT, hp, fun j s hs r hr ↦
    (PseudoEMetricSpace.edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt hδ1
      (hosc j s hs r hr)).trans_le (hδε.le.trans (min_le_left _ _))⟩

/-- A finite grid controls the error made in replacing one clock by another. Agreement at
the cuts keeps the two readings in the same half-open cell, even at a jump. -/
private theorem exists_finset_edist_le_of_eqOn (y : Cadlag E) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ r m : ℝ≥0 ≃o ℝ≥0, EqOn m r F → ∀ t ≤ T,
      r.symm (m t) ≤ T + 1 ∧ edist (y (r.symm (m t))) (y t) ≤ ε := by
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ := exists_partition_edist_lt y T hε
  refine ⟨Finset.univ.image p, fun r m he t ht ↦ ?_⟩
  have he' (j) : m (p j) = r (p j) := he (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j, hj, hj'⟩ := Fin.exists_castSucc_le_and_lt_succ p
    (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t)) ((ht.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  have hs : r.symm (m t) ∈ Ico (p j.castSucc) (p j.succ) := by
    rw [mem_Ico, r.le_symm_apply, r.symm_apply_lt, ← he', ← he']
    exact ⟨m.monotone hj, m.strictMono hj'⟩
  refine ⟨hs.2.le.trans ((hp.monotone (Fin.le_last _)).trans_eq hpT), ?_⟩
  exact (hosc j _ hs _ ⟨hj, hj'⟩).le

/-- For fixed jump times `r`, the step path `finStepPath r a` depends continuously on its values
`a` in the J1 topology. -/
theorem continuous_finStepPath {v : ℕ} (r : Fin v → ℝ≥0) :
    Continuous (fun a : Fin (v + 1) → E ↦ finStepPath r a) := by
  let _ := j1PseudoEMetricSpace (E := E)
  refine (LipschitzWith.of_edist_le fun a b ↦ ?_).continuous
  rw [edist_j1PseudoEMetricSpace]
  apply j1EDist_le_of_forall_edist_le
  intro t
  simp only [finStepPath_apply]
  exact edist_le_pi_edist _ _ _

section GridCell

variable [TopologicalSpace E]

omit [PseudoEMetricSpace E] in
/-- An interpolated clock between two cuts makes the grid path read a value from the same cell,
provided the clock agrees with the ceiling-grid targets at both cuts and stays below the horizon. -/
private theorem exists_gridStepPath_eq_of_mem (x : Cadlag E) {m : ℕ} {r : ℝ≥0 ≃o ℝ≥0}
    {u t v : ℝ≥0} (ht : r t < ((m + 1 : ℕ) : ℝ≥0))
    (hu : r u = (⌈((m + 1 : ℕ) : ℝ≥0) * u⌉₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0))
    (hv : r v = (⌈((m + 1 : ℕ) : ℝ≥0) * v⌉₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0))
    (hut : u ≤ t) (htv : t < v) :
    ∃ s ∈ Ico u v, gridStepPath m x (r t) = x s := by
  have hn : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) := by positivity
  refine ⟨((⌊((m + 1 : ℕ) : ℝ≥0) * r t⌋₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)), ?_, ?_⟩
  · constructor
    · rw [le_div_iff₀ hn]
      have hnat : ⌈((m + 1 : ℕ) : ℝ≥0) * u⌉₊ ≤
          ⌊((m + 1 : ℕ) : ℝ≥0) * r t⌋₊ := by
        apply Nat.le_floor
        calc
          (⌈((m + 1 : ℕ) : ℝ≥0) * u⌉₊ : ℕ) = ((m + 1 : ℕ) : ℝ≥0) * r u := by
            rw [hu, mul_div_cancel₀ _ hn.ne']
          _ ≤ ((m + 1 : ℕ) : ℝ≥0) * r t :=
            mul_le_mul_of_nonneg_left (r.monotone hut) hn.le
      calc
        u * ((m + 1 : ℕ) : ℝ≥0) ≤ (⌈((m + 1 : ℕ) : ℝ≥0) * u⌉₊ : ℕ) := by
          simpa only [mul_comm] using Nat.le_ceil (((m + 1 : ℕ) : ℝ≥0) * u)
        _ ≤ (⌊((m + 1 : ℕ) : ℝ≥0) * r t⌋₊ : ℕ) := by exact_mod_cast hnat
    · rw [div_lt_iff₀ hn]
      have hfloor : ⌊((m + 1 : ℕ) : ℝ≥0) * r t⌋₊ <
          ⌈((m + 1 : ℕ) : ℝ≥0) * v⌉₊ := by
        rw [Nat.floor_lt (by positivity)]
        calc
          ((m + 1 : ℕ) : ℝ≥0) * r t < ((m + 1 : ℕ) : ℝ≥0) * r v :=
            mul_lt_mul_of_pos_left (r.strictMono htv) hn
          _ = (⌈((m + 1 : ℕ) : ℝ≥0) * v⌉₊ : ℕ) := by
            rw [hv, mul_div_cancel₀ _ hn.ne']
      simpa only [mul_comm] using Nat.lt_ceil.1 hfloor
  · rw [gridStepPath_apply_of_lt m x ht]

omit [PseudoEMetricSpace E] in
/-- Before the horizon, an interpolant of the ceiling-grid targets makes the grid path read
from the same small-oscillation cell as the input time. -/
private theorem exists_gridStepPath_eq_of_eqOn (x : Cadlag E) (T : ℝ≥0) {v : ℕ}
    (p : Fin (v + 1) → ℝ≥0) (hp0 : p 0 = 0) (hpT : p (Fin.last v) = T + 1)
    {m : ℕ} {r : ℝ≥0 ≃o ℝ≥0} (hn : T + 1 < ((m + 1 : ℕ) : ℝ≥0))
    (hr : ∀ u ∈ Finset.univ.image p,
      r u = (⌈((m + 1 : ℕ) : ℝ≥0) * u⌉₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∃ j : Fin v, ∃ s ∈ Ico (p j.castSucc) (p j.succ),
      gridStepPath m x (r t) = x s ∧ t ∈ Ico (p j.castSucc) (p j.succ) := by
  have hn0 : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) := by positivity
  obtain ⟨j, hjt, hjt'⟩ := Fin.exists_castSucc_le_and_lt_succ p
    (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t)) ((ht.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  have hlast : r (T + 1) ≤ ((m + 1 : ℕ) : ℝ≥0) := by
    rw [← hpT, hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last v))), div_le_iff₀ hn0]
    have hc : ⌈((m + 1 : ℕ) : ℝ≥0) * p (Fin.last v)⌉₊ ≤ (m + 1) ^ 2 := by
      apply Nat.ceil_le.2
      rw [hpT, Nat.cast_pow]
      simpa only [pow_two, mul_comm] using mul_le_mul_of_nonneg_left hn.le hn0.le
    calc
      (⌈((m + 1 : ℕ) : ℝ≥0) * p (Fin.last v)⌉₊ : ℕ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ≥0) := by
        exact_mod_cast hc
      _ = ((m + 1 : ℕ) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) := by rw [Nat.cast_pow, pow_two]
  have hrt : r t < ((m + 1 : ℕ) : ℝ≥0) :=
    (r.strictMono (ht.trans_lt (lt_add_one T))).trans_le hlast
  obtain ⟨s, hs, hval⟩ := exists_gridStepPath_eq_of_mem x hrt
    (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ j.castSucc)))
    (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ j.succ))) hjt hjt'
  exact ⟨j, s, hs, hval, hjt, hjt'⟩

end GridCell

/-- **Grid approximation in J1.** The step paths sampling a càdlàg path on increasingly fine
grids converge to it. -/
theorem tendsto_gridStepPath (x : Cadlag E) :
    Tendsto (fun m : ℕ ↦ gridStepPath m x) atTop (𝓝 x) := by
  rw [(nhds_basis_logSlope x).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨v, p, hp0, hpT, -, hosc⟩ :=
    exists_partition_edist_lt x T hδ
  let F := Finset.univ.image p; let I := insert 0 F
  let c (m : ℕ) (t : ℝ≥0) :=
    (⌈((m + 1 : ℕ) : ℝ≥0) * t⌉₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)
  let good (m : ℕ) := ∀ a ∈ I, ∀ b ∈ I, a < b → c m a < c m b
  -- The fallback gives every index the interpolation lemma's `StrictMonoOn` and `f m 0 = 0`,
  -- and agrees with the ceiling-grid targets eventually.
  let f (m : ℕ) (t : ℝ≥0) := if good m then c m t else t
  -- Here `ℝ≥0` is `Nonneg ℝ` and its coercion to `ℝ` is `Subtype.val`.
  have ceil_cast (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := Nonneg.nat_ceil_coe a
  have hce (t : ℝ≥0) : Tendsto (fun m ↦ c m t) atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.1
    simp only [c, NNReal.coe_div, NNReal.coe_natCast, ← ceil_cast]
    have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    push_cast
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_comm] using h
  have hgood : ∀ᶠ m in atTop, good m := by
    let P := I.product I |>.filter fun q ↦ q.1 < q.2
    have hP : ∀ᶠ m in atTop, ∀ q ∈ P, c m q.1 < c m q.2 :=
      (eventually_all_finset P).2 fun q hq ↦
        (hce _).eventually_lt (hce _) (Finset.mem_filter.1 hq).2
    filter_upwards [hP] with m hm a ha b hb hab
    exact hm (a, b) (by simp [P, ha, hb, hab])
  have hf (m : ℕ) : StrictMonoOn (f m) (insert 0 (F : Set ℝ≥0)) :=
    fun a ha b hb hab ↦ by
      by_cases h : good m
      · simp only [f, ite_eq_left h]
        exact h a (by simpa [I] using ha) b (by simpa [I] using hb) hab
      · simpa only [f, ite_eq_right h] using hab
  have hflim (t : ℝ≥0) : Tendsto (fun m ↦ f m t) atTop (𝓝 t) := by
    apply (hce t).congr'
    filter_upwards [hgood] with m hm
    simp only [f, ite_eq_left hm]
  obtain ⟨r, hr, he⟩ := F.exists_tendsto_logSlope_eqOn_of_strictMonoOn (f := f) hf
    (fun m ↦ by simp [f, c]) fun t _ ↦ hflim t
  filter_upwards [hr.eventually_lt_const hε, hgood, ((tendsto_natCast_atTop_atTop
    (R := ℝ≥0)).comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (T + 1)] with m hm hgm hn
  refine ⟨r m, hm, lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) hδε⟩
  have hre : ∀ u ∈ Finset.univ.image p, r m u = c m u := fun u hu ↦ by
    simpa only [f, ite_eq_left hgm] using he m hu
  obtain ⟨j, s, hs, hval, htcell⟩ := exists_gridStepPath_eq_of_eqOn x T p hp0 hpT hn hre ht
  simpa only [hval] using (hosc j _ hs _ htcell).le

/-- Pointwise convergence of the clocks to the identity suffices for J1 convergence
when the paths after time change converge uniformly on every bounded interval. -/
theorem tendsto_of_tendsto_orderIso {r : ι → ℝ≥0 ≃o ℝ≥0}
    (hr : ∀ t, Tendsto (fun i ↦ r i t) l (𝓝 t))
    (hx : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0)) :
    Tendsto x l (𝓝 y) := by
  rw [(nhds_basis_logSlope y).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨F, hF⟩ := exists_finset_edist_le_of_eqOn y T (ENNReal.half_pos hδ.ne')
  obtain ⟨m, hm, he⟩ := F.exists_tendsto_logSlope_eqOn (r := r) fun t _ ↦ hr t
  filter_upwards [hm.eventually_lt_const hε,
    (hx (T + 1)).eventually_le_const (ENNReal.half_pos hδ.ne')] with i hi hxi
  refine ⟨m i, hi, lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) hδε⟩
  obtain ⟨hs, hy⟩ := hF (r i) (m i) (he i) t ht
  have hxy : edist (x i (m i t)) (y ((r i).symm (m i t))) ≤ δ / 2 := by
    simpa only [OrderIso.apply_symm_apply] using
      (iSup₂_le_iff.1 hxi ((r i).symm (m i t)) hs)
  exact (edist_triangle _ _ _).trans ((add_le_add hxy hy).trans_eq (ENNReal.add_halves δ))

/-- **J1 convergence on the half-line.** A family converges exactly when some time changes
with globally vanishing displacement align the paths uniformly on every bounded horizon. -/
theorem tendsto_iff_exists_orderIso :
    Tendsto x l (𝓝 y) ↔ ∃ r : ι → ℝ≥0 ≃o ℝ≥0,
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_logSlope.1 h
    obtain ⟨m, hm, he⟩ := OrderIso.exists_tendsto_iSup_edist_eqOn_Iic
      (OrderIso.tendsto_iSup_Iic_edist_of_tendsto_logSlope hr)
    refine ⟨m, hm, fun T ↦ (hx T).congr' ?_⟩
    filter_upwards [he T] with i hi
    exact iSup_congr fun t ↦ iSup_congr fun ht ↦ by rw [hi ht]
  · rintro ⟨r, hr, hx⟩
    refine tendsto_of_tendsto_orderIso (r := r) (fun t ↦ ?_) hx
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ ↦ zero_le) fun i ↦ le_iSup (fun s ↦ edist (r i s) s) t

end TauCeti.Cadlag
