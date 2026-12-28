/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
public import TauCeti.Probability.Process.SkorokhodSpace.StepPath
public import TauCeti.Probability.Process.SkorokhodSpace.TimeChange

import TauCeti.Data.Fin.Crossing
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.Instances.NNReal.UniformGrid
import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Monotone.GeneralizedInverse
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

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

The module also gives the J1 continuity of finite step paths, in their values for fixed jump times
and jointly in their values and jump times when these are positive and distinct, and proves
`TauCeti.Cadlag.tendsto_gridStepPath`: the grid paths defined in `StepPath` converge to the
original path, using the same small-oscillation partition and interpolation machinery.

## Main declarations

* `TauCeti.Cadlag.exists_finset_edist_le_of_eqOn`: time changes that agree on a suitable finite set
  of times are interchangeable on a bounded horizon, up to a small error in the path.
* `TauCeti.Cadlag.tendsto_iff_exists_orderIso`: the characterization of J1 convergence by time
  changes with uniformly small displacement and aligned paths.
* `TauCeti.Cadlag.tendsto_of_tendsto_orderIso`: pointwise convergence of the time changes suffices
  for the reverse implication.
* `TauCeti.Cadlag.exists_orderIso_tendstoLocallyUniformly_of_tendsto`: time changes aligning
  a J1-convergent family locally uniformly, with inverses tending uniformly to the identity.
* `Filter.Tendsto.exists_orderIso_tendsto_edist_cadlag_apply`: near any time `t`, the values of a
  J1-convergent family are close to values of the limit at aligned times.
* `TauCeti.Cadlag.tendsto_iff_exists_orderIso_tendstoLocallyUniformly`: the characterization of J1
  convergence by time changes tending pointwise to the identity and aligning the paths locally
  uniformly.
* `TendstoLocallyUniformly.eventually_forall_edist_cadlag_lt`: time changes aligning a family of
  functions with a càdlàg path can be replaced on `[0, T]` by others that agree with them at the
  large jumps of that path.
* `TauCeti.Cadlag.tendsto_of_forall_apply_eq`: applying varying maps to the values of a
  J1-convergent family preserves J1 convergence, if the maps converge jointly with their argument.
* `TauCeti.Cadlag.isClosed_setOf_monotone`: the monotone paths form a J1-closed set.
* `TauCeti.Cadlag.tendsto_timeChange`: paths changed by time changes tending pointwise to the
  identity converge to the path.
* `TauCeti.Cadlag.continuous_timeChange`: a fixed time change acts continuously.
* `TauCeti.Cadlag.exists_orderIso_apply_eq_of_tendsto_of_continuousAt`: time changes realizing J1
  convergence can be chosen to send a continuity time `s` of the limit to prescribed times that
  tend to `s`, and are `0` exactly when `s` is.
* `TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt`: time changes realizing J1
  convergence can be chosen to fix a continuity time of the limit.
* `TauCeti.Cadlag.continuousAt_finStepPath`: step paths depend jointly continuously on their jump
  times and values, at positive distinct jump times.
* `TauCeti.Cadlag.continuous_finStepPath`: fixed-jump step paths depend continuously on their
  finite-dimensional values.
* `TauCeti.Cadlag.tendsto_gridStepPath`: convergence in J1 of approximations on the grid of
  mesh `1 / (m + 1)`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3 and Remark 5.4, pp. 119–120, and (7.4)–(7.6), pp. 127–128.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  §12, Lemma 1, p. 122, §16, Lemma 1, p. 167, and Theorem 16.1, p. 168.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}

/-- **Replacing one time change by another.** For every path `y`, horizon `T` and `ε > 0` there is a
finite set `F` of times such that, whenever the time changes `m` and `r` agree on `F`, the path
`y ∘ r⁻¹ ∘ m` is within `ε` of `y` on `[0, T]`, where `r⁻¹ ∘ m` is at most `T + 1`. -/
theorem exists_finset_edist_le_of_eqOn (y : Cadlag E) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ r m : ℝ≥0 ≃o ℝ≥0, EqOn m r F → ∀ t ≤ T,
      r.symm (m t) ≤ T + 1 ∧ edist (y (r.symm (m t))) (y t) ≤ ε := by
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ := y.isCadlag.exists_partition_edist_lt hε (T + 1)
  rw [bot_eq_zero'] at hp0
  refine ⟨Finset.univ.image p, fun r m he t ht ↦ ?_⟩
  have he' (j) : m (p j) = r (p j) := he (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j, hj, hj'⟩ := Fin.exists_castSucc_le_and_lt_succ p
    (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t)) ((ht.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  -- Agreement at the cuts keeps the two readings in the same half-open cell, even at a jump.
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

/-- **Joint continuity of step paths.** At positive and distinct jump times `r`, the step path
`finStepPath r a` depends J1-continuously on the pair `(r, a)`. Positivity cannot be dropped: the
paths `1_{[1/n, ∞)}` do not converge to the constant path `1`. -/
theorem continuousAt_finStepPath {v : ℕ} {r : Fin v → ℝ≥0} (hr0 : ∀ j, 0 < r j)
    (hr : Function.Injective r) (a : Fin (v + 1) → E) :
    ContinuousAt (fun q : (Fin v → ℝ≥0) × (Fin (v + 1) → E) ↦ finStepPath q.1 q.2) (r, a) := by
  classical
  -- The map sending `r j` to `q.1 j`, and fixing the other times.
  let g (q : (Fin v → ℝ≥0) × (Fin (v + 1) → E)) : ℝ≥0 → ℝ≥0 := Function.extend r q.1 id
  have hgr (q) (j) : g q (r j) = q.1 j := hr.extend_apply _ _ _
  have hg0 (q) : g q 0 = 0 :=
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ (hr0 j).ne' hj
  obtain ⟨m, hm, hmg⟩ := (Finset.univ.image r).exists_tendsto_logSlope_eventually_eqOn
    (f := g) (l := 𝓝 (r, a)) (Eventually.of_forall hg0) (by
      simp only [Finset.forall_mem_image, hgr]
      exact fun j _ ↦ ((continuous_apply j).comp continuous_fst).tendsto _)
  refine tendsto_iff_exists_logSlope.2 ⟨m, hm, fun T ↦ ?_⟩
  have ha : Tendsto (fun q : (Fin v → ℝ≥0) × (Fin (v + 1) → E) ↦ edist q.2 a)
      (𝓝 (r, a)) (𝓝 0) := by
    simpa using (tendsto_iff_edist_tendsto_0.1 (continuous_snd.tendsto (r, a)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hmg] with q hq
  -- The time change `m q` moves the jump times `r` to `q.1`, so only the values differ.
  have hmr : q.1 = fun j ↦ m q (r j) := funext fun j ↦ by
    rw [hq (Finset.mem_coe.2 (Finset.mem_image_of_mem r (Finset.mem_univ j))), hgr]
  refine iSup₂_le fun t _ ↦ ?_
  rw [hmr, OrderIso.finStepPath_comp_apply, finStepPath_apply, finStepPath_apply]
  exact edist_le_pi_edist _ _ _

section GridCell

variable [TopologicalSpace E]

omit [PseudoEMetricSpace E] in
/-- An interpolated clock between two cuts makes the grid path read a value from the same cell,
provided the clock agrees with the ceiling-grid targets at both cuts and the input is below
the horizon. -/
private theorem exists_gridStepPath_eq_of_mem (x : Cadlag E) {m : ℕ} {r : ℝ≥0 ≃o ℝ≥0}
    {u t v : ℝ≥0} (ht : r t < ((m + 1 : ℕ) : ℝ≥0))
    (hu : r u = NNReal.ceilGrid m u)
    (hv : r v = NNReal.ceilGrid m v)
    (hut : u ≤ t) (htv : t < v) :
    ∃ s ∈ Ico u v, gridStepPath m x (r t) = x s := by
  refine ⟨((⌊((m + 1 : ℕ) : ℝ≥0) * r t⌋₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)), ?_, ?_⟩
  · constructor
    · exact (NNReal.ceilGrid_le_iff m).1 (hu ▸ r.monotone hut)
    · exact (lt_iff_lt_of_le_iff_le (NNReal.ceilGrid_le_iff m)).1
        (hv ▸ r.strictMono htv)
  · rw [gridStepPath_apply_of_lt m x ht]

omit [PseudoEMetricSpace E] in
/-- Before the horizon, an interpolant of the ceiling-grid targets makes the grid path read
from the same small-oscillation cell as the input time. -/
private theorem exists_gridStepPath_eq_of_eqOn (x : Cadlag E) (T : ℝ≥0) {v : ℕ}
    (p : Fin (v + 1) → ℝ≥0) (hp0 : p 0 = 0) (hpT : p (Fin.last v) = T + 1)
    {m : ℕ} {r : ℝ≥0 ≃o ℝ≥0} (hn : T + 1 < ((m + 1 : ℕ) : ℝ≥0))
    (hr : ∀ u ∈ Finset.univ.image p,
      r u = NNReal.ceilGrid m u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∃ j : Fin v, ∃ s ∈ Ico (p j.castSucc) (p j.succ),
      gridStepPath m x (r t) = x s ∧ t ∈ Ico (p j.castSucc) (p j.succ) := by
  obtain ⟨j, hjt, hjt'⟩ := Fin.exists_castSucc_le_and_lt_succ p
    (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t)) ((ht.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  have hlast : r (T + 1) ≤ ((m + 1 : ℕ) : ℝ≥0) := by
    rw [← hpT, hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last v)))]
    exact NNReal.ceilGrid_le_of_le (hpT.le.trans hn.le)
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
    x.isCadlag.exists_partition_edist_lt hδ (T + 1)
  rw [bot_eq_zero'] at hp0
  obtain ⟨r, hr, he⟩ := (Finset.univ.image p).exists_tendsto_logSlope_eventually_eqOn
    (f := NNReal.ceilGrid) (l := atTop) (by simp) fun t _ ↦ NNReal.tendsto_ceilGrid_atTop t
  filter_upwards [hr.eventually_lt_const hε, he, ((tendsto_natCast_atTop_atTop
    (R := ℝ≥0)).comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (T + 1)] with m hm hre hn
  refine ⟨r m, hm, lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) hδε⟩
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

/-- If time changes converge pointwise to the identity, then the changed paths converge to the
path. -/
theorem tendsto_timeChange {e : ι → ℝ≥0 ≃o ℝ≥0} (he : ∀ t, Tendsto (fun i ↦ e i t) l (𝓝 t))
    (y : Cadlag E) : Tendsto (fun i ↦ y.timeChange (e i)) l (𝓝 y) :=
  tendsto_of_tendsto_orderIso (r := fun i ↦ (e i).symm)
    (OrderIso.tendsto_symm_apply (e₀ := .refl _) he) fun T ↦ by simpa using tendsto_const_nhds

/-- A fixed time change of the half-line acts continuously on the J1 space. -/
theorem continuous_timeChange (c : ℝ≥0 ≃o ℝ≥0) :
    Continuous fun x : Cadlag E ↦ x.timeChange c := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨r, hr, hxr⟩ := tendsto_iff_exists_logSlope.1 (tendsto_id (x := 𝓝 y))
  -- Conjugate the clocks aligning the paths by `c`.
  refine tendsto_of_tendsto_orderIso (r := fun z ↦ (c.trans (r z)).trans c.symm)
    (fun t ↦ ?_) fun T ↦ ?_
  · simpa [Function.comp_def] using (c.symm.continuous.tendsto (c t)).comp
      (OrderIso.tendsto_apply_of_tendsto_logSlope hr (c t))
  · refine tendsto_nhds_bot_mono' (hxr (c T)) fun z ↦ iSup₂_le fun t ht ↦ ?_
    simpa using le_iSup₂ (f := fun u (_ : u ∈ Iic (c T)) ↦ edist (z (r z u)) (y u)) (c t)
      (c.monotone ht)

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
    exact tendsto_of_tendsto_orderIso (r := r) (OrderIso.tendsto_apply_of_tendsto_iSup_edist hr) hx

/-- **Aligning a J1-convergent family.** If `x i → y` in the J1 topology, some time changes `r i`
align the paths, `x i ∘ r i → y` locally uniformly, while their inverses tend uniformly to the
identity. The inverses allow removal of the time changes where the limit is continuous. -/
theorem exists_orderIso_tendstoLocallyUniformly_of_tendsto (h : Tendsto x l (𝓝 y)) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun i ↦ ⇑(r i).symm) id l ∧
      TendstoLocallyUniformly (fun i t ↦ x i (r i t)) y l := by
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso.1 h
  refine ⟨r, ?_, ?_⟩
  · rw [EMetric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hr.eventually_lt_const hε] with i hi t
    simpa only [OrderIso.apply_symm_apply, id_eq] using
      (le_iSup (fun s ↦ edist (r i s) s) ((r i).symm t)).trans_lt hi
  · refine tendstoLocallyUniformly_of_forall_exists_nhds fun t ↦
      ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t),
        tendstoUniformlyOn_iff_tendsto_iSup_edist.2 (hx (t + 1))⟩

/-- **Aligned times.** If `x i → y` in the J1 topology, some time changes `r i`, tending to the
identity together with their inverses, make the value `x i u` close to the value of `y` at the time
`r i u`, as `i` and `u → t` vary. -/
theorem _root_.Filter.Tendsto.exists_orderIso_tendsto_edist_cadlag_apply (h : Tendsto x l (𝓝 y)) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, ∀ t, Tendsto (fun i ↦ (r i).symm t) l (𝓝 t) ∧
      Tendsto (fun p : ι × ℝ≥0 ↦ r p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 t) ∧
      Tendsto (fun p : ι × ℝ≥0 ↦ edist (x p.1 p.2) (y (r p.1 p.2))) (l ×ˢ 𝓝 t) (𝓝 0) := by
  obtain ⟨r, hr, hx⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto h
  refine ⟨fun i ↦ (r i).symm, fun t ↦ ?_⟩
  have hσ : Tendsto (fun p : ι × ℝ≥0 ↦ (r p.1).symm p.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
    tendsto_snd.congr_uniformity
      (tendstoLocallyUniformly_iff_forall_tendsto.1 hr.tendstoLocallyUniformly t)
  have hrt : Tendsto (fun i ↦ r i t) l (𝓝 t) :=
    hr.tendsto_apply_iff.1 (by simpa only [OrderIso.symm_apply_apply] using tendsto_const_nhds)
  refine ⟨hrt, hσ, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  have h := (tendstoLocallyUniformly_iff_forall_tendsto.1 hx t).comp (tendsto_fst.prodMk hσ)
  filter_upwards [h.eventually (edist_mem_uniformity hε)] with p hp
  simpa only [Function.comp_apply, OrderIso.apply_symm_apply, edist_comm] using hp.le

/-- The monotone càdlàg paths form a closed set in the J1 topology. -/
theorem isClosed_setOf_monotone [Preorder E] [OrderClosedTopology E] :
    IsClosed {y : Cadlag E | Monotone y} := by
  refine isClosed_iff_frequently.2 fun y hy ↦ ?_
  obtain ⟨r, -, hr⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
    (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))
  exact monotone_of_frequently_monotone_of_tendsto
    (hy.mono fun z hz ↦ Monotone.comp hz (r z).monotone) fun t ↦ hr.tendsto_at t

/-- **Applying converging maps to J1-convergent paths.** Let `y i → y₀` in the J1 topology, and let
`F i b → f a` jointly in the index and in `b → a`, for every `a` in the closure of the values of
`y₀` on any bounded horizon. If `w i` is eventually the path `t ↦ F i (y i t)` and `w₀` is the path
`t ↦ f (y₀ t)`, then `w i → w₀` in the J1 topology. The left limits of `y₀` lie in these closures,
which is why its values alone would not suffice. -/
theorem tendsto_of_forall_apply_eq {X : Type*} [PseudoEMetricSpace X] {y : ι → Cadlag X}
    {y₀ : Cadlag X} {w : ι → Cadlag E} {w₀ : Cadlag E} {F : ι → X → E} {f : X → E}
    (hF : ∀ T : ℝ≥0, ∀ a ∈ closure (y₀ '' Iic T),
      Tendsto (fun p : ι × X ↦ F p.1 p.2) (l ×ˢ 𝓝 a) (𝓝 (f a)))
    (hy : Tendsto y l (𝓝 y₀)) (hw : ∀ᶠ i in l, ∀ t, w i t = F i (y i t))
    (hw₀ : ∀ t, w₀ t = f (y₀ t)) : Tendsto w l (𝓝 w₀) := by
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso.1 hy
  refine tendsto_iff_exists_orderIso.2 ⟨r, hr, fun T ↦ ?_⟩
  have hK : IsCompact (closure (y₀ '' Iic T)) :=
    y₀.isCadlag.isCompact_closure_image (Icc_bot (a := T) ▸ isCompact_Icc)
  have h := hK.tendstoUniformlyOn_comp_of_forall_tendsto (hF T)
    (tendstoUniformlyOn_iff_tendsto_iSup_edist.2 (hx T))
    ((mapsTo_image _ _).mono_right subset_closure)
  refine (tendstoUniformlyOn_iff_tendsto_iSup_edist.1 h).congr' (hw.mono fun i hwi ↦ ?_)
  simp only [hwi, hw₀]

/-- **J1 convergence through locally uniform convergence.** A family converges in the J1 topology
exactly when some time changes tending pointwise to the identity align the paths locally
uniformly. -/
theorem tendsto_iff_exists_orderIso_tendstoLocallyUniformly :
    Tendsto x l (𝓝 y) ↔ ∃ r : ι → ℝ≥0 ≃o ℝ≥0, (∀ t, Tendsto (fun i ↦ r i t) l (𝓝 t)) ∧
      TendstoLocallyUniformly (fun i t ↦ x i (r i t)) y l := by
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto h
    exact ⟨r, OrderIso.tendsto_symm_apply (e₀ := .refl _) hr.tendsto_at, hx⟩
  · rintro ⟨r, hr, hx⟩
    exact tendsto_of_tendsto_orderIso hr fun T ↦ tendstoUniformlyOn_iff_tendsto_iSup_edist.1 <|
      tendstoLocallyUniformly_iff_forall_isCompact.1 hx _ (Icc_bot (a := T) ▸ isCompact_Icc)

/-- **Replacing the time changes that align a family of functions.** Let the time changes `r i`
align the functions `x i`, which need not be càdlàg, with the càdlàg path `y` locally uniformly. Let
`m i` be other time changes such that, at every discontinuity time `t ≤ T` of `y` with a jump larger
than `c`, eventually `m i t = r i t`. If the time changes `(r i).symm` and `m i` converge locally
uniformly to the identity, then, for every `d > c`, eventually `x i ∘ m i` is within `d` of `y` on
`[0, T]`. -/
theorem _root_.TendstoLocallyUniformly.eventually_forall_edist_cadlag_lt {x : ι → ℝ≥0 → E}
    {r m : ι → ℝ≥0 ≃o ℝ≥0} (hx : TendstoLocallyUniformly (fun i t ↦ x i (r i t)) y l)
    (hr : TendstoLocallyUniformly (fun i ↦ ⇑(r i).symm) id l)
    (hm : TendstoLocallyUniformly (fun i ↦ ⇑(m i)) id l) {T : ℝ≥0} {c d : ℝ≥0∞} (hcd : c < d)
    (hmr : ∀ t ≤ T, ¬ContinuousAt y t → c < edist (Function.leftLim y t) (y t) →
      ∀ᶠ i in l, m i t = r i t) :
    ∀ᶠ i in l, ∀ t ≤ T, edist (x i (m i t)) (y t) < d := by
  obtain ⟨b, hcb, hbd⟩ := exists_between hcd
  have hK : IsCompact (Iic T) := Icc_bot (a := T) ▸ isCompact_Icc
  suffices ∀ t ∈ Iic T, ∀ᶠ q : ι × ℝ≥0 in l ×ˢ 𝓝 t, edist (x q.1 (m q.1 q.2)) (y q.2) < d from
    (Eventually.curry (hK.mem_prod_nhdsSet_of_forall this)).mono fun i hi ↦ hi.self_of_nhdsSet
  intro t ht
  -- The value of `x i` at `m i u` is close to that of `y` at `σ (i, u)`, which tends to `t`.
  let σ (q : ι × ℝ≥0) : ℝ≥0 := (r q.1).symm (m q.1 q.2)
  have hmt : Tendsto (fun q : ι × ℝ≥0 ↦ m q.1 q.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
    tendsto_snd.congr_uniformity (tendstoLocallyUniformly_iff_forall_tendsto.1 hm t)
  have hσ : Tendsto σ (l ×ˢ 𝓝 t) (𝓝 t) := hmt.congr_uniformity <|
    (tendstoLocallyUniformly_iff_forall_tendsto.1 hr t).comp (tendsto_fst.prodMk hmt)
  have hclose : ∀ᶠ q in l ×ˢ 𝓝 t, edist (y (σ q)) (x q.1 (m q.1 q.2)) < d - b := by
    simpa only [σ, Function.comp_apply, OrderIso.apply_symm_apply] using
      ((tendstoLocallyUniformly_iff_forall_tendsto.1 hx t).comp
        (tendsto_fst.prodMk hσ)).eventually (edist_mem_uniformity (tsub_pos_of_lt hbd))
  suffices ∀ᶠ q in l ×ˢ 𝓝 t, edist (y (σ q)) (y q.2) < b by
    filter_upwards [hclose, this] with q hq hq'
    calc edist (x q.1 (m q.1 q.2)) (y q.2)
        ≤ edist (y (σ q)) (x q.1 (m q.1 q.2)) + edist (y (σ q)) (y q.2) :=
          edist_triangle_left _ _ _
      _ < d - b + b := ENNReal.add_lt_add hq hq'
      _ = d := tsub_add_cancel_of_le hbd.le
  rcases le_or_gt (edist (Function.leftLim y t) (y t)) c with hjump | hjump
  · exact (hσ.prodMk_nhds tendsto_snd).eventually
      (y.isCadlag.eventually_edist_lt (hjump.trans_lt hcb))
  have hdisc : ¬ContinuousAt y t := fun h ↦ (zero_le.trans_lt hjump).ne'
    (y.isCadlag.inseparable_leftLim_iff.2 h).edist_eq_zero
  -- At a large jump, `σ (i, ·)` fixes `t`, so `σ (i, u)` and `u` are on the same side of `t`.
  have key {A : Set ℝ≥0} {a : E} (ha : Tendsto y (𝓝[A] t) (𝓝 a))
      (hA : ∀ i, m i t = r i t → ∀ u ∈ A, σ (i, u) ∈ A) :
      ∀ᶠ q in l ×ˢ 𝓝[A] t, edist (y (σ q)) (y q.2) < b := by
    have hσA : Tendsto σ (l ×ˢ 𝓝[A] t) (𝓝[A] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hσ.mono_left (prod_mono_right _ nhdsWithin_le_nhds), ?_⟩
      filter_upwards [tendsto_fst.eventually (hmr t ht hdisc hjump),
        tendsto_snd.eventually self_mem_nhdsWithin] with q hq hqA using hA q.1 hq q.2 hqA
    refine ((ha.comp hσA).edist (ha.comp tendsto_snd)).eventually_lt_const ?_
    simpa using hcb.bot_lt
  rw [← nhdsLT_sup_nhdsGE, prod_sup, eventually_sup]
  exact ⟨key (y.isCadlag.tendsto_nhdsLT_leftLim t) fun i hi u hu ↦
      (r i).symm_apply_lt.2 (((m i).strictMono hu).trans_eq hi),
    key (continuousWithinAt_Ioi_iff_Ici.1 (y.isCadlag.isRightContinuous t)) fun i hi u hu ↦
      (r i).le_symm_apply.2 (hi.ge.trans ((m i).monotone hu))⟩

/-- If `x i ∘ m i → y` uniformly on bounded horizons, `y` is continuous at `s`, and `φ i` moves
only times within `2 D i` of `s`, keeping them there, with `D i → 0`, then also
`x i ∘ m i ∘ φ i → y` uniformly on bounded horizons. -/
private theorem tendsto_iSup_edist_comp_of_window {s : ℝ≥0} {m φ : ι → ℝ≥0 ≃o ℝ≥0} {D : ι → ℝ}
    (hxm : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (m i t)) (y t)) l (𝓝 0))
    (hy : ContinuousAt y s) (hD : Tendsto D l (𝓝 0))
    (hφ : ∀ i t, φ i t = t ∨ (dist t s ≤ 2 * D i ∧ dist (φ i t) s ≤ 2 * D i)) (T : ℝ≥0) :
    Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (m i (φ i t))) (y t)) l (𝓝 0) := by
  -- Compare first with `y ∘ φ i`, then use continuity of `y` at `s`.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hyδ⟩ := Metric.eventually_nhds_iff.1
    (hy.eventually (Metric.eball_mem_nhds (y s) (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')))
  filter_upwards [(hxm (T + s + 2)).eventually_le_const (ENNReal.half_pos hε.ne'),
    hD.eventually_lt_const (lt_min one_pos (half_pos hδ))] with i hxi hDi
  have hD1 : D i < 1 := hDi.trans_le (min_le_left _ _)
  have hDδ : 2 * D i < δ := by linarith [hDi.trans_le (min_le_right _ _)]
  refine iSup₂_le fun t ht ↦ ?_
  have hφT : φ i t ≤ T + s + 2 := by
    rcases hφ i t with h | ⟨-, hφt⟩
    · rw [h]
      exact (mem_Iic.1 ht).trans (by simp [add_assoc])
    · have hle : (φ i t : ℝ) ≤ s + 2 := by
        have := (le_abs_self _).trans ((NNReal.dist_eq (φ i t) s).symm.le.trans hφt)
        linarith
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith [T.coe_nonneg]
  have hyφ : edist (y (φ i t)) (y t) ≤ ε / 2 := by
    rcases hφ i t with h | ⟨ht', hφt⟩
    · simp [h]
    have h₁ : edist (y (φ i t)) (y s) < ε / 2 / 2 := hyδ (hφt.trans_lt hDδ)
    have h₂ : edist (y t) (y s) < ε / 2 / 2 := hyδ (ht'.trans_lt hDδ)
    calc edist (y (φ i t)) (y t) ≤ edist (y (φ i t)) (y s) + edist (y t) (y s) :=
          edist_triangle_right _ _ _
      _ ≤ ε / 2 / 2 + ε / 2 / 2 := add_le_add h₁.le h₂.le
      _ = ε / 2 := ENNReal.add_halves _
  calc edist (x i (m i (φ i t))) (y t)
      ≤ edist (x i (m i (φ i t))) (y (φ i t)) + edist (y (φ i t)) (y t) :=
        edist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((le_iSup₂ (f := fun u (_ : u ∈ Iic (T + s + 2)) ↦
        edist (x i (m i u)) (y u)) (φ i t) hφT).trans hxi) hyφ
    _ = ε := ENNReal.add_halves ε

/-- **Time changes sending a continuity time to nearby times.** If `x i → y` in the J1 topology,
`y` is continuous at `s` and the times `u i` tend to `s`, the time changes realizing the convergence
can be chosen to send `s` to `u i`. Since time changes fix `0`, the times `u i` must be positive
when `s > 0`, and equal to `0` when `s = 0`. -/
theorem exists_orderIso_apply_eq_of_tendsto_of_continuousAt {s : ℝ≥0} {u : ι → ℝ≥0}
    (hu0 : ∀ i, u i = 0 ↔ s = 0) (hu : Tendsto u l (𝓝 s)) (hx : Tendsto x l (𝓝 y))
    (hy : ContinuousAt y s) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, (∀ i, r i s = u i) ∧
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0) := by
  obtain ⟨m, hm, hxm⟩ := tendsto_iff_exists_orderIso.1 hx
  rcases eq_zero_or_pos s with rfl | hs
  · exact ⟨m, fun i ↦ by simpa only [(hu0 i).2 rfl, bot_eq_zero'] using (m i).map_bot, hm, hxm⟩
  -- The clock `m i` sends `σ i` to `u i`. Precompose it with a time change `φ i` sending `s` to
  -- `σ i` and moving only times within `2 D i` of `s`, where `D i = dist (σ i) s → 0`.
  set σ := fun i ↦ (m i).symm (u i)
  have hσ0 (i : ι) : 0 < σ i := by
    have h0 : (m i).symm 0 = 0 := by simpa only [bot_eq_zero'] using (m i).symm.map_bot
    simpa [σ, h0] using (m i).symm.strictMono (pos_iff_ne_zero.2 (mt (hu0 i).1 hs.ne'))
  choose φ hφs hφ using fun i ↦ NNReal.exists_orderIso_apply_eq_of_pos hs (hσ0 i)
  set D := fun i ↦ dist (σ i) s
  have hD : Tendsto D l (𝓝 0) := by
    refine tendsto_iff_dist_tendsto_zero.1 (tendsto_iff_edist_tendsto_0.2 ?_)
    refine tendsto_nhds_bot_mono' (by simpa using hm.add (tendsto_iff_edist_tendsto_0.1 hu))
      fun i ↦ (edist_triangle _ (u i) _).trans (add_le_add ?_ le_rfl)
    rw [edist_comm]
    simpa [σ] using le_iSup (fun t ↦ edist (m i t) t) (σ i)
  have hφd (i : ι) (t : ℝ≥0) : edist (φ i t) t ≤ ENNReal.ofReal (4 * D i) := by
    rcases hφ i t with h | ⟨ht, hφt⟩
    · simp [h]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((dist_triangle_right _ _ s).trans ?_)
      simp only [D]
      linarith
  refine ⟨fun i ↦ (φ i).trans (m i), fun i ↦ by simp [hφs, σ], ?_, fun T ↦ ?_⟩
  · have hlim : Tendsto (fun i ↦ (⨆ t, edist (m i t) t) + ENNReal.ofReal (4 * D i)) l (𝓝 0) := by
      simpa using hm.add (ENNReal.tendsto_ofReal (hD.const_mul 4))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun i ↦ iSup_le fun t ↦ ?_
    refine (edist_triangle _ (φ i t) _).trans (add_le_add ?_ (hφd i t))
    exact le_iSup (fun t ↦ edist (m i t) t) (φ i t)
  simpa using tendsto_iSup_edist_comp_of_window hxm hy hD hφ T

/-- **Time changes fixing a continuity time.** If `x i → y` in the J1 topology and `y` is
continuous at `s`, the time changes realizing the convergence can be chosen to fix `s`. -/
theorem exists_orderIso_apply_eq_of_continuousAt {s : ℝ≥0}
    (hx : Tendsto x l (𝓝 y)) (hy : ContinuousAt y s) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, (∀ i, r i s = s) ∧
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0) :=
  exists_orderIso_apply_eq_of_tendsto_of_continuousAt (fun _ ↦ Iff.rfl) tendsto_const_nhds hx hy

end TauCeti.Cadlag
