/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Topology.Order.Cadlag.TendstoJump
import TauCeti.Data.Fin.Crossing
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Topology.EMetricSpace.Basic
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# A local criterion for J1 convergence

Càdlàg paths `x i` converge to `y` in the J1 topology if and only if, at every time `t`, their jumps
near `t` merge into the jump of `y` at `t`: there are times `s i → t` such that, for `u` close to
`t`, the value `x i u` is close to the left limit of `y` at `t` if `u < s i`, and close to `y t` if
`s i ≤ u`. This local condition is `TauCeti.TendstoJump`, and the criterion is
`TauCeti.Cadlag.tendsto_iff_forall_exists_tendstoJump`.

No time change of the half-line has to be constructed to apply the criterion. It is convenient for
paths whose coordinates are known to converge: a common time change for all coordinates exists as
soon as, at each time, the times `s i` can be chosen independently of the coordinate.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Proposition 6.5, p. 125, for a related local criterion, in terms of the values of the
  paths along sequences of times.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}

/-- If `x i → y` in the J1 topology, then the jumps of the paths `x i` near a time `t` merge into
the jump of `y` at `t`, which takes place at the image of `t` under the time changes. -/
private theorem exists_tendstoJump_of_tendsto (h : Tendsto x l (𝓝 y)) (t : ℝ≥0) :
    ∃ s : ι → ℝ≥0, TendstoJump (fun i ↦ ⇑(x i)) l s t (leftLim y t) (y t) := by
  -- The value `x i u` is close to the value of `y` at the time `r i u`, which tends to `t`.
  obtain ⟨r, hr⟩ := h.exists_orderIso_tendsto_edist_cadlag_apply
  obtain ⟨hs, hrt, hclose⟩ := hr t
  have key {F : Filter (ι × ℝ≥0)} {a : E} (hF : F ≤ l ×ˢ 𝓝 t)
      (ha : Tendsto (fun p ↦ y (r p.1 p.2)) F (𝓝 a)) : Tendsto (fun p ↦ x p.1 p.2) F (𝓝 a) := by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' ?_
      fun p ↦ edist_triangle (x p.1 p.2) (y (r p.1 p.2)) a)
    simpa using (hclose.mono_left hF).add (tendsto_iff_edist_tendsto_0.1 ha)
  refine ⟨fun i ↦ (r i).symm t, hs, key inf_le_left ?_, key inf_le_left ?_⟩
  · refine (y.isCadlag.tendsto_nhdsLT_leftLim t).comp
      (tendsto_nhdsWithin_iff.2 ⟨hrt.mono_left inf_le_left, ?_⟩)
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    exact (r p.1).lt_symm_apply.1 hp
  · refine (continuousWithinAt_Ioi_iff_Ici.1 (y.isCadlag.isRightContinuous t)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hrt.mono_left inf_le_left, ?_⟩)
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    exact (r p.1).symm_apply_le.1 hp

/-- Time changes that send `t` to the jump times align the paths `x i` with `y` near `t`. -/
private theorem tendsto_edist_of_tendstoJump {s : ι → ℝ≥0} {t : ℝ≥0} {m : ι → ℝ≥0 ≃o ℝ≥0}
    (h : TendstoJump (fun i ↦ ⇑(x i)) l s t (leftLim y t) (y t))
    (hm : Tendsto (fun q : ι × ℝ≥0 ↦ (q.1, m q.1 q.2)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 t))
    (hms : ∀ᶠ i in l, m i t = s i) :
    Tendsto (fun q : ι × ℝ≥0 ↦ edist (x q.1 (m q.1 q.2)) (y q.2)) (l ×ˢ 𝓝 t) (𝓝 0) := by
  have key {A : Set ℝ≥0} {B : Set (ι × ℝ≥0)} {a : E}
      (hx : Tendsto (fun p : ι × ℝ≥0 ↦ x p.1 p.2) ((l ×ˢ 𝓝 t) ⊓ 𝓟 B) (𝓝 a))
      (hy : Tendsto y (𝓝[A] t) (𝓝 a)) (hAB : ∀ i, m i t = s i → ∀ u ∈ A, (i, m i u) ∈ B) :
      Tendsto (fun q : ι × ℝ≥0 ↦ edist (x q.1 (m q.1 q.2)) (y q.2)) (l ×ˢ 𝓝[A] t) (𝓝 0) := by
    have hB : ∀ᶠ q : ι × ℝ≥0 in l ×ˢ 𝓝[A] t, (q.1, m q.1 q.2) ∈ B := by
      filter_upwards [tendsto_fst.eventually hms, tendsto_snd.eventually self_mem_nhdsWithin]
        with q hq hqA using hAB q.1 hq q.2 hqA
    simpa only [edist_self, comp_def] using
      (hx.comp (tendsto_inf.2 ⟨hm.mono_left (prod_mono_right _ nhdsWithin_le_nhds),
        tendsto_principal.2 hB⟩)).edist (hy.comp tendsto_snd)
  rw [← nhdsLT_sup_nhdsGE, prod_sup]
  exact (key h.tendsto_left (y.isCadlag.tendsto_nhdsLT_leftLim t) fun i hi u hu ↦
      ((m i).strictMono hu).trans_eq hi).sup
    (key h.tendsto_right (continuousWithinAt_Ioi_iff_Ici.1 (y.isCadlag.isRightContinuous t))
      fun i hi u hu ↦ hi.ge.trans ((m i).monotone hu))

/-- If the values of `y` near `t` are within `c` of `y t`, those of the paths `x i` are within
`2 c`. -/
private theorem eventually_edist_le_of_tendstoJump {s : ι → ℝ≥0} {t : ℝ≥0} {c : ℝ≥0∞}
    (h : TendstoJump (fun i ↦ ⇑(x i)) l s t (leftLim y t) (y t))
    (hy : ∀ᶠ u in 𝓝 t, edist (y u) (y t) < c) :
    ∀ᶠ q : ι × ℝ≥0 in l ×ˢ 𝓝 t, edist (x q.1 q.2) (y t) ≤ c + c := by
  have hc : 0 < c := by simpa using hy.self_of_nhds
  have hlt : edist (leftLim y t) (y t) ≤ c :=
    Metric.isClosed_closedEBall.mem_of_mapClusterPt (mapClusterPt_leftLim y t)
      (nhdsWithin_le_nhds (hy.mono fun _ hu ↦ hu.le))
  filter_upwards [eventually_inf_principal.1
      (h.tendsto_left.eventually (Metric.eball_mem_nhds _ hc)),
    eventually_inf_principal.1 (h.tendsto_right.eventually (Metric.eball_mem_nhds _ hc))]
    with q hl hr
  rcases lt_or_ge q.2 (s q.1) with hq | hq
  · exact (edist_triangle _ _ _).trans (add_le_add (hl hq).le hlt)
  · exact (hr hq).le.trans le_self_add

/-- **A local criterion for J1 convergence.** Paths `x i` converge to `y` in the J1 topology if and
only if, for every time `t`, there are times `s i → t` such that, for `u` near `t`, the value
`x i u` is close to the left limit of `y` at `t` if `u < s i` and close to `y t` if `s i ≤ u`. At
the times where `y` is continuous, this says that `x i u → y t` as `i` and `u → t` vary. -/
theorem tendsto_iff_forall_exists_tendstoJump : Tendsto x l (𝓝 y) ↔
    ∀ t, ∃ s : ι → ℝ≥0, TendstoJump (fun i ↦ ⇑(x i)) l s t (leftLim y t) (y t) := by
  refine ⟨exists_tendstoJump_of_tendsto, fun h ↦ ?_⟩
  choose s hs using h
  rw [(nhds_basis_logSlope y).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  obtain ⟨ε', hε', hεε'⟩ := exists_between hε
  have hδ : 0 < ε' / 3 := ENNReal.div_pos hε'.ne' (by simp)
  -- Match the times `s t i` at the points `t` of a finite partition off which `y` jumps little.
  obtain ⟨v, p, hp0, hpT, -, hosc⟩ := y.isCadlag.exists_partition_edist_lt hδ (T + 1)
  rw [bot_eq_zero'] at hp0
  obtain ⟨m, hm, hmp⟩ := (Finset.univ.image p).exists_tendsto_logSlope_eventually_eqOn (l := l)
    (f := fun i t ↦ if t = 0 then 0 else s t i) (.of_forall fun _ ↦ ite_eq_left rfl) fun t _ ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · simpa using tendsto_const_nhds
      · simpa [ht] using (hs t).tendsto_time
  have hmt (t : ℝ≥0) : Tendsto (fun q : ι × ℝ≥0 ↦ (q.1, m q.1 q.2)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 t) := by
    have h : TendstoLocallyUniformly (fun i u ↦ m i u) id l :=
      tendstoLocallyUniformly_of_forall_exists_nhds fun u ↦ ⟨_, Iic_mem_nhds (lt_add_one u),
        tendstoUniformlyOn_iff_tendsto_iSup_edist.2
          (OrderIso.tendsto_iSup_Iic_edist_of_tendsto_logSlope hm (u + 1))⟩
    exact tendsto_fst.prodMk (tendsto_snd.congr_uniformity
      (tendstoLocallyUniformly_iff_forall_tendsto.1 h t))
  suffices ∀ t ∈ Iic T, ∀ᶠ q : ι × ℝ≥0 in l ×ˢ 𝓝 t, edist (x q.1 (m q.1 q.2)) (y q.2) ≤ ε' by
    have hK : IsCompact (Iic T) := Icc_bot (a := T) ▸ isCompact_Icc
    filter_upwards [hm.eventually_lt_const hε,
      Eventually.curry (hK.mem_prod_nhdsSet_of_forall this)] with i hi hiT
    exact ⟨m i, hi, (iSup₂_le hiT.self_of_nhdsSet).trans_lt hεε'⟩
  intro t ht
  by_cases htp : t ∈ Finset.univ.image p ∧ t ≠ 0
  · exact (tendsto_edist_of_tendstoJump (hs t) (hmt t) (hmp.mono fun i hi ↦ by
      simpa [htp.2] using hi htp.1)).eventually_le_const hε'
  have hyt : ∀ᶠ u in 𝓝 t, edist (y u) (y t) < ε' / 3 := by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact y.continuousAt_zero.eventually (Metric.eball_mem_nhds _ hδ)
    obtain ⟨j, hjt, htj⟩ := Fin.exists_castSucc_le_and_lt_succ p
      (hp0.trans_le (zero_le : (0 : ℝ≥0) ≤ t))
      (((mem_Iic.1 ht).trans_lt (lt_add_one T)).trans_eq hpT.symm)
    have hne : p j.castSucc ≠ t := fun h ↦
      htp ⟨h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), ht0⟩
    filter_upwards [Ico_mem_nhds (hjt.lt_of_ne hne) htj] with u hu
    exact hosc j u hu t ⟨hjt, htj⟩
  filter_upwards [(hmt t).eventually (eventually_edist_le_of_tendstoJump (hs t) hyt),
    tendsto_snd.eventually hyt] with q hxq hyq
  exact (edist_triangle_right _ _ (y t)).trans
    ((add_le_add hxq hyq.le).trans_eq (ENNReal.add_thirds ε'))

end Cadlag

end TauCeti
