/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Monotone
public import TauCeti.Dynamics.Flow.NonwanderingSet
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Ordered orbit closures of strongly monotone semiflows

If a non-wandering point is related to a distinct point on its own forward orbit, the entire
orbit closure is ordered. The key step is that a time giving such a related pair lies in the
interior of the set of related times. Connectedness then propagates the relation between return
times. For a periodic point, this gives a dichotomy between strongly ordered and unordered
orbits.

## References

* L. Feng, Y. Wang, J. Wu, *Semiflows monotone with respect to high-rank cones on a Banach
  space*, arXiv:1603.05129, Proposition 3.1.
* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Proposition 2.
-/

public section

open Filter Set Topology

namespace Flow

local notation "Time" => AddSubmonoid.nonneg ℝ
-- Keep the time submonoid as the codomain of the interval projection.
local notation "clampTime" => (@id (ℝ → Time) (Set.projIci (0 : ℝ)))

private theorem coe_clampTime (r : ℝ) : (clampTime r : ℝ) = max 0 r :=
  Set.coe_projIci 0 r

private theorem continuous_clampTime : Continuous clampTime :=
  (continuous_const.max continuous_id).subtype_mk _

private theorem clampTime_coe (t : Time) : clampTime (t : ℝ) = t :=
  Set.projIci_coe (t : Ici (0 : ℝ))

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [AddGroup G] [ContinuousSub G]
  {φ : Flow Time X} {e : X → G} {C : Set G} {x : X}

private theorem sub_mem_of_nonwandering {s : Time} (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {U V : Set X} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 (φ s x))
    {T : Time} (hUV : ∀ u ∈ U, ∀ v ∈ V, ∀ t, T ≤ t → e (φ t u) - e (φ t v) ∈ C) :
    e x - e (φ s x) ∈ C := by
  let A := {y | e y - e (φ s y) ∈ C}
  have hA : IsClosed A :=
    hC.preimage (he.sub (he.comp (φ.continuous continuous_const continuous_id)))
  suffices hxA : x ∈ closure A from hA.closure_subset hxA
  refine mem_closure_iff_nhds.2 fun W hW ↦ ?_
  have hpre : (φ s) ⁻¹' V ∈ 𝓝 x :=
    (φ.continuous continuous_const continuous_id).continuousAt.preimage_mem_nhds hV
  obtain ⟨t, ht, y, ⟨_, hyU, hyV⟩, hret⟩ :=
    mem_nonwanderingSet_iff.1 hx _ (inter_mem hW (inter_mem hU hpre)) T
  have hcomm : φ t (φ s y) = φ s (φ t y) := by rw [← map_add, ← map_add, add_comm]
  refine ⟨φ t y, hret.1, ?_⟩
  simpa only [A, mem_ofPred_eq, hcomm] using hUV y hyU (φ s y) hyV t ht

private theorem mem_interior_relatedTimes
    (hφ : φ.IsStronglyMonotoneWrt e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {s : ℝ} (hneq : x ≠ φ (clampTime s) x)
    (hrel : e x - e (φ (clampTime s) x) ∈ C) :
    s ∈ interior {r | e x - e (φ (clampTime r) x) ∈ C} := by
  let T : Time := ⟨1, zero_le_one⟩
  have hT : 0 < T := Subtype.coe_lt_coe.1 (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨U, hU, V, hV, hUV⟩ := hφ.exists_mem_nhds_forall_sub_mem he hneq hrel hT
  have hc : Continuous (fun r : ℝ ↦ φ (clampTime r) x) :=
    φ.continuous continuous_clampTime continuous_const
  obtain ⟨V', hV'V, hV', hsV'⟩ := mem_nhds_iff.1 hV
  rw [mem_interior_iff_mem_nhds]
  exact mem_of_superset (hc.continuousAt.preimage_mem_nhds (hV'.mem_nhds hsV')) fun r hr ↦
    sub_mem_of_nonwandering he hC hx hU (mem_of_superset (hV'.mem_nhds hr) hV'V) hUV

omit [TopologicalSpace G] [ContinuousSub G] in
private theorem exists_pos_relatedTime_before_returns [T2Space X]
    {T : Time} (hneq : x ≠ φ T x) (hrel : e x - e (φ T x) ∈ C) :
    ∃ r : ℝ, 0 < r ∧ e x - e (φ (clampTime r) x) ∈ C ∧
      ∀ s ∈ Ioc 0 r, φ (clampTime s) x ≠ x := by
  let P := {r : ℝ | φ (clampTime r) x = x}
  have hP : IsClosed P :=
    isClosed_eq (φ.continuous continuous_clampTime continuous_const)
      continuous_const
  have hzero : (0 : ℝ) ∈ P := by
    have hz : clampTime 0 = (0 : Time) := Subtype.ext (by simp only [coe_clampTime, max_self]; rfl)
    simpa only [P, mem_ofPred_eq, hz] using φ.map_zero_apply x
  obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right hP).exists_isGreatest
    ⟨0, ⟨le_rfl, T.property⟩, hzero⟩
  have ha0 : 0 ≤ a := ha.1.1.1
  have haT : a ≤ T := ha.1.1.2
  have hfix : φ (clampTime a) x = x := ha.1.2
  have ha_lt : a < T := haT.lt_of_ne fun h ↦
    hneq (by simpa only [h, clampTime_coe] using hfix.symm)
  refine ⟨(T : ℝ) - a, sub_pos.2 ha_lt, ?_, ?_⟩
  · have hsum : clampTime ((T : ℝ) - a) + clampTime a = T := by
      apply Subtype.ext
      simp only [AddSubmonoid.coe_add, coe_clampTime, max_eq_right ha0,
        max_eq_right (sub_nonneg.2 haT), sub_add_cancel]
    rwa [← hsum, map_add, hfix] at hrel
  · intro s hs hsfix
    have hsum : clampTime (a + s) = clampTime a + clampTime s := by
      apply Subtype.ext
      simp only [AddSubmonoid.coe_add, coe_clampTime, max_eq_right ha0, max_eq_right hs.1.le,
        max_eq_right (add_nonneg ha0 hs.1.le)]
    have has : a + s ∈ Icc 0 (T : ℝ) ∩ P :=
      ⟨⟨add_nonneg ha0 hs.1.le, by linarith [hs.2]⟩, by
        simpa only [P, mem_ofPred_eq, hsum, map_add, hsfix] using hfix⟩
    exact (not_le_of_gt (lt_add_of_pos_right _ hs.1)) (ha.2 has)

private theorem sub_mem_all_relatedTimes [T2Space X] (hφ : φ.IsStronglyMonotoneWrt e C)
    (he : Continuous e) (hC : IsClosed C) (hx : x ∈ φ.nonwanderingSet)
    {T : Time} (hneq : x ≠ φ T x) (hrel : e x - e (φ T x) ∈ C) (t : Time) :
    e x - e (φ t x) ∈ C := by
  let A := {r : ℝ | e x - e (φ (clampTime r) x) ∈ C}
  let P := {r : ℝ | φ (clampTime r) x = x}
  have hcontinuous : Continuous (fun r : ℝ ↦ φ (clampTime r) x) :=
    φ.continuous continuous_clampTime continuous_const
  have hA : IsClosed A := hC.preimage (continuous_const.sub (he.comp hcontinuous))
  have hP : IsClosed P := isClosed_eq hcontinuous continuous_const
  -- Move the related time back past its preceding periods.
  obtain ⟨r, hr, hrA, hno⟩ := exists_pos_relatedTime_before_returns hneq hrel
  have hsubset {I : Set ℝ} (hI : IsPreconnected I) (hrI : r ∈ I)
      (hIP : Disjoint I P) : I ⊆ A := by
    have hinterior {s : ℝ} (hsI : s ∈ I) (hsA : s ∈ A) : s ∈ interior A :=
      mem_interior_relatedTimes hφ he hC hx
        (fun heq ↦ Set.disjoint_left.1 hIP hsI heq.symm) hsA
    exact (hI.subset_of_closure_inter_subset isOpen_interior ⟨r, hrI, hinterior hrI hrA⟩
      (fun s hs ↦ hinterior hs.2 (hA.closure_subset_iff.2 interior_subset hs.1))).trans
      interior_subset
  -- The related times fill the interval before the first positive period, or all positive times.
  by_cases hperiod : (Ici r ∩ P).Nonempty
  · let p := sInf (Ici r ∩ P)
    have hbound : BddBelow (Ici r ∩ P) := ⟨r, fun _ hs ↦ hs.1⟩
    have hp : p ∈ Ici r ∩ P := (isClosed_Ici.inter hP).csInf_mem hperiod hbound
    have hrp : r < p := hp.1.lt_of_ne (fun h ↦ hno r ⟨hr, le_rfl⟩ (h ▸ hp.2))
    have hIp : Ioo 0 p ⊆ A := hsubset isPreconnected_Ioo ⟨hr, hrp⟩ (Set.disjoint_left.2
      fun s hs hfix ↦ (le_total s r).elim (fun hsr ↦ hno s ⟨hs.1, hsr⟩ hfix)
        (fun hrs ↦ (not_le_of_gt hs.2) (csInf_le hbound ⟨hrs, hfix⟩)))
    have hp0 : 0 < p := hr.trans hrp
    have hp' : 0 < clampTime p := Subtype.coe_lt_coe.1 (by
      simpa only [AddSubmonoid.coe_zero, coe_clampTime, max_eq_right hp0.le] using hp0)
    have ht := φ.mem_orbit x t
    rw [orbit_eq_image_Icc_of_apply_eq_self hp' hp.2] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have hsA : (s : ℝ) ∈ A := hA.closure_subset_iff.2 hIp <| by
      rw [closure_Ioo hp0.ne]
      have hsp : (s : ℝ) ≤ (clampTime p : ℝ) := hs.2
      exact ⟨s.property, by simpa only [coe_clampTime, max_eq_right hp0.le] using hsp⟩
    simpa only [A, mem_ofPred_eq, clampTime_coe, hst] using hsA
  · have hI : Ioi (0 : ℝ) ⊆ A := hsubset isPreconnected_Ioi hr (Set.disjoint_left.2
      fun s hs hfix ↦ (le_total s r).elim (fun hsr ↦ hno s ⟨hs, hsr⟩ hfix)
        (fun hrs ↦ hperiod ⟨s, hrs, hfix⟩))
    have htA : (t : ℝ) ∈ A := hA.closure_subset_iff.2 hI <| by
      rw [closure_Ioi]
      exact t.property
    simpa only [A, mem_ofPred_eq, clampTime_coe] using htA

/-- Feng–Wang–Wu, Proposition 3.1. If a non-wandering point is related to a distinct point on
its forward orbit, every pair of points in the closure of that orbit is related. -/
theorem IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit [T2Space X]
    (hφ : φ.IsStronglyMonotoneWrt e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) (hx : x ∈ φ.nonwanderingSet)
    {T : Time} (hneq : x ≠ φ T x) (hrel : e x - e (φ T x) ∈ C)
    {a b : X} (ha : a ∈ closure (φ.orbit x)) (hb : b ∈ closure (φ.orbit x)) :
    e a - e b ∈ C := by
  let R := {ab : X × X | e ab.1 - e ab.2 ∈ C}
  have hR : IsClosed R := hC.preimage ((he.comp continuous_fst).sub (he.comp continuous_snd))
  have hab : (a, b) ∈ closure (φ.orbit x ×ˢ φ.orbit x) := by
    rw [closure_prod_eq]
    exact ⟨ha, hb⟩
  refine hR.closure_subset_iff.2 ?_ hab
  -- It suffices to check pairs on the orbit, where their times can be compared.
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  obtain ⟨s, rfl⟩ := φ.mem_orbit_iff.1 hu
  obtain ⟨t, rfl⟩ := φ.mem_orbit_iff.1 hv
  have hordered {s t : Time} (hst : s ≤ t) : e (φ s x) - e (φ t x) ∈ C := by
    obtain ⟨d, rfl⟩ := exists_add_of_le hst
    simpa only [← map_add] using
      hφ.isMonotoneWrt.sub_mem (sub_mem_all_relatedTimes hφ he hC hx hneq hrel d) s
  simpa only [R, mem_ofPred_eq] using (le_total s t).elim hordered (fun hts ↦ by
    simpa only [neg_sub] using hneg _ (hordered hts))

/-- A positive-period orbit of a strongly monotone semiflow with respect to a closed symmetric
set is either strongly ordered or unordered. -/
theorem IsStronglyMonotoneWrt.pairwise_orbit_sub_mem_interior_or_notMem [T2Space X]
    (hφ : φ.IsStronglyMonotoneWrt e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) {p : Time} (hp : 0 < p) (hpx : φ p x = x) :
    ((φ.orbit x).Pairwise fun a b ↦ e a - e b ∈ interior C) ∨
      (φ.orbit x).Pairwise fun a b ↦ e a - e b ∉ C := by
  classical
  by_cases hu : (φ.orbit x).Pairwise fun a b ↦ e a - e b ∉ C
  · exact Or.inr hu
  rw [Set.Pairwise] at hu
  push Not at hu
  obtain ⟨a, ha, b, hb, hab, hrel⟩ := hu
  obtain ⟨s, rfl⟩ := φ.mem_orbit_iff.1 ha
  obtain ⟨t, rfl⟩ := φ.mem_orbit_iff.1 hb
  have hperiod : ∀ r : Time, φ p (φ r x) = φ r x := fun r ↦ by
    rw [← map_add, add_comm, map_add, hpx]
  have horbit (r : Time) : φ.orbit (φ r x) = φ.orbit x := by
    apply subset_antisymm
    · intro u hu
      obtain ⟨d, rfl⟩ := φ.mem_orbit_iff.1 hu
      exact φ.mem_orbit_iff.2 ⟨d + r, φ.map_add d r x⟩
    · have hp' : 0 < (p : ℝ) := hp
      obtain ⟨n, hn⟩ := exists_lt_nsmul hp' (r : ℝ)
      have hrn : r ≤ n • p := Subtype.coe_le_coe.1 hn.le
      obtain ⟨d, hd⟩ := exists_add_of_le hrn
      have hiterate : Function.IsFixedPt ((φ p)^[n]) x :=
        Function.IsFixedPt.iterate hpx n
      have hx' : φ d (φ r x) = x := by rw [← map_add, add_comm, ← hd, map_nsmul, hiterate.eq]
      intro u hu
      obtain ⟨v, rfl⟩ := φ.mem_orbit_iff.1 hu
      exact φ.mem_orbit_iff.2 ⟨v + d, by rw [map_add, hx']⟩
  have hordered {s t : Time} (hst : s ≤ t) (hne : φ s x ≠ φ t x)
      (h : e (φ s x) - e (φ t x) ∈ C) :
      ∀ a ∈ φ.orbit x, ∀ b ∈ φ.orbit x, e a - e b ∈ C := by
    obtain ⟨d, rfl⟩ := exists_add_of_le hst
    rw [add_comm s d, map_add] at hne h
    intro a ha b hb
    rw [← horbit s] at ha hb
    exact hφ.sub_mem_of_mem_closure_orbit he hC hneg (mem_nonwanderingSet_of_apply_eq_self hp
      (hperiod s)) hne h (subset_closure ha) (subset_closure hb)
  refine Or.inl (hφ.pairwise_sub_mem_interior ?_ hp ?_)
  · exact (le_total s t).elim (fun hst ↦ hordered hst hab hrel) fun hts ↦
      hordered hts hab.symm (by simpa only [neg_sub] using hneg _ hrel)
  · intro u hu
    obtain ⟨r, rfl⟩ := φ.mem_orbit_iff.1 hu
    exact ⟨φ r x, φ.mem_orbit x r, hperiod r⟩

end Flow
