/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Concat

/-!
# The infimum of a real càdlàg path over an interval

For a real càdlàg path `x` and times `s ≤ t`, `TauCeti.Cadlag.pathInf x s t = inf_{[s,t]} x` is the
infimum of `x` over the compact interval `[s, t]`, on which a càdlàg path is bounded. For `s > t`
the interval is empty and `pathInf x s t` is the junk value `sInf ∅ = 0`
(`TauCeti.Cadlag.pathInf_of_lt`).

Read as a function of the starting time, `s ↦ inf_{[s,t]} x` is the future infimum of the path
seen from time `t`. It is the basic quantity of the genealogy coded by a Lévy process without
negative jumps. For a process of finite variation, the height of `t` counts the times `s ≤ t`
with `x (s-) < inf_{[s,t]} x`. For a process of infinite variation there is no such formula: the
height of `t` is defined as the limit in probability, as `ε → 0`, of `ε⁻¹` times the Lebesgue
measure of the set of `s ≤ t` at which `x s` is within `ε` of `inf_{[s,t]} x`.

The infimum is characterized by `TauCeti.Cadlag.pathInf_le` and `TauCeti.Cadlag.le_pathInf_iff`; it
is nondecreasing in the starting time and nonincreasing in the final time on `s ≤ t`, and the
infimum over `[s, t']` is the smaller of those over `[s, t]` and `[t, t']`
(`TauCeti.Cadlag.min_pathInf_eq_pathInf`). It reads the path on `[s, t]` only
(`TauCeti.Cadlag.pathInf_congr`), it transforms as expected when the path is rescaled in time and
space (`TauCeti.Cadlag.pathInf_mul_of_forall_apply_eq`), and it is jointly
Borel measurable in the path and the starting time (`TauCeti.Cadlag.measurable_pathInf₂`):
by right-continuity, the infimum over `[s, t]` is the infimum over the rational times of
`[s, t]` together with `t`.

## Main declarations

* `TauCeti.Cadlag.pathInf`: the infimum `inf_{[s,t]} x`.
* `TauCeti.Cadlag.pathInf_le`, `TauCeti.Cadlag.le_pathInf_iff`, `TauCeti.Cadlag.pathInf_lt_iff`:
  its order characterization, and `TauCeti.Cadlag.pathInf_le_leftLim`: it is also at most the left
  limits of the path inside the interval.
* `TauCeti.Cadlag.pathInf_restart`: the infimum of the path restarted at a time.
* `TauCeti.Cadlag.pathInf_mul_of_forall_apply_eq`: its behaviour under the rescaling
  `y r = a x (r / c)`.
* `TauCeti.Cadlag.measurable_pathInf₂`, `TauCeti.Cadlag.measurable_pathInf`: measurability.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.2, p. 25.
-/

public section

open Filter Set
open scoped NNReal Topology Pointwise

namespace TauCeti.Cadlag

variable (x : Cadlag ℝ) {r s s' t t' : ℝ≥0}

/-- A real càdlàg path is bounded below on every compact interval. -/
theorem bddBelow_image_Icc (s t : ℝ≥0) : BddBelow (x '' Icc s t) :=
  (isBounded_image_of_isCadlag_of_isCompact x.isCadlag isCompact_Icc).bddBelow

/-- The infimum `inf_{[s,t]} x` of a real càdlàg path `x` over the interval `[s, t]`. It is the
junk value `0` when `t < s`. -/
noncomputable def pathInf (s t : ℝ≥0) : ℝ :=
  sInf (x '' Icc s t)

theorem pathInf_def (s t : ℝ≥0) : x.pathInf s t = sInf (x '' Icc s t) := (rfl)

/-- The infimum over `[s, t]` is at most the value at any time of `[s, t]`. -/
theorem pathInf_le (hsr : s ≤ r) (hrt : r ≤ t) : x.pathInf s t ≤ x r :=
  csInf_le (x.bddBelow_image_Icc s t) ⟨r, ⟨hsr, hrt⟩, rfl⟩

theorem le_pathInf_iff (hst : s ≤ t) {a : ℝ} :
    a ≤ x.pathInf s t ↔ ∀ r, s ≤ r → r ≤ t → a ≤ x r := by
  rw [pathInf, le_csInf_iff (x.bddBelow_image_Icc s t) ((nonempty_Icc.2 hst).image _)]
  simp only [mem_image, mem_Icc, forall_exists_index, and_imp]
  exact ⟨fun h r hsr hrt ↦ h _ r hsr hrt rfl, fun h _ r hsr hrt hr ↦ hr ▸ h r hsr hrt⟩

theorem pathInf_lt_iff (hst : s ≤ t) {a : ℝ} :
    x.pathInf s t < a ↔ ∃ r, s ≤ r ∧ r ≤ t ∧ x r < a := by
  simpa using (x.le_pathInf_iff hst (a := a)).not

@[simp] theorem pathInf_self (t : ℝ≥0) : x.pathInf t t = x t := by
  simp [pathInf]

/-- For `t < s` the interval `[s, t]` is empty and the infimum is the junk value `0`. -/
theorem pathInf_of_lt (hts : t < s) : x.pathInf s t = 0 := by
  rw [pathInf, Icc_eq_empty hts.not_ge, image_empty, Real.sInf_empty]

/-- The infimum over `[s, t]` is nondecreasing in the starting time `s ≤ t`. -/
theorem monotoneOn_pathInf_left (t : ℝ≥0) : MonotoneOn (x.pathInf · t) (Iic t) :=
  fun _ _ s' (hs't : s' ≤ t) hss' ↦ csInf_le_csInf (x.bddBelow_image_Icc _ t)
    ((nonempty_Icc.2 hs't).image x) (image_mono (Icc_subset_Icc_left hss'))

/-- The infimum over `[s, t]` is nonincreasing in the final time `t ≥ s`. -/
theorem antitoneOn_pathInf_right (s : ℝ≥0) : AntitoneOn (x.pathInf s) (Ici s) :=
  fun t (hst : s ≤ t) _ _ htt' ↦ csInf_le_csInf (x.bddBelow_image_Icc s _)
    ((nonempty_Icc.2 hst).image x) (image_mono (Icc_subset_Icc_right htt'))

/-- The infimum over `[s, t']` is the smaller of the infima over `[s, t]` and `[t, t']`, for
`s ≤ t ≤ t'`. -/
theorem min_pathInf_eq_pathInf (hst : s ≤ t) (htt' : t ≤ t') :
    min (x.pathInf s t) (x.pathInf t t') = x.pathInf s t' := by
  refine le_antisymm ((x.le_pathInf_iff (hst.trans htt')).2 fun r hsr hrt' ↦ ?_)
    (le_min (x.antitoneOn_pathInf_right s hst (hst.trans htt') htt')
      (x.monotoneOn_pathInf_left t' (hst.trans htt') htt' hst))
  rcases le_total r t with hrt | htr
  · exact (min_le_left _ _).trans (x.pathInf_le hsr hrt)
  · exact (min_le_right _ _).trans (x.pathInf_le htr hrt')

/-- For `s ≤ t`, the infimum over `[s, t]` of the path restarted at `τ` is the infimum of the path
over `[τ + s, τ + t]`, seen from its value at `τ`. -/
theorem pathInf_restart (τ : ℝ≥0) (hst : s ≤ t) :
    (restart τ x).pathInf s t = x.pathInf (τ + s) (τ + t) - x τ := by
  refine eq_of_forall_le_iff fun a ↦ ?_
  simp only [le_sub_iff_add_le, le_pathInf_iff _ hst, le_pathInf_iff _ (add_le_add_right hst τ),
    restart_apply]
  simpa only [image_const_add_Icc, mem_Icc, and_imp] using
    (forall_mem_image (f := (τ + ·)) (s := Icc s t) (p := fun r ↦ a + x τ ≤ x r)).symm

/-- The infimum over `[s, t]` is at most the left limit of the path at any time `r ∈ (s, t]`,
since `x (r-)` is a limit of values of `x` on `[s, r)`. -/
theorem pathInf_le_leftLim (hsr : s < r) (hrt : r ≤ t) :
    x.pathInf s t ≤ Function.leftLim x r :=
  isClosed_Ici.mem_of_mapClusterPt (mapClusterPt_leftLim x r) <|
    mem_of_superset (Ioc_mem_nhdsLE hsr) fun _ hu ↦ x.pathInf_le hu.1.le (hu.2.trans hrt)

variable {x}

/-- The infimum over `[s, t]` depends only on the values of the path on `[s, t]`. -/
theorem pathInf_congr {y : Cadlag ℝ} (h : ∀ r, s ≤ r → r ≤ t → x r = y r) :
    x.pathInf s t = y.pathInf s t := by
  rw [pathInf, pathInf, image_congr fun r (hr : r ∈ Icc s t) ↦ h r hr.1 hr.2]

/-- Stopping the path at a time `u ≥ t` does not change its infimum over `[s, t]`. -/
theorem pathInf_stop_of_le {u : ℝ≥0} (htu : t ≤ u) :
    (stop u x).pathInf s t = x.pathInf s t :=
  pathInf_congr fun r _ hrt ↦ by rw [stop_apply, min_eq_left (hrt.trans htu)]

/-- The infimum over `[s, t]` reads the path up to time `t` only. -/
@[simp] theorem pathInf_stop : (stop t x).pathInf s t = x.pathInf s t :=
  pathInf_stop_of_le le_rfl

/-- **Scaling of the infimum.** If `y r = a x (r / c)` with `a ≥ 0` and `c ≠ 0`, then
`inf_{[c s, c t]} y = a inf_{[s, t]} x`. -/
theorem pathInf_mul_of_forall_apply_eq {y : Cadlag ℝ} {a : ℝ} {c : ℝ≥0} (ha : 0 ≤ a)
    (hc : c ≠ 0) (hy : ∀ r, y r = a * x (r / c)) (s t : ℝ≥0) :
    y.pathInf (c * s) (c * t) = a * x.pathInf s t := by
  have hy' : ⇑y = (a * ·) ∘ x ∘ OrderIso.divRight₀ c (pos_of_ne_zero hc) :=
    funext fun r ↦ by rw [Function.comp_apply, Function.comp_apply, OrderIso.divRight₀_apply, hy]
  have himage : y '' Icc (c * s) (c * t) = a • x '' Icc s t := by
    rw [hy', image_comp, image_comp, OrderIso.image_Icc]
    simp only [OrderIso.divRight₀_apply, mul_div_cancel_left₀ _ hc]
    simp only [← smul_eq_mul, image_smul]
  rw [pathInf, himage, Real.sInf_smul_of_nonneg ha, smul_eq_mul, pathInf]

/-- For `s ≤ t`, the infimum over `[s, t]` is the infimum, over the rationals `q`, of `x q` when
`q ∈ [s, t]` and of `x t` otherwise: by right-continuity, every value of `x` on `[s, t)` is a limit
of values at rational times of `[s, t]`. -/
private theorem pathInf_eq_iInf_rat (hst : s ≤ t) :
    x.pathInf s t = ⨅ q : ℚ,
      if s ≤ (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal ≤ t then x (q : ℝ).toNNReal else x t := by
  set g : ℚ → ℝ := fun q ↦
    if s ≤ (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal ≤ t then x (q : ℝ).toNNReal else x t
  have hg (q : ℚ) : x.pathInf s t ≤ g q := by
    simp only [g]
    split_ifs with h
    · exact x.pathInf_le h.1 h.2
    · exact x.pathInf_le hst le_rfl
  have hbdd : BddBelow (range g) := ⟨x.pathInf s t, forall_mem_range.2 hg⟩
  refine le_antisymm (le_ciInf hg) ((x.le_pathInf_iff hst).2 fun r hsr hrt ↦ ?_)
  rcases hrt.lt_or_eq with hrt | rfl
  · -- Right-continuity at `r < t`: rational times just after `r` have values close to `x r`.
    by_contra! hlt
    have hev : ∀ᶠ u in 𝓝[>] r, x u < ⨅ q, g q :=
      (x.isCadlag.isRightContinuous r).eventually (Iio_mem_nhds hlt)
    obtain ⟨b, hrb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨q, hrq, hqb⟩ := exists_rat_btwn (show (r : ℝ) < (min b t : ℝ≥0) from
      NNReal.coe_lt_coe.2 (lt_min hrb hrt))
    have hq : r < (q : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hrq
    have hqb' : (q : ℝ).toNNReal < min b t :=
      (Real.toNNReal_lt_iff_lt_coe ((NNReal.coe_nonneg r).trans hrq.le)).2 hqb
    have hgq : g q = x (q : ℝ).toNNReal :=
      ite_eq_left ⟨hsr.trans hq.le, hqb'.le.trans (min_le_right _ _)⟩
    exact ((ciInf_le hbdd q).trans_eq hgq).not_gt (hb ⟨hq, hqb'.trans_le (min_le_left _ _)⟩)
  · -- At `r = t`, use a rational time after `t`.
    obtain ⟨q, hq⟩ := exists_rat_gt (r : ℝ)
    have hgq : g q = x r :=
      ite_eq_right fun h ↦ (h.2.trans_lt (Real.lt_toNNReal_iff_coe_lt.2 hq)).false
    exact (ciInf_le hbdd q).trans_eq hgq

/-- The infimum `inf_{[s,t]} x` is jointly Borel measurable in the path `x` and the starting
time `s`. -/
theorem measurable_pathInf₂ (t : ℝ≥0) :
    Measurable fun p : Cadlag ℝ × ℝ≥0 ↦ p.1.pathInf p.2 t := by
  have hfun : (fun p : Cadlag ℝ × ℝ≥0 ↦ p.1.pathInf p.2 t) = fun p ↦ if p.2 ≤ t then
      ⨅ q : ℚ, (if p.2 ≤ (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal ≤ t then p.1 (q : ℝ).toNNReal
        else p.1 t) else 0 := by
    ext ⟨y, s⟩
    split_ifs with hst
    · exact pathInf_eq_iInf_rat hst
    · exact y.pathInf_of_lt (not_le.1 hst)
  rw [hfun]
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (Measurable.iInf fun q ↦ Measurable.ite ?_ ((measurable_eval _).comp measurable_fst)
      ((measurable_eval t).comp measurable_fst)) measurable_const
  exact (measurableSet_le measurable_snd measurable_const).inter
    (MeasurableSet.const ((q : ℝ).toNNReal ≤ t))

/-- For fixed times, the infimum `inf_{[s,t]} x` is Borel measurable in the path. -/
theorem measurable_pathInf (s t : ℝ≥0) : Measurable fun x : Cadlag ℝ ↦ x.pathInf s t :=
  (measurable_pathInf₂ t).comp (measurable_id.prodMk measurable_const)

end TauCeti.Cadlag
