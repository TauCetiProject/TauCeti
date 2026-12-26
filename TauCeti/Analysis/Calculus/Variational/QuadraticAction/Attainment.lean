/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
import TauCeti.Analysis.Calculus.Variational.QuadraticAction.LowerSemicontinuity
import TauCeti.Analysis.Variational.MinimizingSequence
import TauCeti.MeasureTheory.Function.Lp.Reflexive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.WeakL2Primitive
import TauCeti.Topology.Order.IsLUB

/-!
# Compactness and attainment for quadratic actions

A coercive quadratic action attains its minimum among paths in a compact constraint with
fixed endpoints and square-integrable velocities, provided an admissible path exists.
Bounded velocities give a subsequence with uniform position convergence and weak velocity
convergence. The primitive formula passes to the limit, and lower semicontinuity gives
minimality.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem quadraticAction_admissible_toLp {a b : ℝ} (hab : a ≤ b)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {p q : E} {u w : ℝ → E}
    {K : Set E} (hu : MapsTo u (Icc a b) K) (hub : u b = q)
    (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (hprim : ∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) :
    (MapsTo (fun t ↦ p + ∫ s in a..t, hw.toLp w s) (Icc a b) K ∧
      p + ∫ s in a..b, hw.toLp w s = q) ∧
      quadraticAction G V (fun t ↦ p + ∫ s in a..t, hw.toLp w s) (hw.toLp w) a b =
        quadraticAction G V u w a b := by
  have hEq : EqOn (fun t ↦ p + ∫ s in a..t, hw.toLp w s) u (Icc a b) := fun t ht ↦ by
    rw [hprim t ht]
    apply congrArg (p + ·)
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hw.coeFn_toLp
  refine ⟨⟨fun t ht ↦ hEq ht ▸ hu ht, (hEq ⟨hab, le_rfl⟩).trans hub⟩, ?_⟩
  have hEq' : EqOn (fun t ↦ p + ∫ s in a..t, hw.toLp w s) u (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hEq
  rw [quadraticAction_congr_position hEq']
  exact quadraticAction_congr_velocity hab hw.coeFn_toLp

/-- A uniformly coercive quadratic action with continuous coefficients attains its minimum
among fixed-endpoint integral paths with square-integrable velocity in a compact constraint
set, provided there is an admissible path. -/
theorem exists_isQuadraticActionMinimizerOn_of_isCompact
    {a b : ℝ} (hab : a ≤ b) {K : Set E} (hK : IsCompact K)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    {c : ℝ} (hc : 0 < c) (hcoercive : ∀ z ∈ Icc a b ×ˢ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ G z v v)
    {p q : E} (hpath : ∃ u w : ℝ → E, MapsTo u (Icc a b) K ∧ u b = q ∧
      MemLp w 2 (volume.restrict (Icc a b)) ∧
      ∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) :
    ∃ u w : ℝ → E, u a = p ∧ u b = q ∧ IsQuadraticActionMinimizerOn G V K u w a b := by
  let L := Lp E 2 (volume.restrict (Icc a b))
  let path (w : L) (t : ℝ) := p + ∫ s in a..t, w s
  let S : Set L := {w | MapsTo (path w) (Icc a b) K ∧ path w b = q}
  let A (w : L) := quadraticAction G V (path w) w a b
  have hpathc (w : L) : ContinuousOn (path w) (Icc a b) :=
    intervalIntegral.continuousOn_of_forall_eq_add_integral hab (path w)
      (MemLp.intervalIntegrable_of_Icc (Lp.memLp w) (by norm_num) hab)
      (fun _ _ ↦ by simp [path])
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hV
  have hcoer (w : L) (hw : w ∈ S) : c / 2 * ‖w‖ ^ 2 - B * (b - a) ≤ A w :=
    mul_norm_sq_sub_le_quadraticAction hab hG hV hcoercive
      (fun z hz ↦ (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB z hz)).1)
      (hpathc w) hw.1 w
  obtain ⟨u₀, w₀, hu₀, hu₀b, hw₀, hprim₀⟩ := hpath
  have hS : S.Nonempty := ⟨hw₀.toLp w₀,
    (quadraticAction_admissible_toLp (G := G) (V := V) hab hu₀ hu₀b hw₀ hprim₀).1⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hp : p ∈ K := by
    simpa only [hprim₀ a ha, intervalIntegral.integral_same, add_zero] using hu₀ ha
  have hreflexive := Lp.surjective_inclusionInDoubleDual_of_coercive
    (volume.restrict (Icc a b)) (G (a, p)) hc (hcoercive (a, p) ⟨ha, hp⟩)
  have hBelow : BddBelow (A '' S) := ⟨-B * (b - a), by
    rintro _ ⟨w, hw, rfl⟩
    have hnonneg : 0 ≤ c / 2 * ‖w‖ ^ 2 := by positivity
    linarith [hcoer w hw]⟩
  obtain ⟨w, hw, -, hlim⟩ := exists_seq_forall_mem_and_tendsto_sInf hS hBelow
  have hsub := ((hasBoundedSublevelsOn_norm_pow (S := S) two_ne_zero).const_mul (half_pos hc))
    |>.sub_of_bddAbove (F := fun _ ↦ B * (b - a))
      ⟨B * (b - a), by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ |>.of_le hcoer
  obtain ⟨φ, hφ, u, z, huc, hu, hun, hweak, hprim⟩ :=
    exists_tendstoUniformlyOn_subseq_toWeakSpace_of_bounded_velocity
      hab hreflexive hK (fun n ↦ (hw n).1) (hsub.isBounded_range_of_tendsto hw hlim)
      (fun n t _ ↦ by simp only [path, intervalIntegral.integral_same, add_zero])
  have hua : u a = p := tendsto_nhds_unique (hun.tendsto_at ha)
    (by simpa only [path, intervalIntegral.integral_same, add_zero] using tendsto_const_nhds)
  have hub : u b = q := tendsto_nhds_unique (hun.tendsto_at ⟨hab, le_rfl⟩)
    (by simpa only [(hw (φ _)).2] using tendsto_const_nhds)
  have hpos (x : ℝ × E) (hx : x ∈ Icc a b ×ˢ K) (v : E) : 0 ≤ G x v v :=
    (by positivity : 0 ≤ c * ‖v‖ ^ 2).trans (hcoercive x hx v)
  have hmin := quadraticAction_le_of_tendsto hab hK hG hV hpos
    (Eventually.of_forall fun n ↦ hpathc (w (φ n))) hun
    (Eventually.of_forall fun n ↦ (hw (φ n)).1) hweak (hlim.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨u, z, hua, hub, (isQuadraticActionMinimizerOn_iff G V K u z a b).2 ?_⟩
  refine ⟨hab, hu, Lp.memLp z, hprim,
    intervalIntegrable_quadraticDensity_of_mapsTo hab hG hV huc hu (Lp.memLp z), ?_⟩
  intro v y hy hv hva hvb hpr _
  have ⟨hyS, heq⟩ : hy.toLp y ∈ S ∧ A (hy.toLp y) = quadraticAction G V v y a b :=
    quadraticAction_admissible_toLp hab hv (hvb.trans hub) hy (by simpa only [hva, hua] using hpr)
  exact hmin.trans (heq ▸ csInf_le hBelow (mem_image_of_mem A hyS))

end TauCeti
