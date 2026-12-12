/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.LowerSemicontinuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Variational.QuadraticAction.FirstVariation
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Variational.MinimizingSequence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness and attainment for quadratic actions

A coercive quadratic action attains its minimum among paths in a compact constraint with
fixed endpoints and square-integrable velocities, provided an admissible path exists.
Bounded velocities give a subsequence with uniform position convergence and weak velocity
convergence. The primitive formula passes to the limit, and lower semicontinuity gives
minimality. For convex constraints an affine primitive supplies a competitor.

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If the primitives of weakly convergent `L²` velocities converge pointwise, the limit is
the primitive of the weak limit, based at the limiting left endpoint. -/
theorem eq_add_intervalIntegral_of_weak_velocity_limit
    {a b : ℝ} {u : ℕ → ℝ → E} {g : ℝ → E}
    {v : ℕ → Lp E 2 (volume.restrict (Icc a b))}
    {w : Lp E 2 (volume.restrict (Icc a b))}
    (hprimitive : ∀ n t, t ∈ Icc a b → u n t = u n a + ∫ s in a..t, v n s)
    (hpoint : ∀ t ∈ Icc a b, Tendsto (fun n ↦ u n t) atTop (𝓝 (g t)))
    (hweak : ∀ l : Lp E 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ,
      Tendsto (fun n ↦ l (v n)) atTop (𝓝 (l w)))
    {t : ℝ} (ht : t ∈ Icc a b) : g t = g a + ∫ s in a..t, w s := by
  apply ext_inner_left ℝ
  intro z
  let test : Lp E 2 (volume.restrict (Icc a b)) :=
    indicatorConstLp 2 (s := Icc a t) measurableSet_Icc (measure_ne_top _ _) z
  have htest (q : Lp E 2 (volume.restrict (Icc a b))) :
      inner ℝ test q = inner ℝ z (∫ s in a..t, q s) := by
    dsimp only [test]
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have hw := hweak (innerSL ℝ test)
  simp only [innerSL_apply_apply, htest] at hw
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsum := (Filter.Tendsto.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := z)) (hpoint a ha)).add hw
  have hsum' : Tendsto (fun n ↦ inner ℝ z (u n t)) atTop
      (𝓝 (inner ℝ z (g a + ∫ s in a..t, w s))) := by
    simpa only [inner_add_right, hprimitive _ _ ht] using hsum
  exact tendsto_nhds_unique
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hpoint t ht)) hsum'

/-- Square-integrable integral paths in a fixed compact set, with uniformly bounded
velocities, have a common subsequence converging uniformly in position and weakly in velocity. -/
theorem exists_tendstoUniformlyOn_subseq_toWeakSpace_of_bounded_velocity
    {a b : ℝ} (hab : a ≤ b) {K : Set E} (hK : IsCompact K)
    {u : ℕ → ℝ → E} {v : ℕ → Lp E 2 (volume.restrict (Icc a b))} {C : ℝ}
    (hu : ∀ n, MapsTo (u n) (Icc a b) K) (hbound : ∀ n, ‖v n‖ ≤ C)
    (hprimitive : ∀ n t, t ∈ Icc a b → u n t = u n a + ∫ s in a..t, v n s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℝ → E) (w : Lp E 2 (volume.restrict (Icc a b))),
      ContinuousOn g (Icc a b) ∧ MapsTo g (Icc a b) K ∧
      TendstoUniformlyOn (fun n ↦ u (φ n)) g atTop (Icc a b) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (v (φ n))) atTop (𝓝 (toWeakSpace ℝ _ w)) ∧
      ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, w s := by
  have hmod (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (u n t) (u n s) ≤ Real.sqrt (t - s) * C := by
    have hv := MemLp.intervalIntegrable_of_Icc (Lp.memLp (v n)) (by norm_num) hab
    have hstint : IntervalIntegrable (v n) volume s t :=
      hv.mono_set (by simpa only [uIcc_of_le hst, uIcc_of_le hab] using Icc_subset_Icc hs.1 ht.2)
    have has : IntervalIntegrable (v n) volume a s :=
      hv.mono_set (by simpa only [uIcc_of_le hs.1, uIcc_of_le hab] using Icc_subset_Icc_right hs.2)
    rw [dist_eq_norm, hprimitive n t ht, hprimitive n s hs,
      ← intervalIntegral.integral_add_adjacent_intervals has hstint]
    simpa only [← add_assoc, add_sub_cancel_left] using
      (Lp.norm_intervalIntegral_le_sqrt_mul_norm (v n) hs ht hst).trans
        (mul_le_mul_of_nonneg_left (hbound n) (Real.sqrt_nonneg _))
  have hρ : Tendsto (fun r : ℝ ↦ Real.sqrt r * C) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mul_const C
  obtain ⟨ψ, hψ, g, hg, hlim⟩ :=
    exists_tendstoUniformlyOn_Icc_subseq_of_modulus hK hu hρ hmod
  have hbounded : Bornology.IsBounded (range (v ∘ ψ)) := by
    refine (Metric.isBounded_closedBall
      (x := (0 : Lp E 2 (volume.restrict (Icc a b)))) (r := C)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Function.comp_apply, dist_eq_norm, sub_zero]
    exact hbound (ψ n)
  obtain ⟨w, θ, hθ, hweak⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (𝕜 := ℝ) surjective_inclusionInDoubleDual_of_uniformConvexSpace hbounded
  have hgK : MapsTo g (Icc a b) K := fun t ht ↦
    hK.isClosed.mem_of_tendsto (hlim.tendsto_at ht) (Eventually.of_forall fun n ↦ hu (ψ n) ht)
  have hlim' : TendstoUniformlyOn (fun n ↦ u (ψ (θ n))) g atTop (Icc a b) :=
    fun U hU ↦ hθ.tendsto_atTop.eventually (hlim U hU)
  refine ⟨ψ ∘ θ, hψ.comp hθ, g, w, hg, hgK, hlim', hweak, fun t ht ↦ ?_⟩
  apply eq_add_intervalIntegral_of_weak_velocity_limit
    (fun n r hr ↦ hprimitive (ψ (θ n)) r hr) (fun r hr ↦ hlim'.tendsto_at hr) _ ht
  intro l
  simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) l).continuousAt.tendsto.comp hweak)

omit [CompleteSpace E] in
private theorem quadraticAction_velocity_coercive
    {a b : ℝ} (hab : a ≤ b) {K : Set E}
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {c B : ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    (hc : ∀ z ∈ Icc a b ×ˢ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ G z v v)
    (hB : ∀ z ∈ Icc a b ×ˢ K, -B ≤ V z)
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (huK : MapsTo u (Icc a b) K)
    (w : Lp E 2 (volume.restrict (Icc a b))) :
    c / 2 * ‖w‖ ^ 2 - B * (b - a) ≤ quadraticAction G V u w a b := by
  have hA : IntervalIntegrable
      (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b :=
    intervalIntegrable_quadraticDensity_of_mapsTo hab hG hV hu huK (Lp.memLp w)
  have hW : IntervalIntegrable (fun t ↦ c / 2 * ‖w t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (((Lp.memLp w).integrable_norm_pow (by norm_num)).const_mul (c / 2))
  have hle := intervalIntegral.integral_mono_on hab
    (hW.sub (intervalIntegrable_const (c := B))) hA fun t ht ↦ by
    specialize hc (t, u t) ⟨ht, huK ht⟩ (w t)
    specialize hB (t, u t) ⟨ht, huK ht⟩
    linarith
  rw [intervalIntegral.integral_sub hW intervalIntegrable_const] at hle
  -- Evaluate the comparison integral using the norm in the restricted L² space.
  rw [quadraticAction_def]
  have hnorm : (∫ t in a..b, ‖w t‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      Lp.integral_norm_sq_eq_norm_sq]
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a), hnorm] using hle

omit [CompleteSpace E] in
private theorem quadraticAction_primitive_toLp {a b : ℝ} (hab : a ≤ b)
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {p : E} {u w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (hprim : ∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) :
    EqOn (fun t ↦ p + ∫ s in a..t, hw.toLp w s) u (Icc a b) ∧
      quadraticAction G V (fun t ↦ p + ∫ s in a..t, hw.toLp w s) (hw.toLp w) a b =
        quadraticAction G V u w a b := by
  have hEq : EqOn (fun t ↦ p + ∫ s in a..t, hw.toLp w s) u (Icc a b) := fun t ht ↦ by
    rw [hprim t ht]
    apply congrArg (p + ·)
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hw.coeFn_toLp
  refine ⟨hEq, ?_⟩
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
  have hpatha (w : L) : path w a = p := by simp [path]
  have hpathc (w : L) : ContinuousOn (path w) (Icc a b) :=
    intervalIntegral.continuousOn_of_forall_eq_add_integral hab (path w)
      (MemLp.intervalIntegrable_of_Icc (Lp.memLp w) (by norm_num) hab)
      (fun _ _ ↦ by simp [path])
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hV
  have hcoer (w : L) (hw : w ∈ S) : c / 2 * ‖w‖ ^ 2 - B * (b - a) ≤ A w :=
    quadraticAction_velocity_coercive hab hG hV hcoercive
      (fun z hz ↦ (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB z hz)).1)
      (hpathc w) hw.1 w
  have hAdmissible {u w : ℝ → E} (hu : MapsTo u (Icc a b) K) (hub : u b = q)
      (hw : MemLp w 2 (volume.restrict (Icc a b)))
      (hprim : ∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) :
      hw.toLp w ∈ S ∧ A (hw.toLp w) = quadraticAction G V u w a b := by
    obtain ⟨hEq, hA⟩ := quadraticAction_primitive_toLp (G := G) (V := V) hab hw hprim
    have hEq' : EqOn (path (hw.toLp w)) u (Icc a b) := hEq
    exact ⟨⟨fun _ ht ↦ hEq' ht ▸ hu ht, (hEq' ⟨hab, le_rfl⟩).trans hub⟩, hA⟩
  -- Select a minimizing sequence in the feasible velocity set.
  have hS : S.Nonempty := by
    obtain ⟨u, w, hu, hub, hw, hprim⟩ := hpath
    exact ⟨hw.toLp w, (hAdmissible hu hub hw hprim).1⟩
  obtain ⟨hBelow, w, C, hw, hbound, hlim⟩ :=
    exists_bounded_minimizing_sequence_of_mul_norm_sq_sub_le hS (half_pos hc) hcoer
  -- Use the same subsequence for uniform position and weak velocity convergence.
  obtain ⟨φ, hφ, u, z, huc, hu, hun, hweak, hprim⟩ :=
    exists_tendstoUniformlyOn_subseq_toWeakSpace_of_bounded_velocity
      hab hK (C := C) (fun n ↦ (hw n).1)
      hbound (fun n t _ ↦ by simp only [path, intervalIntegral.integral_same, add_zero])
  have hua : u a = p := tendsto_nhds_unique (hun.tendsto_at ⟨le_rfl, hab⟩)
    (by simpa only [hpatha] using tendsto_const_nhds)
  have hub : u b = q := tendsto_nhds_unique (hun.tendsto_at ⟨hab, le_rfl⟩)
    (by simpa only [(hw (φ _)).2] using tendsto_const_nhds)
  -- Lower semicontinuity gives the action bound at the limit.
  have hpos (x : ℝ × E) (hx : x ∈ Icc a b ×ˢ K) (v : E) : 0 ≤ G x v v :=
    (by positivity : 0 ≤ c * ‖v‖ ^ 2).trans (hcoercive x hx v)
  have hmin := quadraticAction_le_of_tendsto hab hK hG hV hpos
    (Eventually.of_forall fun n ↦ hpathc (w (φ n))) hun
    (Eventually.of_forall fun n ↦ (hw (φ n)).1) hweak (hlim.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun _ ↦ le_rfl)
  -- Translate the velocity comparison to the path-minimizer predicate.
  refine ⟨u, z, hua, hub, (isQuadraticActionMinimizerOn_iff G V K u z a b).2 ?_⟩
  refine ⟨hab, hu, Lp.memLp z, hprim,
    intervalIntegrable_quadraticDensity_of_mapsTo hab hG hV huc hu (Lp.memLp z), ?_⟩
  intro v y hy hv hva hvb hpr _
  obtain ⟨hyS, heq⟩ := hAdmissible hv (hvb.trans hub) hy (by simpa only [hva, hua] using hpr)
  exact hmin.trans (heq ▸ csInf_le hBelow (mem_image_of_mem A hyS))

end TauCeti
