/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.ShortInterval

/-!
# The integral characterisation of causal curves

Let `κ = (c, v)` be a continuous cone field on `D ⊆ ℝ × E`, with `E` finite-dimensional. A
curve `x` over an interval `J` with graph in `D` is causal if and only if
`‖x t - x s - ∫ r in s..t, v (r, x r)‖ ≤ ∫ r in s..t, c (r, x r)` for all `s ≤ t` in `J`. This form
mentions no derivative, so it passes to limits.

## Main results

* `TauCeti.CompressibleEuler.IsCausalCurve.apply_sub_le_integral`: the integral inequality for a
  functional of norm at most `1` along a causal curve, in any normed space.
* `TauCeti.CompressibleEuler.IsCausalCurve.norm_sub_sub_integral_le`: the integral inequality along
  a causal curve, in any Banach space.
* `TauCeti.CompressibleEuler.isCausalCurve_iff_norm_sub_sub_integral_le`: the characterisation.
* `TauCeti.CompressibleEuler.IsCausalCurve.exists_lipschitzOnWith_of_isCompact`: the causal curves
  with graph in one compact set are equi-Lipschitz.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019).
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D K : Set (ℝ × E)} {J : Set ℝ} {x : ℝ → E}

/-- **The integral inequality along a causal curve, tested by a functional.** Along a causal curve a
linear functional `g` of norm at most `1` grows at most at the rate `c + g v`. -/
theorem IsCausalCurve.apply_sub_le_integral (hx : IsCausalCurve κ D J x) (hκ : ContinuousOn κ D)
    {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    g (x t) - g (x s) ≤ ∫ r in s..t, ((κ (r, x r)).1 + g (κ (r, x r)).2) := by
  have hsub : Icc s t ⊆ J := hx.ordConnected.out hs ht
  have hcont := (hx.continuousOn_comp hκ).mono hsub
  obtain ⟨K, hK⟩ := (hx.locallyLipschitzOn.mono hsub).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval (g ∘ x) s t :=
    (g.lipschitzWith.comp_lipschitzOnWith (uIcc_of_le hst ▸ hK)).absolutelyContinuousOnInterval
  refine hac.integral_deriv_eq_sub.symm.trans_le
    (intervalIntegral.integral_mono_ae_restrict hst hac.intervalIntegrable_deriv
      ((hcont.fst.add (g.continuous.comp_continuousOn hcont.snd)).intervalIntegrable_of_Icc hst)
      ((ae_restrict_iff' measurableSet_Icc).2 ?_))
  filter_upwards [hx.ae_hasDerivAt hsub] with r hr hrI
  obtain ⟨w, hw, hwκ⟩ := hr hrI
  rw [(g.hasFDerivAt.comp_hasDerivAt r hw).deriv, ← sub_le_iff_le_add, ← map_sub]
  calc g (w - (κ (r, x r)).2) ≤ ‖g‖ * ‖w - (κ (r, x r)).2‖ :=
        (le_abs_self _).trans (g.le_opNorm _)
    _ ≤ 1 * ‖w - (κ (r, x r)).2‖ := by gcongr
    _ ≤ (κ (r, x r)).1 := by rwa [one_mul]

/-- **The integral inequality along a causal curve.** The displacement of a causal curve over a time
interval differs from the integral of the drift `v` by at most the integral of the speed `c`. -/
theorem IsCausalCurve.norm_sub_sub_integral_le [CompleteSpace E] (hx : IsCausalCurve κ D J x)
    (hκ : ContinuousOn κ D) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    ‖x t - x s - ∫ r in s..t, (κ (r, x r)).2‖ ≤ ∫ r in s..t, (κ (r, x r)).1 := by
  have hcont := (hx.continuousOn_comp hκ).mono (hx.ordConnected.out hs ht)
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (x t - x s - ∫ r in s..t, (κ (r, x r)).2)
  have hgv : IntervalIntegrable (fun r ↦ g (κ (r, x r)).2) volume s t :=
    (g.continuous.comp_continuousOn hcont.snd).intervalIntegrable_of_Icc hst
  have h := hx.apply_sub_le_integral hκ hg hs ht hst
  rw [intervalIntegral.integral_add (hcont.fst.intervalIntegrable_of_Icc hst)
      hgv, g.intervalIntegral_comp_comm (hcont.snd.intervalIntegrable_of_Icc hst)] at h
  simp only [map_sub, RCLike.ofReal_real_eq_id, id_eq] at hgx
  linarith

/-- A curve with the integral inequality is continuous, for an arbitrary cone field. -/
private theorem continuousOn_of_norm_sub_sub_integral_le (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
    ‖x t - x s - ∫ r in s..t, (κ (r, x r)).2‖ ≤ ∫ r in s..t, (κ (r, x r)).1) :
    ContinuousOn x J := by
  intro t ht
  have hc := (intervalIntegral.tendsto_integral_nhds_left (μ := volume) (fun r ↦ (κ (r, x r)).1)
    (a := t) Real.volume_singleton).norm.mono_left (nhdsWithin_le_nhds (s := J))
  have hv := (intervalIntegral.tendsto_integral_nhds_left (μ := volume) (fun r ↦ (κ (r, x r)).2)
    (a := t) Real.volume_singleton).norm.mono_left (nhdsWithin_le_nhds (s := J))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hc.add hv))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rcases le_total t s with hts | hts
  · have h₁ := norm_le_insert' (x s - x t) (∫ r in t..s, (κ (r, x r)).2)
    linarith [h t ht s hs hts, le_abs_self (∫ r in t..s, (κ (r, x r)).1)]
  · have h₁ := norm_le_insert' (x t - x s) (∫ r in s..t, (κ (r, x r)).2)
    rw [norm_sub_rev, intervalIntegral.integral_symm s t, intervalIntegral.integral_symm s t,
      abs_neg, norm_neg]
    linarith [h s hs t ht hts, le_abs_self (∫ r in s..t, (κ (r, x r)).1)]

/-- A curve with the integral inequality is Lipschitz where `‖v‖ ≤ M₁` and `c ≤ M₂`. -/
private theorem lipschitzOnWith_of_norm_sub_sub_integral_le (hJ : J.OrdConnected) {M₁ M₂ : ℝ}
    (hv : ∀ t ∈ J, ‖(κ (t, x t)).2‖ ≤ M₁) (hc : ∀ t ∈ J, ‖(κ (t, x t)).1‖ ≤ M₂)
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      ‖x t - x s - ∫ r in s..t, (κ (r, x r)).2‖ ≤ ∫ r in s..t, (κ (r, x r)).1) :
    LipschitzOnWith (M₁ + M₂).toNNReal x J := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s hs t ht (le_of_not_ge hst)
  have hsub : uIoc s t ⊆ J := uIoc_subset_uIcc.trans (uIcc_of_le hst ▸ hJ.out hs ht)
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    fun r hr ↦ hv r (hsub hr)
  have h₂ := (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) fun r hr ↦ hc r (hsub hr))
  have h₃ := norm_le_insert' (x t - x s) (∫ r in s..t, (κ (r, x r)).2)
  rw [dist_eq_norm, Real.dist_eq]
  calc ‖x t - x s‖ ≤ (M₁ + M₂) * |t - s| := by linarith [h s hs t ht hst]
    _ ≤ (M₁ + M₂).toNNReal * |t - s| := by gcongr; exact Real.le_coe_toNNReal _

/-- A curve with the integral inequality has its velocity in the cone at every interior time at
which it is differentiable. -/
private theorem norm_deriv_sub_le_of_norm_sub_sub_integral_le [CompleteSpace E]
    (hκ : ContinuousOn (fun t ↦ κ (t, x t)) J) (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      ‖x t - x s - ∫ r in s..t, (κ (r, x r)).2‖ ≤ ∫ r in s..t, (κ (r, x r)).1) {t : ℝ}
    (ht : J ∈ 𝓝 t) (hd : DifferentiableAt ℝ x t) :
    ‖deriv x t - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1 := by
  have hti : t ∈ interior J := mem_interior_iff_mem_nhds.2 ht
  have hint := hκ.mono interior_subset
  have hc : HasDerivAt (fun s ↦ ∫ r in t..s, (κ (r, x r)).1) (κ (t, x t)).1 t :=
    intervalIntegral.integral_hasDerivAt_right .refl
      (hint.fst.stronglyMeasurableAtFilter isOpen_interior t hti) (hκ.fst.continuousAt ht)
  have hv : HasDerivAt (fun s ↦ ∫ r in t..s, (κ (r, x r)).2) (κ (t, x t)).2 t :=
    intervalIntegral.integral_hasDerivAt_right .refl
      (hint.snd.stronglyMeasurableAtFilter isOpen_interior t hti) (hκ.snd.continuousAt ht)
  have hy := ((hd.hasDerivAt.sub_const (x t)).sub hv).hasDerivWithinAt (s := Ioi t)
  refine le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hy).norm
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hc.hasDerivWithinAt (s := Ioi t))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with s hts hsJ
  have hts' : 0 < s - t := sub_pos.2 hts
  simp only [slope_def_module, Pi.sub_apply, intervalIntegral.integral_same,
    sub_self, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hts']
  rw [smul_eq_mul]
  gcongr
  exact h t (mem_of_mem_nhds ht) s hsJ (le_of_lt hts)

/-- **The integral characterisation of causal curves.** Let `κ = (c, v)` be a continuous cone field
on `D`. A curve over an interval `J` with graph in `D` is causal if and only if over every time
interval its displacement differs from the integral of `v` along it by at most the integral of `c`
along it. Continuity of the curve need not be assumed, since it follows from either side. -/
theorem isCausalCurve_iff_norm_sub_sub_integral_le [FiniteDimensional ℝ E]
    (hκ : ContinuousOn κ D) (hJ : J.OrdConnected) (hD : ∀ t ∈ J, (t, x t) ∈ D) :
    IsCausalCurve κ D J x ↔ ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      ‖x t - x s - ∫ r in s..t, (κ (r, x r)).2‖ ≤ ∫ r in s..t, (κ (r, x r)).1 := by
  have := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h s hs t ht hst ↦ h.norm_sub_sub_integral_le hκ hs ht hst, fun h ↦ ?_⟩
  have hcont : ContinuousOn (fun t ↦ κ (t, x t)) J :=
    hκ.comp (continuousOn_id.prodMk (continuousOn_of_norm_sub_sub_integral_le h)) hD
  -- The curve is Lipschitz near each time, and on each compact subinterval.
  have hloc : LocallyLipschitzOn J x := fun t ht ↦ by
    obtain ⟨ε, hε, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball J).mem_iff.1
      (((hcont t ht).snd.norm.eventually_le_const (lt_add_one _)).and
        ((hcont t ht).fst.norm.eventually_le_const (lt_add_one _)))
    refine ⟨_, _, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))
      self_mem_nhdsWithin, lipschitzOnWith_of_norm_sub_sub_integral_le
        ((convex_ball t ε).ordConnected.inter hJ) (fun r hr ↦ (hball hr).1)
        (fun r hr ↦ (hball hr).2) fun s hs r hr ↦ h s hs.2 r hr.2⟩
  have hbv : LocallyBoundedVariationOn x J := fun a b ha hb ↦ by
    obtain ⟨M, hM⟩ := (hloc.mono (hJ.out ha hb)).exists_lipschitzOnWith_of_compact isCompact_Icc
    rcases le_or_gt a b with hab | hab
    · simpa using (hM.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).mono
        (subset_inter inter_subset_right inter_subset_right)
    · simp [Icc_eq_empty hab.not_ge, BoundedVariationOn]
  refine ⟨hJ, hD, hloc, ?_⟩
  filter_upwards [hbv.ae_differentiableWithinAt_of_mem, hJ.convex.ae_mem_interior] with t hd ht htJ
  have hn : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 (ht htJ)
  rw [derivWithin_of_mem_nhds hn]
  exact ⟨hd htJ, norm_deriv_sub_le_of_norm_sub_sub_integral_le hcont h hn
    ((hd htJ).differentiableAt hn)⟩

/-- **Causal curves in a compact set are equi-Lipschitz.** If the cone field is continuous on the
compact set `K`, then one constant is a Lipschitz constant of every causal curve with graph in
`K`. -/
theorem IsCausalCurve.exists_lipschitzOnWith_of_isCompact (hK : IsCompact K)
    (hκ : ContinuousOn κ K) : ∃ M : ℝ≥0, ∀ ⦃J : Set ℝ⦄ ⦃x : ℝ → E⦄, IsCausalCurve κ K J x →
      LipschitzOnWith M x J := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hκ.snd.norm.add hκ.fst)
  refine ⟨M.toNNReal, fun J x hx ↦ LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s hs t ht (le_of_not_ge hst)
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
  refine (hx.norm_sub_le (fun r hr ↦ (Real.le_norm_self _).trans (hM _ (hx.mem r hr)))
    hs ht hst).trans ?_
  have := sub_nonneg.2 hst
  gcongr
  exact Real.le_coe_toNNReal _

end TauCeti.CompressibleEuler
