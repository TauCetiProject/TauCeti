/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IncrementBound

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
* `TauCeti.CompressibleEuler.exists_lipschitzOnWith_of_isCausalCurve`: the causal curves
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
  have hcont := (hx.continuousOn_comp hκ).mono (hx.ordConnected.out hs ht)
  refine hx.apply_sub_le_integral_of_forall_le g hs ht hst
    ((hcont.fst.add (g.continuous.comp_continuousOn hcont.snd)).intervalIntegrable_of_Icc hst)
    fun r _ w hw ↦ ?_
  rw [← sub_le_iff_le_add, ← map_sub]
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
    hκ.comp (continuousOn_id.prodMk
      (intervalIntegral.continuousOn_of_norm_sub_sub_integral_le (μ := volume) h)) hD
  -- The curve is Lipschitz near each time, and on each compact subinterval.
  have hloc : LocallyLipschitzOn J x := fun t ht ↦ by
    obtain ⟨ε, hε, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball J).mem_iff.1
      (((hcont t ht).snd.norm.eventually_le_const (lt_add_one _)).and
        ((hcont t ht).fst.norm.eventually_le_const (lt_add_one _)))
    refine ⟨_, _, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))
      self_mem_nhdsWithin, intervalIntegral.lipschitzOnWith_of_norm_sub_sub_integral_le
        ((convex_ball t ε).ordConnected.inter hJ) (fun r hr ↦ (hball hr).1)
        (fun r hr ↦ (hball hr).2) fun s hs r hr ↦ h s hs.2 r hr.2⟩
  refine ⟨hJ, hD, hloc, ?_⟩
  filter_upwards [hloc.ae_differentiableWithinAt_of_mem (μ := volume), hJ.convex.ae_mem_interior]
    with t hd ht htJ
  have hn : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 (ht htJ)
  rw [derivWithin_of_mem_nhds hn]
  exact ⟨hd htJ, intervalIntegral.norm_deriv_sub_le_of_norm_sub_sub_integral_le hcont.snd hcont.fst
    h hn ((hd htJ).differentiableAt hn)⟩

/-- **Causal curves in a compact set are equi-Lipschitz.** If the cone field is continuous on the
compact set `K`, then one constant is a Lipschitz constant of every causal curve with graph in
`K`. -/
theorem exists_lipschitzOnWith_of_isCausalCurve (hK : IsCompact K)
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
