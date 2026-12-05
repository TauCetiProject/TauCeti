/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Meromorphic order as a logarithmic slope

For a meromorphic function of finite order at `x`, the quotient
`log ‖f z‖ / log ‖z - x‖` tends to that order as `z → x`, `z ≠ x`.
This detects both zeros and poles from norm asymptotics, without computing a Laurent series.
The result holds for functions valued in a normed space over any nontrivially normed field.
-/

public section

open Filter Topology

/-- The logarithmic slope of the norm of a meromorphic function is its order, provided the
function does not vanish identically near the point. This applies to both zeros and poles. -/
theorem MeromorphicAt.tendsto_log_norm_div_log_norm_sub
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {x : 𝕜} {n : ℤ} (hf : MeromorphicAt f x)
    (hn : meromorphicOrderAt f x = n) :
    Tendsto (fun z ↦ Real.log ‖f z‖ / Real.log ‖z - x‖)
      (𝓝[≠] x) (𝓝 (n : ℝ)) := by
  obtain ⟨g, hg, hg0, heq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn
  have hlog := hg.continuousAt.norm.log (norm_ne_zero_iff.mpr hg0)
  have hden : Tendsto (fun z : 𝕜 ↦ Real.log ‖z - x‖)
      (𝓝[≠] x) atBot := by
    have hsub : Tendsto (fun z : 𝕜 ↦ z - x) (𝓝[≠] x) (𝓝 0) := by
      have hc : Continuous (fun z : 𝕜 ↦ z - x) := by fun_prop
      simpa only [sub_self] using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    exact Real.tendsto_log_nhdsGT_zero.comp <|
      tendsto_norm_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsub, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_ne_zero] using hz⟩)
  have hlim := (hlog.mono_left nhdsWithin_le_nhds).div_atBot hden
  have h := hlim.const_add (n : ℝ)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [heq, (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    hden.eventually (eventually_lt_atBot (0 : ℝ)), self_mem_nhdsWithin] with z hz hgz hd hz0
  rw [hz, norm_smul, norm_zpow, Real.log_mul
    (zpow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz0)))
    (norm_ne_zero_iff.mpr hgz), Real.log_zpow]
  field_simp [ne_of_lt hd]
