/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Decaying orbits of one-parameter groups of linear maps

Let `F : ℝ → E →ₗ[ℝ] E` satisfy `F (s + t) = F s * F t` on a finite-dimensional real normed space
`E`, for instance `F t = exp (t • A)`. This file shows that decay of an orbit `t ↦ F t v` can be
tested along a sequence of times. No spectral theory is used: if `F (t i) v → 0`, then
`F (t i) w → 0` for every `w` in the span of the orbit of `v`, since the `F s` commute, and on this
finite-dimensional space the convergence is uniform on bounded sets.

## Main results

* `TauCeti.eventually_forall_mem_span_norm_apply_le`: the uniform decay on the span of the orbit.
* `TauCeti.tendsto_apply_atTop_of_tendsto`: if `F (t i) v → 0` for some times `t i → ∞`, then
  `F t v → 0` as `t → ∞`.
* `TauCeti.eq_zero_of_tendsto_apply_neg`: if `F (-t i) v → 0` while `F (t i) v` stays bounded, then
  `v = 0`.
-/

public section

open Filter Topology Module

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : ℝ → E →ₗ[ℝ] E} {l : Filter ι} {t : ι → ℝ} {v : E}

/-- If `F (t i) v → 0`, then the maps `F (t i)` tend to `0` uniformly on bounded subsets of the
span of the orbit of `v`. The times `t i` are arbitrary. -/
theorem eventually_forall_mem_span_norm_apply_le (hF : ∀ s r, F (s + r) = F s * F r)
    (h : Tendsto (fun i ↦ F (t i) v) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ w ∈ Submodule.span ℝ (Set.range fun s ↦ F s v), ‖F (t i) w‖ ≤ ε * ‖w‖ := by
  set W := Submodule.span ℝ (Set.range fun s ↦ F s v)
  have hW (w) (hw : w ∈ W) : Tendsto (fun i ↦ F (t i) w) l (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      have h1 := ((F s).continuous_of_finiteDimensional.tendsto 0).comp h
      rw [map_zero] at h1
      refine h1.congr fun i ↦ ?_
      rw [Function.comp_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← hF, ← hF, add_comm]
    | zero => simpa using tendsto_const_nhds
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul a x _ hx => simpa using hx.const_smul a
  let b := finBasis ℝ W
  obtain ⟨C, hC, hb⟩ := b.exists_opNorm_le (F := E)
  have hsmall : ∀ᶠ i in l, ∀ j, ‖F (t i) (b j)‖ ≤ ε / C :=
    eventually_all.2 fun j ↦ ((hW _ (b j).property).norm.eventually
      (ge_mem_nhds (by rw [norm_zero]; positivity)))
  filter_upwards [hsmall] with i hi w hw
  have h1 := (LinearMap.toContinuousLinearMap ((F (t i)).domRestrict W)).le_of_opNorm_le
    (hb (div_pos hε hC).le hi) ⟨w, hw⟩
  rwa [mul_div_cancel₀ _ hC.ne'] at h1

/-- If a continuous orbit `t ↦ F t v` of a one-parameter group of linear maps tends to `0` along
some times `t i → ∞`, then it tends to `0` as `t → ∞`. -/
theorem tendsto_apply_atTop_of_tendsto [l.NeBot] (hF : ∀ s r, F (s + r) = F s * F r)
    (hc : Continuous fun s ↦ F s v) (ht : Tendsto t l atTop)
    (h : Tendsto (fun i ↦ F (t i) v) l (𝓝 0)) : Tendsto (fun s ↦ F s v) atTop (𝓝 0) := by
  -- Some `F T` with `T > 0` halves the norm on the span of the orbit.
  obtain ⟨i, hi, hT⟩ := ((eventually_forall_mem_span_norm_apply_le hF h
    (one_half_pos (α := ℝ))).and (ht.eventually_gt_atTop 0)).exists
  set T := t i
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hmem (s : ℝ) : F s v ∈ Submodule.span ℝ (Set.range fun s ↦ F s v) :=
    Submodule.subset_span ⟨s, rfl⟩
  have hn (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 T) : ‖F (n * T + r) v‖ ≤ (1 / 2) ^ n * M := by
    induction n with
    | zero => simpa using hM r hr
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * T + r = T + (n * T + r) by push_cast; ring, hF,
        mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hi _ (hmem _)).trans (by gcongr)
  have hlim : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) ^ ⌊s / T⌋₊ * M) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (one_half_pos (α := ℝ)).le
      one_half_lt_one).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).mul_const M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with s hs
  have h1 : (⌊s / T⌋₊ : ℝ) * T ≤ s := (le_div_iff₀ hT).1 (Nat.floor_le (by positivity))
  have h2 : s < (⌊s / T⌋₊ + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one _)
  simpa using hn ⌊s / T⌋₊ (s - ⌊s / T⌋₊ * T) ⟨by linarith, by linarith⟩

/-- For a one-parameter group `F` of linear maps, a vector `v` with `F (-t i) v → 0` and `F (t i) v`
bounded, for instance along `t i → ∞`, is `0`. -/
theorem eq_zero_of_tendsto_apply_neg [l.NeBot] (hF : ∀ s r, F (s + r) = F s * F r) (hF0 : F 0 = 1)
    {C : ℝ} (hC : ∀ᶠ i in l, ‖F (t i) v‖ ≤ C) (h : Tendsto (fun i ↦ F (-t i) v) l (𝓝 0)) :
    v = 0 := by
  -- `v = F (-t i) (F (t i) v)`, and `F (-t i)` is small on the span of the orbit.
  have hle (ε : ℝ) (hε : 0 < ε) : ‖v‖ ≤ ε * C := by
    obtain ⟨i, hi, hCi⟩ := ((eventually_forall_mem_span_norm_apply_le hF h hε).and hC).exists
    have h1 := hi _ (Submodule.subset_span ⟨t i, rfl⟩)
    rw [← mul_apply_eq_comp, ← hF, neg_add_cancel, hF0, one_apply_eq_self] at h1
    exact h1.trans (by gcongr)
  have hlim : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const C
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hle))

end TauCeti
