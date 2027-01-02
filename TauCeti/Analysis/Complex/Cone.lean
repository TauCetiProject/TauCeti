/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Cones in the complex plane contain segments of a fixed length

A cone `S` in `ℂ`, that is, a set stable under multiplication by positive reals, which does not
contain its vertex `0`, contains from each of its points the ray in the direction of that point
(`TauCeti.exists_forall_add_mul_mem_of_forall_mul_mem`). A truncated cone `S ∩ ball 0 ρ` contains
from each of its points a segment of the fixed length `ρ / 4`
(`TauCeti.exists_forall_add_mul_mem_inter_ball`). Open sectors and truncated open sectors are the
typical examples; these are the sets of parameters on which parameter-dependent estimates are
proved by moving along segments.

An open set contained in a closed sector `re r ≤ c |r|`, `c < 1`, does not contain `0`
(`TauCeti.zero_notMem_of_isOpen_of_forall_re_le_mul_norm`), so it lies in a larger open sector
(`TauCeti.exists_forall_re_lt_mul_norm`), to which these statements apply.

## Main results

* `TauCeti.exists_forall_add_mul_mem_of_forall_mul_mem`: a cone without its vertex contains a ray
  from each of its points.
* `TauCeti.exists_forall_add_mul_mem_inter_ball`: a truncated cone without its vertex contains a
  segment of a fixed length from each of its points.
* `TauCeti.zero_notMem_of_isOpen_of_forall_re_le_mul_norm`: an open set in the sector
  `re r ≤ c |r|`, `c < 1`, does not contain `0`.
* `TauCeti.exists_forall_re_lt_mul_norm`: a set avoiding `0` in the sector `re r ≤ c |r|`, `c < 1`,
  lies in an open sector `re r < c' |r|`, `c' < 1`.
-/

public section

open Set

namespace TauCeti

/-- A cone `S` in `ℂ` without its vertex contains a ray from each of its points. -/
theorem exists_forall_add_mul_mem_of_forall_mul_mem {S : Set ℂ} (h0 : (0 : ℂ) ∉ S)
    (hS : ∀ r ∈ S, ∀ t : ℝ, 0 < t → t * r ∈ S) {r : ℂ} (hr : r ∈ S) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → r + t * v ∈ S := by
  have hr0 : 0 < ‖r‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ hr)
  refine ⟨r / ‖r‖, by simp [hr0.ne'], fun t ht ↦ ?_⟩
  convert hS r hr (1 + t / ‖r‖) (by positivity) using 1
  push_cast
  ring

/-- A truncated cone `{r ∈ S | |r| < ρ}` in `ℂ` without its vertex, for instance a truncated open
sector, contains from each of its points a segment of a fixed length: towards the vertex from the
points with `|r| ≥ ρ / 2`, and away from it from the others. -/
theorem exists_forall_add_mul_mem_inter_ball {S : Set ℂ} (h0 : (0 : ℂ) ∉ S)
    (hS : ∀ r ∈ S, ∀ t : ℝ, 0 < t → t * r ∈ S) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ S ∩ Metric.ball 0 ρ, ∃ v : ℂ, ‖v‖ = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ S ∩ Metric.ball 0 ρ := by
  refine ⟨ρ / 4, by positivity, fun r ⟨hr, hrρ⟩ ↦ ?_⟩
  rw [mem_ball_zero_iff] at hrρ
  have hr0 : 0 < ‖r‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ hr)
  -- In the direction `ε r / |r|` one moves along the ray through `r`.
  have key {ε t : ℝ} (ht : 0 < ‖r‖ + ε * t) (ht' : ‖r‖ + ε * t < ρ) :
      r + t * (ε * (r / ‖r‖)) ∈ S ∩ Metric.ball 0 ρ := by
    have h : r + t * (ε * (r / ‖r‖)) = ((‖r‖ + ε * t) / ‖r‖ : ℝ) * r := by
      have : (‖r‖ : ℂ) ≠ 0 := mod_cast hr0.ne'
      push_cast
      field_simp
    refine ⟨h ▸ hS r hr _ (by positivity), ?_⟩
    rwa [mem_ball_zero_iff, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hr0.ne']
  rcases lt_or_ge ‖r‖ (ρ / 2) with h | h
  · refine ⟨(1 : ℝ) * (r / ‖r‖), by simp [hr0.ne'], fun t ht ↦ key ?_ ?_⟩ <;>
      linarith [ht.1, ht.2]
  · refine ⟨(-1 : ℝ) * (r / ‖r‖), by simp [hr0.ne'], fun t ht ↦ key ?_ ?_⟩ <;>
      linarith [ht.1, ht.2]

/-- An open set `U` contained in the closed sector `re r ≤ c |r|`, `c < 1`, does not contain the
vertex `0`, near which there are positive numbers. -/
theorem zero_notMem_of_isOpen_of_forall_re_le_mul_norm {U : Set ℂ} (hU : IsOpen U) {c : ℝ}
    (hc : c < 1) (h : ∀ r ∈ U, r.re ≤ c * ‖r‖) : (0 : ℂ) ∉ U := by
  intro h0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hε2 : 0 < ε / 2 := half_pos hε
  have := h (ε / 2 : ℝ) (hεU (by simpa [abs_of_pos hε] using half_lt_self hε))
  rw [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hε2.le] at this
  nlinarith

/-- A set `U` avoiding `0` and contained in the closed sector `re r ≤ c |r|`, `c < 1`, is contained
in an open sector `re r < c' |r|`, `c' < 1`. -/
theorem exists_forall_re_lt_mul_norm {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) {c : ℝ} (hc : c < 1)
    (h : ∀ r ∈ U, r.re ≤ c * ‖r‖) : ∃ c' < 1, ∀ r ∈ U, r.re < c' * ‖r‖ :=
  ⟨(c + 1) / 2, by linarith, fun r hr ↦ (h r hr).trans_lt <|
    mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.2 fun h ↦ h0 (h ▸ hr))⟩

end TauCeti
