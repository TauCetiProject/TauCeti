/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Module.Dual.SeparatingForm

/-!
# Smooth functions with strict contact at a relative local maximum

A separating bilinear form yields a smooth penalty with vanishing first and second derivatives.
Adding it to a test function and cutting off outside a compact neighbourhood makes the contact
strict while preserving both derivatives. This is the strict-contact step in the proof of the
Barles–Souganidis half-relaxed limit theorem.
-/

public section

open Filter Metric Set TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- For a separable set `t` and a point `x₀` there is a smooth function that is positive on `t` away
from `x₀` and whose value and first two derivatives at `x₀` are zero. -/
theorem TopologicalSpace.IsSeparable.exists_contDiff_pos_of_ne
    {t : Set E} (ht : IsSeparable t) (x₀ : E) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ t, x ≠ x₀ → 0 < g x) ∧
      g x₀ = 0 ∧ fderiv ℝ g x₀ = 0 ∧ fderiv ℝ (fderiv ℝ g) x₀ = 0 := by
  obtain ⟨B, hB, hBt⟩ := (ht.union (finite_singleton x₀).isSeparable).exists_bilinear_sub_pos
  set q : E → ℝ := fun x ↦ B (x - x₀) (x - x₀) with hq
  have hqc : ContDiff ℝ ∞ q := by
    have hsub : ContDiff ℝ ∞ fun x : E ↦ x - x₀ := contDiff_id.sub contDiff_const
    exact (B.contDiff.comp hsub).clm_apply hsub
  have hq0 : q x₀ = 0 := by simp [hq]
  have hdq : Differentiable ℝ q := hqc.differentiable (by simp)
  have hq' : fderiv ℝ q x₀ = 0 :=
    IsLocalMin.fderiv_eq_zero (.of_forall fun x ↦ hq0.trans_le (hB _))
  refine ⟨fun x ↦ q x * q x, hqc.mul hqc, fun x hx hne ↦ ?_, ?_, ?_, ?_⟩
  · exact mul_self_pos.2 (hBt x (.inl hx) x₀ (.inr rfl) hne).ne'
  · simp [hq0]
  · simp [fderiv_fun_mul (hdq x₀) (hdq x₀), hq0]
  · have hq₂ : ContDiffAt ℝ 2 q x₀ := hqc.contDiffAt.of_le (by simp)
    ext v w
    simp [fderiv_fderiv_fun_mul_apply hq₂ hq₂, hq0, hq']

/-- Assume `E` admits smooth bump functions, `K` is locally compact, `x₀ ∈ K` and `φ` is smooth.
If `v - φ` has a local maximum relative to `K` at `x₀`, then there is a smooth function `ψ` with
the value of `v` and the first two derivatives of `φ` at `x₀` that is greater than `v` on a compact
subset `t` of `K`, except at `x₀`, and is at least a given number `C` on the rest of `K`. -/
theorem IsLocalMaxOn.exists_contDiff_strictContact
    [HasContDiffBump E] [WeaklyLocallyCompactSpace K] {v φ : E → ℝ}
    {x₀ : E} (hmax : IsLocalMaxOn (fun x ↦ v x - φ x) K x₀) (hx₀ : x₀ ∈ K)
    (hφ : ContDiff ℝ ∞ φ) (C : ℝ) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ψ x₀ = v x₀ ∧ fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ ∧
      fderiv ℝ (fderiv ℝ ψ) x₀ = fderiv ℝ (fderiv ℝ φ) x₀ ∧
      ∃ t ⊆ K, IsCompact t ∧ (∀ x ∈ K \ t, C ≤ ψ x) ∧
        ∀ x ∈ t, x ≠ x₀ → v x < ψ x := by
  -- A compact neighborhood of `x₀` in `K` on which `x₀` maximizes `v - φ`.
  obtain ⟨s, hs, hsx⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : K)
  have hs' : Subtype.val '' s ∈ 𝓝[K] x₀ := by
    rw [← map_nhds_subtypeVal ⟨x₀, hx₀⟩]
    exact image_mem_map hsx
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (inter_mem hs' hmax)
  let χ := ballBump x₀ hr
  have hχ : χ.rOut = r / 2 := ballBump_rOut x₀ hr
  set t : Set E := Subtype.val '' s ∩ closedBall x₀ (r / 2)
  have hts : t ⊆ K := inter_subset_left.trans (Subtype.coe_image_subset K s)
  have htc : IsCompact t := (hs.image continuous_subtypeVal).inter_right isClosed_closedBall
  have hmem {x : E} (hx : x ∈ K) (hxr : dist x x₀ ≤ r / 2) :
      x ∈ t ∧ v x - φ x ≤ v x₀ - φ x₀ := by
    have h := hball ⟨mem_ball.2 (by linarith), hx⟩
    exact ⟨⟨h.1, hxr⟩, h.2⟩
  obtain ⟨g, hgc, hgt, hgx, hg', hg''⟩ := htc.isSeparable.exists_contDiff_pos_of_ne x₀
  -- Near `x₀` take `φ + g`, shifted by a constant, and far away a large constant `M`.
  set f : E → ℝ := fun x ↦ φ x + (v x₀ - φ x₀) + g x with hf
  have hfc : ContDiff ℝ ∞ f := (hφ.add contDiff_const).add hgc
  obtain ⟨b, hb⟩ := htc.bddAbove_image hφ.continuous.continuousOn
  set M : ℝ := Max.max C (b + (v x₀ - φ x₀) + 1)
  have hnear : (fun x ↦ χ x * f x + (1 - χ x) * M) =ᶠ[𝓝 x₀] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]
  have hd : fderiv ℝ (fun x ↦ φ x + (v x₀ - φ x₀)) = fderiv ℝ φ :=
    funext fun _ ↦ fderiv_add_const _
  refine ⟨fun x ↦ χ x * f x + (1 - χ x) * M,
    (χ.contDiff.mul hfc).add ((contDiff_const.sub χ.contDiff).mul contDiff_const),
    ?_, ?_, ?_, t, hts, htc, fun x hx ↦ ?_, fun x hx hne ↦ ?_⟩
  · rw [hnear.self_of_nhds]
    simp [hf, hgx]
  · rw [hnear.fderiv_eq, hf, fderiv_fun_add ((hφ.differentiable (by simp) x₀).add_const _)
      (hgc.differentiable (by simp) x₀), hd, hg', add_zero]
  · rw [hnear.fderiv.fderiv_eq, hf, ← Pi.add_def, fderiv_fderiv_add
      (hφ.add contDiff_const |>.contDiffAt.of_le (by simp))
      (hgc.contDiffAt.of_le (by simp)), hd, hg'', add_zero]
  · have : χ x = 0 := χ.zero_of_le_dist (by
      rw [hχ]
      by_contra! h
      exact hx.2 (hmem hx.1 h.le).1)
    simp [this, M]
  · have h₁ : v x + g x ≤ f x := by linarith [(hmem (hts hx) hx.2).2]
    have h₂ : v x + 1 ≤ M := (le_max_right _ _).trans' <| by
      linarith [(hmem (hts hx) hx.2).2, hb (mem_image_of_mem φ hx)]
    have hpos : 0 < Min.min (g x) 1 := lt_min (hgt x hx hne) one_pos
    nlinarith [χ.nonneg' x, χ.le_one (x := x), min_le_left (g x) 1, min_le_right (g x) 1]
