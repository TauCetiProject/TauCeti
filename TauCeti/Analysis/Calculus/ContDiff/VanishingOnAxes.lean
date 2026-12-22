/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# `C²` maps vanishing on both axes

A map `g : E₁ × E₂ → F` that is `C²` at `0` and vanishes on both axes near `0` is bounded near
`0` by a multiple of the product of the norms of the coordinates:
`‖g (p, q)‖ ≤ C ‖p‖ ‖q‖`. For `‖q‖ ≤ ‖p‖` this is the two-point quadratic remainder bound
`ContDiffAt.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul` between `(p, q)` and `(p, 0)`, since
`g (p, 0) = 0` and the derivative of `g` at `0` vanishes on the second axis (it is the derivative of
the slice `q ↦ g (0, q)`, `TauCeti.fderiv_slice_right`, which is `0` near `0`); the other case is
symmetric.

Applied to `m x - x.1 - x.2`, this says that a `C²` map `m : E × E → E` with `m (p, 0) = p` and
`m (0, q) = q` near `0`, such as a group law written in a chart, satisfies
`‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. For the law `(p, q) ↦ φ (ψ p + ψ q)` transported by
maps `φ : G → E` and `ψ : E → G` with `ψ 0 = 0` and `φ ∘ ψ = id` near `0`, the axis conditions
hold automatically. A law that is analytic at `0` with values in a complete space is `C²` there
(`AnalyticAt.contDiffAt`, and `ContDiffAt.restrict_scalars` for a complex law).

## Main results

* `ContDiffAt.exists_norm_le_mul_norm_mul_norm`: a `C²` map vanishing on both axes near `0` is
  `O(‖p‖ ‖q‖)` near `0`.
* `ContDiffAt.exists_norm_sub_sub_le_mul_norm_mul_norm`: a `C²` map `m` with `m (p, 0) = p` and
  `m (0, q) = q` near `0` satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`.
* `ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm`: the same bound for the law
  `(p, q) ↦ φ (ψ p + ψ q)` in a chart.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  `src/Lib/Shimura/Uniformisation/LieExponential.lean` (`New.exists_lie_exponential`): the
  exponential of a compact commutative group with one chart at `0` in which the group law is
  analytic.
-/

public section

open Filter Metric Set
open scoped Topology

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `g : E₁ × E₂ → F` that is `C²` at `0` and vanishes on both axes near `0` satisfies
`‖g (p, q)‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_le_mul_norm_mul_norm {g : E₁ × E₂ → F}
    (hg : ContDiffAt ℝ 2 g 0) (h₁ : ∀ᶠ p in 𝓝 (0 : E₁), g (p, 0) = 0)
    (h₂ : ∀ᶠ q in 𝓝 (0 : E₂), g (0, q) = 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : E₁ × E₂), ‖g x‖ ≤ C * ‖x.1‖ * ‖x.2‖ := by
  set D := fderiv ℝ g 0
  -- The slice lemmas take the base point in the form `(0, 0)`.
  have hdiff : DifferentiableAt ℝ g ((0 : E₁), (0 : E₂)) := by
    rw [Prod.mk_zero_zero]
    exact hg.differentiableAt two_ne_zero
  -- The derivative at `0` vanishes on each axis, since the slices of `g` are `0` near `0`.
  have hD₁ : D.comp (.inl ℝ E₁ E₂) = 0 := by
    have h := TauCeti.fderiv_slice_left hdiff
    rw [Prod.mk_zero_zero, Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) h₁,
      fderiv_const_apply] at h
    exact h.symm
  have hD₂ : D.comp (.inr ℝ E₁ E₂) = 0 := by
    have h := TauCeti.fderiv_slice_right hdiff
    rw [Prod.mk_zero_zero, Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) h₂,
      fderiv_const_apply] at h
    exact h.symm
  obtain ⟨δ, hδ, L, hL⟩ := hg.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
  have key (a b : E₁ × E₂) (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) :
      ‖g a - g b - D (a - b)‖ ≤ L * max ‖a‖ ‖b‖ * ‖a - b‖ := by
    simpa using hL a b ha hb
  refine ⟨L, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : E₁ × E₂) hδ,
    (continuous_fst.tendsto' 0 0 rfl).eventually h₁,
    (continuous_snd.tendsto' 0 0 rfl).eventually h₂] with ⟨p, q⟩ hx hp hq
  rw [mem_closedBall_zero_iff] at hx
  rcases le_total ‖q‖ ‖p‖ with hqp | hpq
  · -- Compare `(p, q)` with `(p, 0)`.
    have h := key (p, q) (p, 0) hx (by simpa using (norm_fst_le (p, q)).trans hx)
    have hD : D (0, q) = 0 := by simpa using DFunLike.congr_fun hD₂ q
    simpa [hp, hD, Prod.norm_def, max_eq_left hqp] using h
  · -- Compare `(p, q)` with `(0, q)`.
    have h := key (p, q) (0, q) hx (by simpa using (norm_snd_le (p, q)).trans hx)
    have hD : D (p, 0) = 0 := by simpa using DFunLike.congr_fun hD₁ p
    simpa [hq, hD, Prod.norm_def, max_eq_right hpq, mul_right_comm L] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `m : E × E → E` that is `C²` at `0`, with `m (p, 0) = p` and `m (0, q) = q` near `0`,
satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_sub_sub_le_mul_norm_mul_norm {m : E × E → E}
    (hm : ContDiffAt ℝ 2 m 0) (h₁ : ∀ᶠ p in 𝓝 (0 : E), m (p, 0) = p)
    (h₂ : ∀ᶠ q in 𝓝 (0 : E), m (0, q) = q) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : E × E), ‖m x - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ :=
  ((hm.sub contDiffAt_fst).sub contDiffAt_snd).exists_norm_le_mul_norm_mul_norm
    (h₁.mono fun p hp ↦ by simp [hp]) (h₂.mono fun q hq ↦ by simp [hq])

/-- **The group law in a chart.** Let `φ : G → E` and `ψ : E → G` satisfy `ψ 0 = 0` and
`φ (ψ p) = p` near `0`. If the law `(p, q) ↦ φ (ψ p + ψ q)` is `C²` at `0`, then
`‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm {G : Type*} [AddZeroClass G]
    {φ : G → E} {ψ : E → G} (hm : ContDiffAt ℝ 2 (fun x : E × E ↦ φ (ψ x.1 + ψ x.2)) 0)
    (hψ0 : ψ 0 = 0) (hφψ : ∀ᶠ p in 𝓝 (0 : E), φ (ψ p) = p) :
    ∃ C : ℝ, ∀ᶠ x : E × E in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ :=
  hm.exists_norm_sub_sub_le_mul_norm_mul_norm (hφψ.mono fun p hp ↦ by simp [hψ0, hp])
    (hφψ.mono fun q hq ↦ by simp [hψ0, hq])
