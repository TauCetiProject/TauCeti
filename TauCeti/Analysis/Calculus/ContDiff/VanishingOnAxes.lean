/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Maps vanishing on the axes of a product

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

A `C¹` map `g` which vanishes at the points `(p, 0)` of the first axis is, near `(p₀, 0)`, bounded
by a multiple of `‖q‖` and approximated up to a small multiple of `‖q‖` by its derivative at
`(p, 0)` in the direction `(0, q)`. The vanishing is needed only at the point `(p, 0)` below the
given point `(p, q)`.

## Main results

* `ContDiffAt.exists_norm_le_mul_norm_mul_norm`: a `C²` map vanishing on both axes near `0` is
  `O(‖p‖ ‖q‖)` near `0`.
* `ContDiffAt.exists_norm_sub_sub_le_mul_norm_mul_norm`: a `C²` map `m` with `m (p, 0) = p` and
  `m (0, q) = q` near `0` satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`.
* `ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm`: the same bound for the law
  `(p, q) ↦ φ (ψ p + ψ q)` in a chart.
* `ContDiffAt.eventually_norm_fderiv_sub_le_of_apply_zero`: the first-order estimate for a `C¹` map
  vanishing on the first axis.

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

section Real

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

end Real

section RCLike

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `C¹` map `g` of `(p, q)` is, near `(p₀, 0)` and wherever `g (p, 0) = 0`, bounded by a constant
times `‖q‖` and approximated by its partial derivative at `(p, 0)` up to `2 η ‖q‖`. -/
theorem ContDiffAt.eventually_norm_fderiv_sub_le_of_apply_zero {g : E₁ × E₂ → F} {p₀ : E₁}
    (hg : ContDiffAt 𝕜 1 g (p₀, 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : E₁ × E₂ in 𝓝 (p₀, 0), g (x.1, 0) = 0 →
      ‖fderiv 𝕜 g (x.1, 0) (0, x.2) - g x‖ ≤ 2 * η * ‖x.2‖ ∧
        ‖g x‖ ≤ (‖fderiv 𝕜 g (p₀, 0)‖ + η) * ‖x.2‖ := by
  set D := fderiv 𝕜 g (p₀, 0)
  have hbase : Tendsto (fun x : E₁ × E₂ ↦ ((x.1, 0) : E₁ × E₂)) (𝓝 (p₀, 0)) (𝓝 (p₀, 0)) :=
    (by fun_prop : Continuous fun x : E₁ × E₂ ↦ ((x.1, 0) : E₁ × E₂)).tendsto (p₀, 0)
  have hstrict := (hg.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def hη
  filter_upwards [(tendsto_id.prodMk_nhds hbase).eventually hstrict,
    hbase.eventually (hg.eventually_norm_fderiv_sub_lt hη)] with ⟨p, q⟩ hs h1 h0
  simp only [id_eq] at hs h1 h0 ⊢
  have hq : ‖((0, q) : E₁ × E₂)‖ = ‖q‖ := by simp [Prod.norm_def]
  have hgr : ‖g (p, q) - D (0, q)‖ ≤ η * ‖q‖ := by
    rw [h0, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, hq] at hs
    exact hs
  have hgp : ‖fderiv 𝕜 g (p, 0) (0, q) - D (0, q)‖ ≤ η * ‖q‖ := by
    rw [← sub_apply, ← hq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  constructor
  · have := norm_sub_le_norm_sub_add_norm_sub (fderiv 𝕜 g (p, 0) (0, q)) (D (0, q)) (g (p, q))
    rw [norm_sub_rev (D (0, q))] at this
    linarith
  · have h2 : ‖D (0, q)‖ ≤ ‖D‖ * ‖q‖ := hq ▸ ContinuousLinearMap.le_opNorm D (0, q)
    have h3 := norm_le_norm_add_norm_sub' (g (p, q)) (D (0, q))
    linarith

end RCLike
