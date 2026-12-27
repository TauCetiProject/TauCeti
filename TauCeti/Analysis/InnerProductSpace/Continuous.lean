/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Norm convergence from inner-product and norm convergence

In a real or complex inner product space `E`, expanding `‖f a - y‖ ^ 2` via `norm_sub_sq` shows
that if `‖f a‖` tends to `‖y‖` and `RCLike.re ⟪y, f a⟫_𝕜` tends to `‖y‖ ^ 2` along a filter `l`
(in particular, if `⟪y, f a⟫_𝕜` tends to `⟪y, y⟫_𝕜`), then `f a` tends to `y` in norm. Neither
completeness nor definiteness of the seminorm on `E` is needed.

Specializing to eventual norm equality `‖f a‖ = ‖y‖` upgrades weak operator convergence to strong
operator convergence on families of isometric or unitary operators.

## Main results

* `TauCeti.tendsto_of_tendsto_re_inner_of_tendsto_norm`: norm convergence from convergence of norms
  and convergence of `RCLike.re ⟪y, f a⟫_𝕜` to `‖y‖ ^ 2`.
* `TauCeti.tendsto_of_tendsto_inner_of_tendsto_norm`: norm convergence from convergence of norms
  and inner-product convergence against the limit.
* `TauCeti.tendsto_of_tendsto_inner_of_norm_eq`: specialization to eventual norm equality.
* `TauCeti.continuous_of_continuous_inner`: a map is continuous if its Gram kernel is.
* `Bornology.IsBounded.image_inner`: the inner products of a bounded set with a fixed vector form
  a bounded set of reals.
* `Dense.eq_of_inner_right_of_span`, `Dense.eq_of_inner_left_of_span`: two vectors with the same
  inner products against a set whose span is dense are equal, refining Mathlib's
  `Dense.eq_of_inner_right` and `Dense.eq_of_inner_left`, which need the set itself to be dense.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

/-- In a real or complex seminormed inner product space, if `‖f a‖` tends to `‖y‖` and
`RCLike.re ⟪y, f a⟫_𝕜` tends to `‖y‖ ^ 2` along `l`, then `f a` tends to `y` in norm. -/
theorem tendsto_of_tendsto_re_inner_of_tendsto_norm {𝕜 E α : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {l : Filter α} {f : α → E} {y : E}
    (hnorm : Tendsto (fun a => ‖f a‖) l (𝓝 ‖y‖))
    (hinner : Tendsto (fun a => RCLike.re ⟪y, f a⟫_𝕜) l (𝓝 (‖y‖ ^ 2))) :
    Tendsto f l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun a => ‖f a - y‖ ^ 2) l (𝓝 0) := by
    have hre : Tendsto (fun a => RCLike.re ⟪f a, y⟫_𝕜) l (𝓝 (‖y‖ ^ 2)) :=
      hinner.congr fun a => by rw [← inner_conj_symm (f a) y, RCLike.conj_re]
    have hsub : Tendsto (fun a => ‖f a‖ ^ 2 - 2 * RCLike.re ⟪f a, y⟫_𝕜 + ‖y‖ ^ 2) l
        (𝓝 (‖y‖ ^ 2 - 2 * ‖y‖ ^ 2 + ‖y‖ ^ 2)) :=
      ((hnorm.pow 2).sub (hre.const_mul 2)).add tendsto_const_nhds
    have hzero : ‖y‖ ^ 2 - 2 * ‖y‖ ^ 2 + ‖y‖ ^ 2 = 0 := by ring
    rw [hzero] at hsub
    exact hsub.congr fun a => by rw [_root_.norm_sub_sq (𝕜 := 𝕜)]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun a => Real.sqrt_sq (norm_nonneg _)

/-- In a real or complex seminormed inner product space, if `‖f a‖` tends to `‖y‖` and `⟪y, f a⟫_𝕜`
tends to `⟪y, y⟫_𝕜` along `l`, then `f a` tends to `y` in norm. -/
theorem tendsto_of_tendsto_inner_of_tendsto_norm {𝕜 E α : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {l : Filter α} {f : α → E} {y : E}
    (hnorm : Tendsto (fun a => ‖f a‖) l (𝓝 ‖y‖))
    (hinner : Tendsto (fun a => ⟪y, f a⟫_𝕜) l (𝓝 ⟪y, y⟫_𝕜)) :
    Tendsto f l (𝓝 y) :=
  tendsto_of_tendsto_re_inner_of_tendsto_norm hnorm <| by
    have h1 : Tendsto (fun a => RCLike.re ⟪y, f a⟫_𝕜) l (𝓝 (RCLike.re ⟪y, y⟫_𝕜)) :=
      (RCLike.continuous_re.tendsto _).comp hinner
    rwa [inner_self_eq_norm_sq] at h1

/-- In a real or complex seminormed inner product space, if `‖f a‖ = ‖y‖` eventually along `l` and
`⟪y, f a⟫_𝕜` tends to `⟪y, y⟫_𝕜`, then `f a` tends to `y` in norm. -/
theorem tendsto_of_tendsto_inner_of_norm_eq {𝕜 E α : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {l : Filter α} {f : α → E} {y : E}
    (hnorm : ∀ᶠ a in l, ‖f a‖ = ‖y‖)
    (hinner : Tendsto (fun a => ⟪y, f a⟫_𝕜) l (𝓝 ⟪y, y⟫_𝕜)) :
    Tendsto f l (𝓝 y) :=
  tendsto_of_tendsto_inner_of_tendsto_norm ((tendsto_congr' hnorm).2 tendsto_const_nhds) hinner

/-- **A map is continuous if its Gram kernel is.** If `⟪f a, f b⟫_𝕜` is continuous as a function of
the pair `(a, b)`, then `f` is continuous. -/
theorem continuous_of_continuous_inner {𝕜 E α : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [TopologicalSpace α] {f : α → E}
    (hf : Continuous fun p : α × α ↦ ⟪f p.1, f p.2⟫_𝕜) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_of_tendsto_inner_of_tendsto_norm (𝕜 := 𝕜) ?_
    (hf.comp (Continuous.prodMk_right a)).continuousAt
  have h : Continuous fun b ↦ √(RCLike.re ⟪f b, f b⟫_𝕜) :=
    (RCLike.continuous_re.comp (hf.comp (continuous_id.prodMk continuous_id))).sqrt
  simpa only [norm_eq_sqrt_re_inner (𝕜 := 𝕜)] using h.tendsto a

end TauCeti

/-- The inner products of the points of a bounded set with a fixed vector form a bounded set of
reals. -/
theorem Bornology.IsBounded.image_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : Bornology.IsBounded K) (u : E) :
    Bornology.IsBounded ((fun x ↦ ⟪x, u⟫_ℝ) '' K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  refine isBounded_iff_forall_norm_le.2 ⟨R * ‖u‖, Set.forall_mem_image.2 fun x hx ↦ ?_⟩
  exact (norm_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg u))

/-- Two vectors with the same inner products `⟪v, x⟫_𝕜 = ⟪v, y⟫_𝕜` against every `v` in a set `S`
whose span is dense are equal. -/
theorem Dense.eq_of_inner_right_of_span {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {S : Set E} (hS : Dense (Submodule.span 𝕜 S : Set E)) {x y : E}
    (h : ∀ v ∈ S, ⟪v, x⟫_𝕜 = ⟪v, y⟫_𝕜) : x = y :=
  -- The equality of inner products extends from `S` to its span, which is dense.
  hS.eq_of_inner_right 𝕜 fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
    | smul c a _ ha => simp [inner_smul_left, ha]

/-- Two vectors with the same inner products `⟪x, v⟫_𝕜 = ⟪y, v⟫_𝕜` against every `v` in a set `S`
whose span is dense are equal. -/
theorem Dense.eq_of_inner_left_of_span {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {S : Set E} (hS : Dense (Submodule.span 𝕜 S : Set E)) {x y : E}
    (h : ∀ v ∈ S, ⟪x, v⟫_𝕜 = ⟪y, v⟫_𝕜) : x = y :=
  hS.eq_of_inner_right_of_span fun v hv ↦ by rw [← inner_conj_symm, h v hv, inner_conj_symm]
