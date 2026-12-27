/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialDichotomy
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Stable and unstable sets of three linear zeros

The local stable and unstable graphs at a zero of a vector field
(`ContinuousLinearMap.exists_localStableGraph_of_contDiffAt`,
`ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt`) need the derivative of the field at
the zero to admit an exponential dichotomy: a projection `P` commuting with it whose range decays
exponentially in forward time and whose kernel decays exponentially in backward time. This file
computes everything for three linear fields, where the answers are explicit.

* **The saddle `V (x, y) = (-x, 2 y)` on `ℝ²`** (`TauCeti.HyperbolicZeroExample.saddle`). Its
  flow is `(e^{-t} x, e^{2 t} y)`. The projection `(x, y) ↦ (x, 0)` is an exponential dichotomy
  with constant `1` and rate `1`, so the stable subspace is the axis `y = 0` and the unstable
  subspace the axis `x = 0`, both of dimension `1`. For suitable radii, the local stable and
  unstable sets of the saddle are segments of these axes. The two axes cannot be exchanged, since
  on the axis `x = 0` the forward flow `e^{2 t} y` is unbounded and on the axis `y = 0` the
  backward flow `e^{-t} x` is unbounded.
* **The contraction `V (x) = -x` on `ℝ`** (`TauCeti.HyperbolicZeroExample.contraction`). Every
  point is stable, so the stable subspace is the whole line, of dimension `1`, and the unstable
  subspace is `0`. The only backward solution that stays in any ball is the zero itself, so the
  unstable manifold is the single point `0`.
* **The zero field `V = 0` on `ℝ`**. Its flow is the identity, so every point is stationary.
  Neither the stable nor the unstable subspace contains a nonzero vector, and together they do
  not span the line. No operator `P`, constant `K` and positive rate satisfy the forward and
  backward bounds of an exponential dichotomy for `0`
  (`TauCeti.HyperbolicZeroExample.not_exists_exponential_bounds_zero`): the zero is not hyperbolic,
  and the stable-manifold theorems give it no exponential attraction.

## Main results

* `TauCeti.HyperbolicZeroExample.exp_smul_saddle_apply`: the flow of the saddle.
* `TauCeti.HyperbolicZeroExample.range_saddleProjection`,
  `TauCeti.HyperbolicZeroExample.range_id_sub_saddleProjection`: the ranges of the projection
  onto the axis `y = 0` along the axis `x = 0` and of its complement are the stable and unstable
  subspaces of the saddle.
* `TauCeti.HyperbolicZeroExample.mem_stableSubspace_saddle`,
  `TauCeti.HyperbolicZeroExample.mem_unstableSubspace_saddle`: its stable and unstable subspaces
  are the two axes, lines by `TauCeti.HyperbolicZeroExample.finrank_stableSubspace_saddle` and
  `TauCeti.HyperbolicZeroExample.finrank_unstableSubspace_saddle`.
* `TauCeti.HyperbolicZeroExample.tendsto_norm_exp_smul_saddle_apply_zero_mk`,
  `TauCeti.HyperbolicZeroExample.tendsto_norm_exp_smul_saddle_apply_mk_zero`: the axes cannot be
  exchanged.
* `TauCeti.HyperbolicZeroExample.exists_setOf_isIntegralCurveOn_Ici_saddle_eq`,
  `TauCeti.HyperbolicZeroExample.exists_setOf_isIntegralCurveOn_Iic_saddle_eq`: for suitable
  radii, the local stable and unstable sets of the saddle are segments of the axes.
* `TauCeti.HyperbolicZeroExample.stableSubspace_contraction`,
  `TauCeti.HyperbolicZeroExample.unstableSubspace_contraction`,
  `TauCeti.HyperbolicZeroExample.setOf_isIntegralCurveOn_Iic_contraction_eq`: for `V (x) = -x`
  every point is stable and the unstable manifold is `{0}`.
* `TauCeti.HyperbolicZeroExample.flow_zero_apply`,
  `TauCeti.HyperbolicZeroExample.stableSubspace_sup_unstableSubspace_zero_ne_top`,
  `TauCeti.HyperbolicZeroExample.not_exists_exponential_bounds_zero`: for `V = 0` every point is
  stationary and there is no exponential dichotomy.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Filter Metric NormedSpace Set Topology
open scoped NNReal

namespace TauCeti.HyperbolicZeroExample

/-! ### The saddle `V (x, y) = (-x, 2 y)` -/

/-- The linear **saddle** `V (x, y) = (-x, 2 y)` on `ℝ²`: its zero has one contracting direction,
of rate `1`, and one expanding direction, of rate `2`. -/
noncomputable def saddle : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.id ℝ ℝ).prodMap ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

/-- The saddle is `(x, y) ↦ (-x, 2 y)`. -/
@[simp]
theorem saddle_apply (p : ℝ × ℝ) : saddle p = (-p.1, 2 * p.2) :=
  (rfl)

/-- The flow of the saddle is `(x, y) ↦ (e^{-t} x, e^{2 t} y)`. -/
theorem exp_smul_saddle_apply (t : ℝ) (p : ℝ × ℝ) :
    exp (t • saddle) p = (Real.exp (-t) * p.1, Real.exp (2 * t) * p.2) := by
  have h₁ : exp (t • saddle) (p.1, 0) = Real.exp (-t) • (p.1, 0) := by
    simpa using ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (A := saddle) (v := (p.1, 0))
      (μ := -1) (by ext <;> simp) t
  have h₂ : exp (t • saddle) (0, p.2) = Real.exp (2 * t) • (0, p.2) :=
    ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (by ext <;> simp) t
  rw [show p = (p.1, 0) + (0, p.2) by simp, map_add, h₁, h₂]
  ext <;> simp

/-! #### The dichotomy -/

/-- The projection `(x, y) ↦ (x, 0)` onto the stable axis of the saddle, along its unstable
axis. -/
noncomputable def saddleProjection : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The projection `saddleProjection` is `(x, y) ↦ (x, 0)`. -/
@[simp]
theorem saddleProjection_apply (p : ℝ × ℝ) : saddleProjection p = (p.1, 0) :=
  (rfl)

/-- The complementary projection of `saddleProjection` is `(x, y) ↦ (0, y)`. -/
theorem sub_saddleProjection_apply (p : ℝ × ℝ) : p - saddleProjection p = (0, p.2) := by
  ext <;> simp

/-- `saddleProjection` is a projection. -/
theorem isIdempotentElem_saddleProjection : IsIdempotentElem saddleProjection :=
  ContinuousLinearMap.ext fun p ↦ by simp [mul_apply_eq_comp]

/-- `saddleProjection` commutes with the saddle, so the axes are invariant. -/
theorem commute_saddle_saddleProjection : Commute saddle saddleProjection :=
  ContinuousLinearMap.ext fun p ↦ by simp [mul_apply_eq_comp]

/-- The forward bound of the dichotomy: on the stable axis the flow is `e^{-t} x`, so it contracts
at rate `1` in forward time. The bound holds for every time `t`. -/
theorem norm_exp_smul_saddle_apply_saddleProjection_le (t : ℝ) (p : ℝ × ℝ) :
    ‖exp (t • saddle) (saddleProjection p)‖ ≤ Real.exp (-t) * ‖p‖ := by
  rw [saddleProjection_apply, exp_smul_saddle_apply, mul_zero, Prod.norm_mk, norm_zero,
    norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le p) (Real.exp_pos _).le) (by positivity)

/-- The backward bound of the dichotomy: on the unstable axis the backward flow contracts at rate
`2`, hence at rate `1`. -/
theorem norm_exp_smul_saddle_apply_sub_saddleProjection_le {t : ℝ} (ht : t ≤ 0) (p : ℝ × ℝ) :
    ‖exp (t • saddle) (p - saddleProjection p)‖ ≤ Real.exp t * ‖p‖ := by
  rw [sub_saddleProjection_apply, exp_smul_saddle_apply, mul_zero, Prod.norm_mk, norm_zero,
    norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact max_le (by positivity) (mul_le_mul (Real.exp_le_exp.2 (by linarith)) (norm_snd_le p)
    (norm_nonneg _) (Real.exp_pos _).le)

/-- The stable axis of the saddle is the range of `saddleProjection`. -/
theorem mem_range_saddleProjection {p : ℝ × ℝ} : p ∈ range saddleProjection ↔ p.2 = 0 :=
  ⟨by rintro ⟨q, rfl⟩; rw [saddleProjection_apply], fun h ↦ ⟨p, by ext <;> simp [h]⟩⟩

/-- The unstable axis of the saddle is the range of the complementary projection of
`saddleProjection`. -/
theorem mem_range_id_sub_saddleProjection {p : ℝ × ℝ} :
    p ∈ range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProjection) ↔ p.1 = 0 := by
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    sub_saddleProjection_apply, mem_range]
  exact ⟨by rintro ⟨q, rfl⟩; rfl, fun h ↦ ⟨p, by rw [← h]⟩⟩

/-! #### The stable and unstable subspaces -/

/-- The range of `saddleProjection` is the stable subspace of the saddle, by the exponential
dichotomy. -/
theorem range_saddleProjection : saddleProjection.range = saddle.stableSubspace :=
  ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds (K := 1) one_pos
    isIdempotentElem_saddleProjection commute_saddle_saddleProjection
    (fun t _ z ↦ by simpa using norm_exp_smul_saddle_apply_saddleProjection_le t z)
    (fun t ht z ↦ by simpa using norm_exp_smul_saddle_apply_sub_saddleProjection_le ht z)

/-- The range of the complementary projection of `saddleProjection` is the unstable subspace of
the saddle, by the exponential dichotomy. -/
theorem range_id_sub_saddleProjection :
    (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProjection).range = saddle.unstableSubspace :=
  ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds (K := 1) one_pos
    isIdempotentElem_saddleProjection commute_saddle_saddleProjection
    (fun t _ z ↦ by simpa using norm_exp_smul_saddle_apply_saddleProjection_le t z)
    (fun t ht z ↦ by simpa using norm_exp_smul_saddle_apply_sub_saddleProjection_le ht z)

/-- **The stable subspace of the saddle is the axis `y = 0`.** -/
theorem mem_stableSubspace_saddle {p : ℝ × ℝ} : p ∈ saddle.stableSubspace ↔ p.2 = 0 := by
  rw [← range_saddleProjection, LinearMap.mem_range]
  exact mem_range_saddleProjection

/-- **The unstable subspace of the saddle is the axis `x = 0`.** -/
theorem mem_unstableSubspace_saddle {p : ℝ × ℝ} : p ∈ saddle.unstableSubspace ↔ p.1 = 0 := by
  rw [← range_id_sub_saddleProjection, LinearMap.mem_range]
  exact mem_range_id_sub_saddleProjection

/-- The stable subspace of the saddle is the kernel of the second projection. -/
theorem stableSubspace_saddle :
    saddle.stableSubspace = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
  ext p
  rw [mem_stableSubspace_saddle, LinearMap.mem_ker, LinearMap.snd_apply]

/-- The unstable subspace of the saddle is the kernel of the first projection. -/
theorem unstableSubspace_saddle :
    saddle.unstableSubspace = LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
  ext p
  rw [mem_unstableSubspace_saddle, LinearMap.mem_ker, LinearMap.fst_apply]

/-- The stable subspace of the saddle is a line. -/
theorem finrank_stableSubspace_saddle : Module.finrank ℝ saddle.stableSubspace = 1 := by
  rw [stableSubspace_saddle, LinearMap.ker_snd, ← LinearMap.range_inl,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

/-- The unstable subspace of the saddle is a line. -/
theorem finrank_unstableSubspace_saddle : Module.finrank ℝ saddle.unstableSubspace = 1 := by
  rw [unstableSubspace_saddle, LinearMap.ker_fst, ← LinearMap.range_inr,
    LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_self]

/-- **The axis `x = 0` is not stable**: along it the forward flow `e^{2 t} y` is unbounded. -/
theorem tendsto_norm_exp_smul_saddle_apply_zero_mk {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖exp (t • saddle) (0, y)‖) atTop atTop := by
  simp only [exp_smul_saddle_apply, mul_zero, Prod.norm_mk, norm_zero, norm_mul,
    Real.norm_eq_abs, Real.abs_exp]
  refine tendsto_atTop_mono (fun t ↦ le_max_right _ _) ?_
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).atTop_mul_const
    (abs_pos.2 hy)

/-- **The axis `y = 0` is not unstable**: along it the backward flow `e^{-t} x` is unbounded. -/
theorem tendsto_norm_exp_smul_saddle_apply_mk_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖exp (t • saddle) (x, 0)‖) atBot atTop := by
  simp only [exp_smul_saddle_apply, mul_zero, Prod.norm_mk, norm_zero, norm_mul,
    Real.norm_eq_abs, Real.abs_exp]
  refine tendsto_atTop_mono (fun t ↦ le_max_left _ _) ?_
  exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const (abs_pos.2 hx)

/-! #### The local stable and unstable sets -/

/-- **The local stable set of the saddle is a segment of the axis `y = 0`.** For some radii
`r, ρ > 0`, the points `z` with `|z.1| ≤ ρ` that start a forward integral curve staying in the
closed ball of radius `r` are exactly the points of the axis `y = 0` with `|z.1| ≤ ρ`. -/
theorem exists_setOf_isIntegralCurveOn_Ici_saddle_eq :
    ∃ r > 0, ∃ ρ > 0,
      {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ saddle w) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ |z.1| ≤ ρ} =
        {z | z.2 = 0 ∧ |z.1| ≤ ρ} := by
  obtain ⟨r, hr, -, ρ, hρ, g, -, -, -, -, -, hPg, -, hset, htend⟩ :=
    saddle.exists_localStableGraph_of_contDiffAt saddleProjection (K := 1) (α := 1)
      (fun t _ z ↦ by simpa using norm_exp_smul_saddle_apply_saddleProjection_le t z)
      (fun t ht z ↦ by simpa using norm_exp_smul_saddle_apply_sub_saddleProjection_le ht z)
      one_pos isIdempotentElem_saddleProjection commute_saddle_saddleProjection le_rfl
      saddle.contDiff.contDiffAt (map_zero saddle) saddle.hasFDerivAt one_pos
  simp only [zero_add, saddleProjection_apply, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
    abs_nonneg, max_eq_left] at hset htend
  -- on the stable axis the graph map vanishes: the confined forward solution through `z + g z`
  -- is the linear flow, which tends to `0`, so `z + g z` lies on the stable axis
  have hg (z) (hz : z ∈ range saddleProjection ∩ closedBall 0 ρ) : g z = 0 := by
    have hmem : z + g z ∈ (fun z ↦ z + g z) '' (range saddleProjection ∩ closedBall 0 ρ) :=
      mem_image_of_mem _ hz
    rw [← hset] at hmem
    obtain ⟨⟨y, hy, hy0, hyr⟩, -⟩ := hmem
    have hst : y 0 ∈ saddle.stableSubspace := by
      refine ContinuousLinearMap.mem_stableSubspace.2 ((htend y hy hyr).congr' ?_)
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hy.continuousOn
        (fun s hs ↦ (hy s hs).mono (Ici_subset_Ici.2 hs)) ht
    rw [hy0, mem_stableSubspace_saddle, Prod.snd_add, mem_range_saddleProjection.1 hz.1,
      zero_add] at hst
    have h1 : (g z).1 = 0 := by simpa using congrArg Prod.fst (hPg z)
    exact Prod.ext h1 hst
  refine ⟨r, hr, ρ, hρ, hset.trans ?_⟩
  rw [image_congr fun z hz ↦ by rw [hg z hz, add_zero], image_id']
  ext z
  simp only [mem_inter_iff, mem_range_saddleProjection, mem_closedBall, dist_zero_right,
    mem_ofPred_eq]
  refine and_congr_right fun h ↦ ?_
  rw [Prod.norm_def, h, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]

/-- **The local unstable set of the saddle is a segment of the axis `x = 0`.** For some radii
`r, ρ > 0`, the points `z` with `|z.2| ≤ ρ` that end a backward integral curve staying in the
closed ball of radius `r` are exactly the points of the axis `x = 0` with `|z.2| ≤ ρ`. -/
theorem exists_setOf_isIntegralCurveOn_Iic_saddle_eq :
    ∃ r > 0, ∃ ρ > 0,
      {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ saddle w) (Iic 0) ∧
        y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ |z.2| ≤ ρ} =
        {z | z.1 = 0 ∧ |z.2| ≤ ρ} := by
  obtain ⟨r, hr, -, ρ, hρ, g, -, -, -, -, -, hPg, -, hset, htend⟩ :=
    saddle.exists_localUnstableGraph_of_contDiffAt saddleProjection (K := 1) (α := 1)
      (fun t _ z ↦ by simpa using norm_exp_smul_saddle_apply_saddleProjection_le t z)
      (fun t ht z ↦ by simpa using norm_exp_smul_saddle_apply_sub_saddleProjection_le ht z)
      one_pos isIdempotentElem_saddleProjection commute_saddle_saddleProjection le_rfl
      saddle.contDiff.contDiffAt (map_zero saddle) saddle.hasFDerivAt one_pos
  have hsub (p : ℝ × ℝ) : ‖p - saddleProjection p‖ = |p.2| := by
    rw [sub_saddleProjection_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
      Real.norm_eq_abs]
  simp only [zero_add, hsub] at hset htend
  -- on the unstable axis the graph map vanishes: the confined backward solution through
  -- `z + g z` is the linear flow, which tends to `0`, so `z + g z` lies on the unstable axis
  have hg (z) (hz : z ∈ range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProjection) ∩
      closedBall 0 ρ) : g z = 0 := by
    have hmem : z + g z ∈ (fun z ↦ z + g z) ''
        (range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProjection) ∩ closedBall 0 ρ) :=
      mem_image_of_mem _ hz
    rw [← hset] at hmem
    obtain ⟨⟨y, hy, hy0, hyr⟩, -⟩ := hmem
    have hun : y 0 ∈ saddle.unstableSubspace := by
      refine ContinuousLinearMap.mem_unstableSubspace.2 ((htend y hy hyr).congr' ?_)
      filter_upwards [eventually_le_atBot 0] with t ht
      exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic hy.continuousOn
        (fun s hs ↦ (hy s hs).mono (Iic_subset_Iic.2 hs)) ht
    rw [hy0, mem_unstableSubspace_saddle, Prod.fst_add, mem_range_id_sub_saddleProjection.1 hz.1,
      zero_add] at hun
    have h2 : (g z).2 = 0 := by
      simpa [sub_saddleProjection_apply] using congrArg Prod.snd (hPg z)
    exact Prod.ext hun h2
  refine ⟨r, hr, ρ, hρ, hset.trans ?_⟩
  rw [image_congr fun z hz ↦ by rw [hg z hz, add_zero], image_id']
  ext z
  simp only [mem_inter_iff, mem_range_id_sub_saddleProjection, mem_closedBall, dist_zero_right,
    mem_ofPred_eq]
  refine and_congr_right fun h ↦ ?_
  rw [Prod.norm_def, h, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs]

/-! ### The contraction `V (x) = -x` -/

/-- The linear **contraction** `V (x) = -x` on `ℝ`: its zero attracts every point. -/
noncomputable def contraction : ℝ →L[ℝ] ℝ :=
  -ContinuousLinearMap.id ℝ ℝ

/-- The contraction is `x ↦ -x`. -/
@[simp]
theorem contraction_apply (x : ℝ) : contraction x = -x :=
  (rfl)

/-- The flow of the contraction is `x ↦ e^{-t} x`. -/
theorem exp_smul_contraction_apply (t x : ℝ) : exp (t • contraction) x = Real.exp (-t) * x := by
  simpa using ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul (A := contraction) (v := x)
    (μ := -1) (by simp) t

/-- **Every point is stable for the contraction.** -/
theorem stableSubspace_contraction : contraction.stableSubspace = ⊤ := by
  rw [← ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds (K := 1) one_pos
    (IsIdempotentElem.one : IsIdempotentElem (1 : ℝ →L[ℝ] ℝ)) (Commute.one_right contraction)
    (fun t _ v ↦ by simp [exp_smul_contraction_apply, Real.abs_exp])
    fun t _ v ↦ by simpa using mul_nonneg (Real.exp_pos t).le (abs_nonneg v)]
  exact LinearMap.range_id

/-- **Only the zero is unstable for the contraction.** -/
theorem unstableSubspace_contraction : contraction.unstableSubspace = ⊥ := by
  rw [← ContinuousLinearMap.range_id_sub_eq_unstableSubspace_of_exponential_bounds (K := 1)
    one_pos (IsIdempotentElem.one : IsIdempotentElem (1 : ℝ →L[ℝ] ℝ))
    (Commute.one_right contraction)
    (fun t _ v ↦ by simp [exp_smul_contraction_apply, Real.abs_exp])
    fun t _ v ↦ by simpa using mul_nonneg (Real.exp_pos t).le (abs_nonneg v)]
  simp [ContinuousLinearMap.one_def]

/-- The stable subspace of the contraction is the whole line. -/
theorem finrank_stableSubspace_contraction :
    Module.finrank ℝ contraction.stableSubspace = 1 := by
  rw [stableSubspace_contraction, finrank_top, Module.finrank_self]

/-- The unstable subspace of the contraction is zero. -/
theorem finrank_unstableSubspace_contraction :
    Module.finrank ℝ contraction.unstableSubspace = 0 := by
  rw [unstableSubspace_contraction, finrank_bot]

/-- **The unstable manifold of the contraction is the single zero**: for every radius `r ≥ 0`,
the only backward solution of `x' = -x` staying in the closed ball of radius `r` is the zero, since
the backward flow `e^{-t} x` is unbounded for `x ≠ 0`. -/
theorem setOf_isIntegralCurveOn_Iic_contraction_eq {r : ℝ} (hr : 0 ≤ r) :
    {z : ℝ | ∃ y : ℝ → ℝ, IsIntegralCurveOn y (fun _ w ↦ contraction w) (Iic 0) ∧
      y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)} = {0} := by
  ext z
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun ⟨y, hy, hy0, hyr⟩ ↦ by_contra fun hz ↦ ?_, fun hz ↦ ⟨fun _ ↦ 0, fun t _ ↦ ?_,
    hz.symm, fun _ _ ↦ by simpa using hr⟩⟩
  · -- the backward solution is `t ↦ e^{-t} z`, whose norm tends to `∞`
    have hinf : Tendsto (fun t ↦ ‖y t‖) atBot atTop := by
      refine (tendsto_congr' ?_).2 ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
        ).atTop_mul_const (norm_pos_iff.2 hz))
      filter_upwards [eventually_le_atBot 0] with t ht
      rw [ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic hy.continuousOn
        (fun s hs ↦ (hy s hs).mono (Iic_subset_Iic.2 hs)) ht, hy0, exp_smul_contraction_apply,
        norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Function.comp_apply]
    obtain ⟨t, hrt, ht⟩ := ((hinf.eventually_gt_atTop r).and (eventually_le_atBot 0)).exists
    exact (mem_closedBall_zero_iff.1 (hyr ht)).not_gt hrt
  · simpa using hasDerivWithinAt_const t (Iic 0) (0 : ℝ)

/-! ### The zero field -/

/-- **Every point is stationary for the zero field**: its flow is the identity. -/
theorem flow_zero_apply (t x : ℝ) : (0 : ℝ →L[ℝ] ℝ).flow t x = x := by
  simp

/-- No nonzero point is attracted to the zero of the zero field in forward time. -/
theorem stableSubspace_zero : (0 : ℝ →L[ℝ] ℝ).stableSubspace = ⊥ := by
  ext x
  simp [tendsto_const_nhds_iff]

/-- No nonzero point is attracted to the zero of the zero field in backward time. -/
theorem unstableSubspace_zero : (0 : ℝ →L[ℝ] ℝ).unstableSubspace = ⊥ := by
  ext x
  simp [tendsto_const_nhds_iff]

/-- The stable and unstable subspaces of the zero field do not span the line. -/
theorem stableSubspace_sup_unstableSubspace_zero_ne_top :
    (0 : ℝ →L[ℝ] ℝ).stableSubspace ⊔ (0 : ℝ →L[ℝ] ℝ).unstableSubspace ≠ ⊤ := by
  simp [stableSubspace_zero, unstableSubspace_zero]

/-- **The zero of the zero field is not hyperbolic**: no operator `P`, constant `K` and positive
rate `α` satisfy the forward and backward bounds of an exponential dichotomy for the derivative
`0`, so the stable-manifold theorems do not apply to it. -/
theorem not_exists_exponential_bounds_zero :
    ¬∃ (P : ℝ →L[ℝ] ℝ) (K α : ℝ), 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ,
        ‖exp (t • (0 : ℝ →L[ℝ] ℝ)) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ,
        ‖exp (t • (0 : ℝ →L[ℝ] ℝ)) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  rintro ⟨P, K, α, hα, hs, hu⟩
  have hinj := ContinuousLinearMap.injective_of_exponential_bounds hα (Commute.zero_left P) hs hu
  exact one_ne_zero (hinj (by simp : (0 : ℝ →L[ℝ] ℝ) 1 = (0 : ℝ →L[ℝ] ℝ) 0))

end TauCeti.HyperbolicZeroExample
