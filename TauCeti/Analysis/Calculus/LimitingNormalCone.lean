/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Convex.NormalCone
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Regular and limiting normal cones

Let `E` be a real normed space and `C ⊆ E`. A continuous linear functional `v` is a **regular**
(Fréchet) normal to `C` at `x ∈ C` when `v (y - x) ≤ ε ‖y - x‖` for all `y ∈ C` near `x`, for every
`ε > 0` (`TauCeti.regularNormalCone`); it is a **limiting** (Mordukhovich) normal to `C` at `x ∈ C`
when it is the limit of regular normals `w n` to `C` at points `u n ∈ C` tending to `x`
(`TauCeti.limitingNormalCone`). Both cones are empty at points outside `C`.

## Main results

* `TauCeti.regularNormalCone_subset_polar`, `TauCeti.polar_subset_regularNormalCone`,
  `TauCeti.regularNormalCone_eq_polar`: the regular normal cone is the polar of the one-sided
  tangent cone `posTangentConeAt C x`; the inclusion `⊇` uses a proper (that is, finite
  dimensional) space `E`.
* `TauCeti.mem_limitingNormalCone_iff_mem_closure`: `v` is a limiting normal at `x ∈ C` exactly when
  `(x, v)` lies in the closure of the graph of the regular normal cone.
* `TauCeti.isClosed_limitingNormalCone`: the limiting normal cone is closed.
* `TauCeti.regularNormalCone_subset_limitingNormalCone`: every regular normal is a limiting normal.
* `TauCeti.regularNormalCone_eq_polar_and_isClosed_limitingNormalCone`: the three statements above
  together, in a proper space.
* `Convex.regularNormalCone_eq_normalCone`, `Convex.limitingNormalCone_eq_normalCone`: for a convex
  set both cones are the normal cone of convex analysis, `TauCeti.normalCone C x`.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Definition 6.3, p. 199, Proposition 6.5, p. 200, and
  Theorem 6.9, p. 203.
* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, Definition 1.1, p. 4.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E}
  {v : StrongDual ℝ E}

/-- The regular (Fréchet) normal cone of `C` at `x ∈ C`: the functionals `v` with
`v (y - x) ≤ ε ‖y - x‖` for all `y ∈ C` near `x`, for every `ε > 0`. It is empty when `x ∉ C`. -/
def regularNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {v | x ∈ C ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[C] x, v (y - x) ≤ ε * ‖y - x‖}

/-- The limiting (Mordukhovich) normal cone of `C` at `x ∈ C`: the limits of regular normals at
points of `C` tending to `x`. It is empty when `x ∉ C`. -/
def limitingNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {v | x ∈ C ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
    (∀ n, u n ∈ C ∧ w n ∈ regularNormalCone C (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto w atTop (𝓝 v)}

/-- The defining condition of the regular normal cone. -/
theorem mem_regularNormalCone_iff :
    v ∈ regularNormalCone C x ↔ x ∈ C ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[C] x, v (y - x) ≤ ε * ‖y - x‖ :=
  Iff.rfl

/-- The defining condition of the limiting normal cone. -/
theorem mem_limitingNormalCone_iff :
    v ∈ limitingNormalCone C x ↔ x ∈ C ∧ ∃ u : ℕ → E, ∃ w : ℕ → StrongDual ℝ E,
      (∀ n, u n ∈ C ∧ w n ∈ regularNormalCone C (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto w atTop (𝓝 v) :=
  Iff.rfl

/-- A regular normal is taken at a point of the set. -/
theorem mem_of_mem_regularNormalCone (hv : v ∈ regularNormalCone C x) : x ∈ C := hv.1

/-- A limiting normal is taken at a point of the set. -/
theorem mem_of_mem_limitingNormalCone (hv : v ∈ limitingNormalCone C x) : x ∈ C := hv.1

/-- The regular normal cone is empty at a point outside the set. -/
@[simp]
theorem regularNormalCone_of_notMem (hx : x ∉ C) : regularNormalCone C x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- The limiting normal cone is empty at a point outside the set. -/
@[simp]
theorem limitingNormalCone_of_notMem (hx : x ∉ C) : limitingNormalCone C x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-! ### Polarity with the tangent cone -/

/-- A regular normal is nonpositive on the one-sided tangent cone. -/
theorem regularNormalCone_subset_polar :
    regularNormalCone C x ⊆ {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} := by
  intro v hv w hw
  obtain ⟨α, l, hl, c, d, hd₀, hdC, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  -- `v w ≤ ε ‖w‖` for every `ε > 0`, as the limit of `v (c • d) ≤ ε ‖c • d‖`.
  have hle : ∀ ε ∈ Ioi (0 : ℝ), v w ≤ ε * ‖w‖ := by
    intro ε hε
    have hxd : Tendsto (fun n ↦ x + d n) l (𝓝[C] x) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hdC⟩
    refine le_of_tendsto_of_tendsto ((v.continuous.tendsto w).comp hcd)
      ((continuous_norm.tendsto w).comp hcd |>.const_mul ε) ?_
    filter_upwards [hxd.eventually (hv.2 ε hε)] with n hn
    simp only [add_sub_cancel_left] at hn
    simp only [Function.comp_apply, NNReal.smul_def, map_smul, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, NNReal.abs_eq]
    linarith [mul_le_mul_of_nonneg_left hn (c n).coe_nonneg]
  -- Let `ε → 0⁺`.
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (continuous_id.mul_const ‖w‖).tendsto 0)) (eventually_nhdsWithin_of_forall hle)

/-- In a proper (that is, finite dimensional) space, a functional nonpositive on the one-sided
tangent cone at a point of `C` is a regular normal there. -/
theorem polar_subset_regularNormalCone [ProperSpace E] (hx : x ∈ C) :
    {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} ⊆ regularNormalCone C x := by
  intro v hv
  refine ⟨hx, fun ε hε ↦ ?_⟩
  by_contra h
  -- A sequence `y n → x` in `C` with `ε ‖y n - x‖ < v (y n - x)`.
  have hne : (𝓝[C] x ⊓ 𝓟 {y | ε * ‖y - x‖ < v (y - x)}).NeBot := by
    rw [← frequently_iff_neBot]
    simpa only [not_eventually, not_le] using h
  obtain ⟨y, hy⟩ := exists_seq_tendsto (𝓝[C] x ⊓ 𝓟 {y | ε * ‖y - x‖ < v (y - x)})
  simp only [tendsto_inf, tendsto_principal, tendsto_nhdsWithin_iff, mem_ofPred_eq] at hy
  obtain ⟨⟨hyx, hyC⟩, hyv⟩ := hy
  -- The normalized differences `‖y n - x‖⁻¹ • (y n - x)` have a limit point `w` in the closed
  -- unit ball.
  have hcd (n : ℕ) : ‖y n - x‖₊⁻¹ • (y n - x) ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, NNReal.smul_def, norm_smul, Real.norm_eq_abs, NNReal.abs_eq,
      NNReal.coe_inv, coe_nnNorm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq hcd
  have hd₀ : Tendsto (fun n ↦ y n - x) atTop (𝓝 0) := by simpa using hyx.sub_const x
  have hwT : w ∈ posTangentConeAt C x :=
    mem_tangentConeAt_of_seq atTop (fun n ↦ ‖y (φ n) - x‖₊⁻¹) (fun n ↦ y (φ n) - x)
      (hd₀.comp hφ.tendsto_atTop) (by simpa using hφ.tendsto_atTop.eventually hyC) hw
  -- On the other hand `ε < v (‖y n - x‖⁻¹ • (y n - x))` eventually, so `ε ≤ v w`.
  have hge : ε ≤ v w := by
    refine ge_of_tendsto ((v.continuous.tendsto w).comp hw) ?_
    filter_upwards [hφ.tendsto_atTop.eventually hyv] with n hn
    have hpos : 0 < ‖y (φ n) - x‖ := by
      refine (norm_nonneg _).lt_of_ne fun h0 ↦ ?_
      rw [← h0, mul_zero, norm_eq_zero.mp h0.symm, map_zero] at hn
      exact lt_irrefl 0 hn
    simp only [Function.comp_apply, NNReal.smul_def, map_smul, smul_eq_mul, NNReal.coe_inv,
      coe_nnNorm]
    rw [le_inv_mul_iff₀ hpos, mul_comm]
    exact hn.le
  linarith [hv w hwT]

/-- In a proper (that is, finite dimensional) space, the regular normal cone at a point of `C` is
the polar of the one-sided tangent cone. -/
theorem regularNormalCone_eq_polar [ProperSpace E] (hx : x ∈ C) :
    regularNormalCone C x = {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} :=
  regularNormalCone_subset_polar.antisymm (polar_subset_regularNormalCone hx)

/-! ### The limiting normal cone -/

/-- A limiting normal at `x ∈ C` is a point `v` such that `(x, v)` lies in the closure of the graph
of the regular normal cone. -/
theorem mem_limitingNormalCone_iff_mem_closure :
    v ∈ limitingNormalCone C x ↔
      x ∈ C ∧ (x, v) ∈ closure {p : E × StrongDual ℝ E | p.2 ∈ regularNormalCone C p.1} := by
  rw [mem_limitingNormalCone_iff, mem_closure_iff_seq_limit]
  refine and_congr_right fun _ ↦ ⟨fun ⟨u, w, huw, hu, hw⟩ ↦ ⟨fun n ↦ (u n, w n),
    fun n ↦ (huw n).2, hu.prodMk_nhds hw⟩, fun ⟨p, hp, hlim⟩ ↦ ?_⟩
  exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, fun n ↦ ⟨(hp n).1, hp n⟩,
    (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩

/-- The limiting normal cone is closed. -/
theorem isClosed_limitingNormalCone : IsClosed (limitingNormalCone C x) := by
  have h : limitingNormalCone C x = {_v | x ∈ C} ∩
      (fun v ↦ (x, v)) ⁻¹' closure {p : E × StrongDual ℝ E | p.2 ∈ regularNormalCone C p.1} := by
    ext v
    exact mem_limitingNormalCone_iff_mem_closure
  rw [h]
  exact isClosed_const.inter (isClosed_closure.preimage (continuous_const.prodMk continuous_id))

/-- Every regular normal is a limiting normal. -/
theorem regularNormalCone_subset_limitingNormalCone :
    regularNormalCone C x ⊆ limitingNormalCone C x :=
  fun v hv ↦ ⟨hv.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ ⟨hv.1, hv⟩, tendsto_const_nhds,
    tendsto_const_nhds⟩

/-- In a proper (that is, finite dimensional) space, the regular normal cone at `x ∈ C` is the
polar of the one-sided tangent cone, the limiting normal cone is closed, and it contains the
regular one. -/
theorem regularNormalCone_eq_polar_and_isClosed_limitingNormalCone [ProperSpace E]
    (hx : x ∈ C) :
    regularNormalCone C x = {v | ∀ w ∈ posTangentConeAt C x, v w ≤ 0} ∧
      IsClosed (limitingNormalCone C x) ∧ regularNormalCone C x ⊆ limitingNormalCone C x :=
  ⟨regularNormalCone_eq_polar hx, isClosed_limitingNormalCone,
    regularNormalCone_subset_limitingNormalCone⟩

end TauCeti

/-! ### Convex sets -/

namespace Convex

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E}

/-- For a convex set, the regular normal cone at a point of the set is the normal cone of convex
analysis. -/
theorem regularNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    regularNormalCone C x = normalCone C x := by
  ext v
  rw [SetLike.mem_coe, mem_normalCone_iff]
  refine ⟨fun hv y hy ↦ regularNormalCone_subset_polar hv _
    (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hx hy)), fun hv ↦
    ⟨hx, fun ε hε ↦ eventually_nhdsWithin_of_forall fun y hy ↦ (hv y hy).trans (by positivity)⟩⟩

/-- For a convex set, the limiting normal cone at a point of the set is the normal cone of convex
analysis. -/
theorem limitingNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    limitingNormalCone C x = normalCone C x := by
  refine (Subset.antisymm ?_ ?_)
  · rintro v ⟨-, u, w, huw, hu, hw⟩
    rw [SetLike.mem_coe, mem_normalCone_iff]
    intro y hy
    -- `w n (y - u n) ≤ 0`, and `w n (y - u n) → v (y - x)`.
    have hlim : Tendsto (fun n ↦ w n (y - u n)) atTop (𝓝 (v (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (v, y - x)).comp
        (hw.prodMk_nhds (tendsto_const_nhds.sub hu))
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hn := (huw n).2
    rw [hC.regularNormalCone_eq_normalCone (huw n).1, SetLike.mem_coe, mem_normalCone_iff] at hn
    exact hn y hy
  · rw [← hC.regularNormalCone_eq_normalCone hx]
    exact regularNormalCone_subset_limitingNormalCone

/-- For a convex set, both the regular and the limiting normal cone at a point of the set are the
normal cone of convex analysis. -/
theorem regularNormalCone_and_limitingNormalCone_eq_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    regularNormalCone C x = normalCone C x ∧ limitingNormalCone C x = normalCone C x :=
  ⟨hC.regularNormalCone_eq_normalCone hx, hC.limitingNormalCone_eq_normalCone hx⟩

end Convex
