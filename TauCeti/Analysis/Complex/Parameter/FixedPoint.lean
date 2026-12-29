/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Holomorphic dependence of fixed points on a parameter

Let `F p`, for `p` in an open subset `U` of a complex normed space, be maps that send a set `s` of a
complex Banach space into itself and contract it with one constant `K < 1`. If `(p, x) ↦ F p x` is
holomorphic on `U × s`, then the fixed points of the maps `F p` in `s` depend holomorphically on `p`
(`TauCeti.differentiableOn_of_forall_contractingWith`). The set `s` need not be open, and neither
space need be finite dimensional.

The iterates `(F p)^[n] x₀` are holomorphic in `p` and converge uniformly near each parameter, so
the limit is holomorphic by `TendstoUniformlyOn.differentiableOn`. The analogue for continuous
families is `TauCeti.continuousOn_of_forall_contractingWith`. For differentiability of any order at
a point where the family is differentiable near the fixed point see
`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le`.

## Main results

* `TauCeti.differentiableOn_of_forall_contractingWith`: holomorphic dependence of the fixed points
  of a uniformly contracting holomorphic family on the parameter. -/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- **The fixed points of a uniformly contracting holomorphic family are holomorphic in the
parameter.** Let every `F p`, for `p` in an open set `U`, map `s` to itself as a contraction with
one constant `K`, and fix the point `v p` of `s`. If `(p, x) ↦ F p x` is complex differentiable on
`U ×ˢ s`, then `v` is complex differentiable on `U`. -/
theorem differentiableOn_of_forall_contractingWith [CompleteSpace X] {U : Set V} (hU : IsOpen U)
    {s : Set X} {F : V → X → X} {v : V → X} {K : ℝ≥0} (hmaps : ∀ p ∈ U, MapsTo (F p) s s)
    (hF : ∀ p (hp : p ∈ U), ContractingWith K ((hmaps p hp).restrict _ _ _))
    (hd : DifferentiableOn ℂ (uncurry F) (U ×ˢ s)) (hv : ∀ p ∈ U, v p ∈ s ∧ IsFixedPt (F p) (v p)) :
    DifferentiableOn ℂ v U := by
  intro p₀ hp₀
  have hx₀ : v p₀ ∈ s := (hv p₀ hp₀).1
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun p ↦ (F p)^[n] (v p₀)) U := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact hd.comp (f := fun p ↦ (p, (F p)^[n] (v p₀))) (differentiableOn_id.prodMk ih)
        fun p hp ↦ ⟨hp, (hmaps p hp).iterate n hx₀⟩
  -- The iterates converge geometrically, from a first step of length `dist (v p₀) (F p (v p₀))`.
  have hdist (n : ℕ) (p : V) (hp : p ∈ U) :
      dist ((F p)^[n] (v p₀)) (v p) ≤ K ^ n * (dist (v p₀) (F p (v p₀)) / (1 - K)) := by
    have hfix : IsFixedPt ((hmaps p hp).restrict _ _ _) ⟨v p, (hv p hp).1⟩ :=
      Subtype.ext (hv p hp).2
    have h := ((hmaps p hp).lipschitzOnWith_iff_restrict.mpr
      (hF p hp).toLipschitzWith).dist_iterate_le_of_isFixedPt (hmaps p hp) hx₀ (hv p hp).1
        (hv p hp).2 n
    exact h.trans (mul_le_mul_of_nonneg_left ((hF p hp).dist_le_of_fixedPoint ⟨v p₀, hx₀⟩ hfix)
      (by positivity))
  -- Near `p₀` that length is less than `1`, so there the convergence is uniform.
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ dist (v p₀) (F p (v p₀)) < 1 := by
    have h := ((hdiff 1).continuousOn.continuousAt (hU.mem_nhds hp₀)).tendsto
    rw [iterate_one, (hv p₀ hp₀).2.eq] at h
    exact (hU.eventually_mem hp₀).and ((tendsto_const_nhds.dist h).eventually
      (gt_mem_nhds (by simp)))
  obtain ⟨W, hW₁, hW, hp₀W⟩ := _root_.eventually_nhds_iff.mp hnear
  have hK : (K : ℝ) < 1 := mod_cast (hF p₀ hp₀).1
  have hlim : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * (1 / (1 - K))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hK).mul_const (1 / (1 - K : ℝ))
  have hunif : TendstoUniformlyOn (fun n p ↦ (F p)^[n] (v p₀)) v atTop W := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn p hp
    rw [dist_comm]
    refine ((hdist n p (hW₁ p hp).1).trans ?_).trans_lt hn
    gcongr
    exact (hW₁ p hp).2.le
  exact ((hunif.differentiableOn (.of_forall fun n ↦ (hdiff n).mono fun p hp ↦ (hW₁ p hp).1)
    hW).differentiableAt (hW.mem_nhds hp₀W)).differentiableWithinAt

end TauCeti
