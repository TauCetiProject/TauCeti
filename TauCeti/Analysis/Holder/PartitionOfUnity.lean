/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Leibniz
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Topology.MetricSpace.Holder

/-!
# Gluing `C^{1,β}` extensions with a partition of unity

Let `s` be a closed subset of a finite-dimensional real normed space `E`, and suppose that a
function `u` agrees on `s`, near each point of `s`, with a function that is `C¹` near that point
with `β`-Hölder derivative, `β ≤ 1`. This file proves that `u` agrees on all of `s` with a single
function `w` that is `C¹` on `E` and whose derivative is `β`-Hölder on a ball around every point
(`IsClosed.exists_contDiff_eqOn_and_holderOnWith_fderiv`). This is the local-to-global step of
extension theorems for `C^{1,β}` functions: the local extensions are glued with a smooth partition
of unity subordinate to their domains, and the derivative of each product `ρᵢ gᵢ` is `β`-Hölder by
the Leibniz rule (`ContinuousLinearMap.exists_holderOnWith_iteratedFDeriv_comp₂`).
-/

public section

open Set Filter Metric
open scoped Topology NNReal ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product of a smooth function `ρ` with a function `g` that is `C¹` on an open set `U` with
`β`-Hölder derivative there, `β ≤ 1`, is `C¹` on all small balls around a point `x₀ ∈ U`, with
`β`-Hölder derivative on them. -/
private theorem ContDiff.eventually_holderOnWith_fderiv_smul {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {β : ℝ≥0} (hβ : β ≤ 1) {U : Set E} (hU : IsOpen U) {x₀ : E}
    (hx₀ : x₀ ∈ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U)
    (hgH : ∃ C, HolderOnWith C β (fderiv ℝ g) U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x₀ r ⊆ U ∧
      ∃ C, HolderOnWith C β (fderiv ℝ fun x => ρ x • g x) (ball x₀ r) := by
  have hn : U ∩ ball x₀ 1 ∈ 𝓝 x₀ := inter_mem (hU.mem_nhds hx₀) (ball_mem_nhds x₀ one_pos)
  -- The derivative of `ρ` is `C¹`, hence `β`-Hölder on the compact convex closed unit ball.
  obtain ⟨Cρ, hCρ⟩ := (hρ.fderiv_right (m := 1) (by simp)).contDiffOn.exists_holderOnWith
    (convex_closedBall x₀ 1) (isCompact_closedBall x₀ 1) hβ
  obtain ⟨Cg, hCg⟩ := hgH
  obtain ⟨r, hr, hrs, -, K, hK⟩ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).exists_holderOnWith_iteratedFDeriv_comp₂ hn hβ
      (hρ.contDiffOn.of_le (by simp)) (hg.mono inter_subset_left)
      (TauCeti.holderOnWith_iteratedFDeriv_one_iff.2
        (hCρ.mono (inter_subset_right.trans ball_subset_closedBall)))
      (TauCeti.holderOnWith_iteratedFDeriv_one_iff.2 (hCg.mono inter_subset_left))
  filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
  have hsub : ball x₀ r' ⊆ ball x₀ r := ball_subset_ball hr'.2.le
  exact ⟨hsub.trans (hrs.trans inter_subset_left),
    K, (TauCeti.holderOnWith_iteratedFDeriv_one_iff.1 hK).mono hsub⟩

/-- **Gluing `C^{1,β}` extensions.** Let `s` be a closed subset of a finite-dimensional real
normed space and `β ≤ 1`. Suppose that near every point `x` of `s`, `u` agrees on `s` with a
function `g` that is `C¹` on a neighbourhood `U` of `x`, with `β`-Hölder derivative on `U`. Then
`u` agrees on `s` with a function `w` that is `C¹` on the whole space and whose derivative is
`β`-Hölder on a ball around every point. -/
theorem IsClosed.exists_contDiff_eqOn_and_holderOnWith_fderiv {s : Set E} (hs : IsClosed s)
    {u : E → F} {β : ℝ≥0} (hβ : β ≤ 1)
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ 1 g U ∧
      (∃ C, HolderOnWith C β (fderiv ℝ g) U) ∧ EqOn g u (s ∩ U)) :
    ∃ w : E → F, ContDiff ℝ 1 w ∧ EqOn w u s ∧
      ∀ x, ∃ r > 0, ∃ C, HolderOnWith C β (fderiv ℝ w) (ball x r) := by
  classical
  choose! U hU g hg hgH hgu using hloc
  -- A smooth partition of unity on `s` subordinate to the interiors of the domains `U x`.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hs
    (fun i : s => interior (U i)) (fun _ => isOpen_interior)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU x hx)⟩
  have hρs (i : s) : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.1 (ρ i).contMDiff
  set w : E → F := fun x => ∑ᶠ i : s, ρ i x • g i x
  -- Each `g i` is `C¹` near the points of the topological support of `ρ i`.
  have hgat (i : s) {x : E} (hx : x ∈ tsupport (ρ i)) : ContDiffAt ℝ 1 (g i) x :=
    (hg i i.property).contDiffAt (mem_interior_iff_mem_nhds.1 (hρ i hx))
  refine ⟨w, contDiff_iff_contDiffAt.2 fun x => ρ.contDiffAt_finsum fun i hx => hgat i hx,
    fun x hx => ?_, fun x₀ => ?_⟩
  · -- On `s`, every term with `ρ i x ≠ 0` is `ρ i x • u x`.
    have hterm (i : s) : ρ i x • g i x = ρ i x • u x := by
      by_cases hi : ρ i x = 0
      · simp [hi]
      · exact congrArg _ (hgu i i.property ⟨hx, interior_subset (hρ i (subset_tsupport _ hi))⟩)
    simp only [w, hterm, ← finsum_smul, ρ.sum_eq_one hx, one_smul]
  -- Near `x₀` only the finitely many indices of `t` contribute.
  set t := ρ.fintsupport x₀
  have ht (i : s) (hi : i ∈ t) : x₀ ∈ interior (U i) :=
    hρ i ((ρ.mem_fintsupport_iff x₀ i).1 hi)
  -- For `i ∈ t`, the product `ρ i • g i` is `C¹` with `β`-Hölder derivative near `x₀`.
  have hloc (i : s) (hi : i ∈ t) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x₀ r ⊆ interior (U i) ∧
      ∃ C, HolderOnWith C β (fderiv ℝ fun x => ρ i x • g i x) (ball x₀ r) :=
    (hρs i).eventually_holderOnWith_fderiv_smul hβ isOpen_interior (ht i hi)
      ((hg i i.property).mono interior_subset)
      ((hgH i i.property).imp fun _ hC => hC.mono interior_subset)
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff_ball.1 (ρ.eventually_fintsupport_subset x₀)
  obtain ⟨r, hrt, hr⟩ := (((eventually_all_finset t).2 hloc).and (Ioo_mem_nhdsGT hε)).exists
  choose! C hC using fun i hi => (hrt i hi).2
  -- On `ball x₀ r`, `w` is the finite sum of the products `ρ i • g i`, `i ∈ t`.
  have heq : EqOn w (fun x => ∑ i ∈ t, ρ i x • g i x) (ball x₀ r) := fun y hy =>
    finsum_eq_sum_of_support_subset _ fun i hi => (hεt y (ball_subset_ball hr.2.le hy))
      ((ρ.mem_fintsupport_iff y i).2 (subset_tsupport _ (left_ne_zero_of_smul hi)))
  refine ⟨r, hr.1, ∑ i ∈ t, C i, (HolderOnWith.sum fun i hi => hC i hi).congr fun y hy => ?_⟩
  rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq, fderiv_fun_sum]
  intro i hi
  exact ((hρs i).differentiable (by simp) y).smul (((hg i i.property).differentiableOn one_ne_zero y
    (interior_subset ((hrt i hi).1 hy))).differentiableAt
    (Filter.mem_of_superset (isOpen_interior.mem_nhds ((hrt i hi).1 hy)) interior_subset))
