/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
-- Private: continuity of a chart, and the limits of a monotone function, used only in proofs.
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
-- Private: the crossing estimate for a curve read in the chart.
import TauCeti.Analysis.ODE.Barrier

/-!
# Energy barriers for curves on a manifold, read in a chart

Let `z` be a continuous curve in a Hausdorff space `M` along which a function `f` does not increase,
and let `ψ` be a chart of `M` with values in a proper real inner product space, whose target
contains the closed ball of radius `r` about `x₀`. Suppose that, read in `ψ` near `x₀`, the function
`f` is `φ ∘ ψ` and the curve solves `w' = V(w)`, and that `φ` decreases at rate at least `c ‖V‖` on
the annulus `s < dist w x₀ < r`. Crossing the annulus then costs at least `c * (r - s)` of `f`
(`TauCeti.mul_sub_le_sub_of_dist_le_of_le_dist`), so a curve that comes within distance `s` of
`x₀` with less than that to spare stays in the chart, within distance `r` of `x₀`, from then on.

The preimage of the closed ball is compact, and so closed because `M` is Hausdorff, which keeps a
curve leaving the ball inside the chart until it reaches distance `r`. This is the manifold form of
the Euclidean barriers `IsIntegralCurve.dist_le_of_lt_add_mul` and
`IsIntegralCurve.dist_le_of_sub_lt_mul`.

## Main results

* `TauCeti.mem_source_and_dist_le_of_lt_add_mul`: the energy barrier for a curve on a manifold,
  read in a chart.
* `TauCeti.mem_source_and_dist_le_of_sub_lt_mul`: the energy barrier for a curve on a manifold
  joining two points, whose energy is small.
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- **An energy barrier in a chart confines a curve on a manifold.** Let `z` be a continuous curve
in `M`, along which `f` does not increase and is bounded below by `m`. Let `ψ` be a chart of `M`
whose target contains the closed ball of radius `r` about `x₀`. Suppose that while `z` is in that
ball, read in `ψ`, the function `f` is `φ ∘ ψ`, with `φ` differentiable there, and that in the open
ball `z` solves `w' = V(w)`. If `φ` decreases at rate at least `c` times `‖V‖` on the annulus
`s < dist w x₀ < r`, and `z a` is within distance `s` of `x₀` at a value below `m + c * (r - s)`,
then at every later time `z` stays in the chart, within distance `r` of `x₀`: to cross the annulus
it would have to lose at least `c * (r - s)` of `f`, more than it has to spare above `m`. -/
theorem mem_source_and_dist_le_of_lt_add_mul [T2Space M] [ProperSpace W]
    {ψ : OpenPartialHomeomorph M W} {z : ℝ → M} {f : M → ℝ} {φ : W → ℝ} {V : W → W} {x₀ : W}
    {s r c m a : ℝ} (hz : Continuous z) (hr : Metric.closedBall x₀ r ⊆ ψ.target)
    (hψz : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ < r → HasDerivAt (ψ ∘ z) (V (ψ (z σ))) σ)
    (hfφ : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ ≤ r → f (z σ) = φ (ψ (z σ)))
    (hφ : ∀ w, dist w x₀ ≤ r → DifferentiableAt ℝ φ w) (hanti : Antitone (f ∘ z)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x₀ → dist w x₀ < r → c * ‖V w‖ ≤ -fderiv ℝ φ w (V w))
    (hm : ∀ σ, m ≤ f (z σ)) (haψ : z a ∈ ψ.source) (has : dist (ψ (z a)) x₀ ≤ s)
    (hfa : f (z a) < m + c * (r - s)) {σ : ℝ} (hσ : a ≤ σ) :
    z σ ∈ ψ.source ∧ dist (ψ (z σ)) x₀ ≤ r := by
  have hsr : s < r := by by_contra! h; nlinarith [hm a]
  -- `K` is the preimage of the closed ball of radius `r`, a compact subset of the source, and `S`
  -- the preimage of the open ball, an open subset of `K`.
  set K := ψ.symm '' Metric.closedBall x₀ r
  set S := ψ.source ∩ ψ ⁻¹' Metric.ball x₀ r
  have hKc : IsClosed K :=
    ((isCompact_closedBall x₀ r).image_of_continuousOn (ψ.continuousOn_symm.mono hr)).isClosed
  have hK {w : M} (hw : w ∈ K) : w ∈ ψ.source ∧ dist (ψ w) x₀ ≤ r := by
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨ψ.map_target (hr hy), by rwa [ψ.right_inv (hr hy), ← Metric.mem_closedBall]⟩
  have hSK : S ⊆ K := fun w hw ↦ ⟨ψ w, Metric.ball_subset_closedBall hw.2, ψ.left_inv hw.1⟩
  have hSo : IsOpen S := ψ.isOpen_inter_preimage Metric.isOpen_ball
  suffices hKσ : z σ ∈ K from hK hKσ
  by_contra hσK
  -- `b` is the first time after `a` at which `z` leaves `S`.
  set A : Set ℝ := {τ ∈ Icc a σ | z τ ∉ S}
  have hAbdd : BddBelow A := ⟨a, fun τ hτ ↦ hτ.1.1⟩
  have hbA : sInf A ∈ A :=
    (isClosed_Icc.inter (hSo.isClosed_compl.preimage hz)).csInf_mem
      ⟨σ, ⟨hσ, le_rfl⟩, fun h ↦ hσK (hSK h)⟩ hAbdd
  set b := sInf A
  have hbefore : ∀ τ, a ≤ τ → τ < b → z τ ∈ S := fun τ h0 hτ ↦ by
    by_contra hh
    exact (not_le.2 hτ) (csInf_le hAbdd ⟨⟨h0, hτ.le.trans hbA.1.2⟩, hh⟩)
  have haS : z a ∈ S := ⟨haψ, Metric.mem_ball.2 (has.trans_lt hsr)⟩
  have hab : a < b := hbA.1.1.lt_of_ne fun h ↦ hbA.2 (h ▸ haS)
  -- Up to the time `b`, the curve lies in the closed set `K`.
  have hKab : ∀ τ ∈ Icc a b, z τ ∈ K := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hτb | rfl
    · exact hSK (hbefore τ hτ.1 hτb)
    · refine hKc.mem_of_tendsto
        (hz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with τ hτ
      exact hSK (hbefore τ hτ.1.le hτ.2)
  have hsrc (τ : ℝ) (hτ : τ ∈ Icc a b) := hK (hKab τ hτ)
  have hfφ' (τ : ℝ) (hτ : τ ∈ Icc a b) := hfφ τ (hsrc τ hτ).1 (hsrc τ hτ).2
  -- Read in the chart, the curve crosses the annulus between `a` and `b`, losing `c * (r - s)`
  -- of `f`.
  have hcont : ContinuousOn (ψ ∘ z) (Icc a b) :=
    ψ.continuousOn.comp hz.continuousOn fun τ hτ ↦ (hsrc τ hτ).1
  have hcross := mul_sub_le_sub_of_dist_le_of_le_dist (V := V) (f := φ) (x := x₀) hab.le hcont
    (ContinuousOn.comp (t := Metric.closedBall x₀ r)
      (fun w hw ↦ (hφ w (Metric.mem_closedBall.1 hw)).continuousAt.continuousWithinAt)
      hcont fun τ hτ ↦ Metric.mem_closedBall.2 (hsrc τ hτ).2)
    (fun τ hτ τ' hτ' h ↦ by
      simpa only [comp_apply, ← hfφ' τ hτ, ← hfφ' τ' hτ'] using hanti h)
    (fun τ hτ ↦ hψz τ (hbefore τ hτ.1.le hτ.2).1 (Metric.mem_ball.1 (hbefore τ hτ.1.le hτ.2).2))
    (fun τ hτ ↦ hφ _ (hsrc τ (Ioo_subset_Icc_self hτ)).2) hc hbar has
    (fun τ hτ ↦ Metric.mem_ball.1 (hbefore τ hτ.1 hτ.2).2)
    (not_lt.1 fun h ↦ hbA.2 ⟨(hsrc b ⟨hab.le, le_rfl⟩).1, h⟩)
  simp only [comp_apply, ← hfφ' a ⟨le_rfl, hab.le⟩, ← hfφ' b ⟨hab.le, le_rfl⟩] at hcross
  linarith [hm b]

/-- **An energy barrier in a chart confines a connecting curve on a manifold.** Let `z` be a
continuous curve in `M` from `P` to `P'`, along which `f` does not increase, with `f` continuous at
`P` and `P'`. Let `ψ` be a chart of `M` whose target contains the closed ball of radius `r` about
`x₀`. Suppose that while `z` is in that ball, read in `ψ`, the function `f` is `φ ∘ ψ`, with `φ`
differentiable there, and that in the open ball `z` solves `w' = V(w)`. If `φ` decreases at rate
at least `c` times `‖V‖` on the annulus `s < dist w x₀ < r`, if `P` lies in the chart within
distance `s` of `x₀`, and if the energy `f P - f P'` is less than `c * (r - s)`, then `z` stays in
the chart, within distance `r` of `x₀`, at all times. -/
theorem mem_source_and_dist_le_of_sub_lt_mul [T2Space M] [ProperSpace W]
    {ψ : OpenPartialHomeomorph M W} {z : ℝ → M} {f : M → ℝ} {φ : W → ℝ} {V : W → W} {x₀ : W}
    {P P' : M} {s r c : ℝ} (hz : Continuous z) (hr : Metric.closedBall x₀ r ⊆ ψ.target)
    (hψz : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ < r → HasDerivAt (ψ ∘ z) (V (ψ (z σ))) σ)
    (hfφ : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ ≤ r → f (z σ) = φ (ψ (z σ)))
    (hφ : ∀ w, dist w x₀ ≤ r → DifferentiableAt ℝ φ w) (hanti : Antitone (f ∘ z)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x₀ → dist w x₀ < r → c * ‖V w‖ ≤ -fderiv ℝ φ w (V w))
    (hfP : ContinuousAt f P) (hfP' : ContinuousAt f P') (hzP : Tendsto z atBot (𝓝 P))
    (hzP' : Tendsto z atTop (𝓝 P')) (hP : P ∈ ψ.source) (hPs : dist (ψ P) x₀ < s)
    (henergy : f P - f P' < c * (r - s)) (σ : ℝ) :
    z σ ∈ ψ.source ∧ dist (ψ (z σ)) x₀ ≤ r := by
  -- A time `a ≤ σ` at which `z` is in the chart within distance `s` of `x₀`, close to `P`.
  obtain ⟨a, ⟨has, haψ⟩, haσ⟩ := ((((((ψ.continuousAt hP).tendsto.comp hzP).dist
    tendsto_const_nhds).eventually (gt_mem_nhds hPs)).and
    (hzP.eventually (ψ.open_source.mem_nhds hP))).and (eventually_le_atBot σ)).exists
  have hfa : f (z a) ≤ f P := hanti.ge_of_tendsto (hfP.tendsto.comp hzP) a
  exact mem_source_and_dist_le_of_lt_add_mul hz hr hψz hfφ hφ hanti hc hbar
    (fun τ ↦ hanti.le_of_tendsto (hfP'.tendsto.comp hzP') τ) haψ has.le (by linarith) haσ


end TauCeti
