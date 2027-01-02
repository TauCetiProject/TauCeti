/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Applying an operator field to `Lᵖ` functions

An operator field whose orbits obey essential bounds `‖A s x‖ ≤ C ‖x‖`, with a null set depending
on `x`, sends `Lᵖ` functions to `Lᵖ` functions as soon as its orbits are almost everywhere
strongly measurable (`MeasureTheory.MemLp.clm_apply_of_forall`); the field need not be measurable
for the operator norm.

For finite `p`, consider finite sums of `Lᵖ` functions transformed by operator fields with
a.e. strongly measurable orbits. The sums converge in `Lᵖ` under uniform essential bounds
and a.e. strong operator convergence on a common subspace carrying the inputs.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An operator field whose orbits `s ↦ A s x` are almost everywhere strongly measurable and
bounded by `C * ‖x‖` almost everywhere sends `Lᵖ` functions to `Lᵖ` functions. The exceptional
null set of the bound may depend on the vector `x`, and the field need not be measurable for the
operator norm. -/
theorem MemLp.clm_apply_of_forall {p : ℝ≥0∞} {u : S → E} (hu : MemLp u p μ)
    {A : S → E →L[𝕜] F} (hA : ∀ x, AEStronglyMeasurable (fun s ↦ A s x) μ) {C : ℝ}
    (hC : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ ≤ C * ‖x‖) :
    MemLp (fun s ↦ A s (u s)) p μ :=
  hu.of_le_mul (hu.aestronglyMeasurable.clm_apply_of_forall hA)
    (hu.aestronglyMeasurable.ae_norm_clm_apply_le_of_forall (c := fun _ ↦ C) hC)

/-- For finite `p`, finite sums of operator fields applied to `Lᵖ` functions converge in `Lᵖ`
along a countably generated filter. The approximating fields must eventually have a.e. strongly
measurable orbits and satisfy uniform essential bounds. The bounds and simultaneous a.e.
convergence need only hold on a subspace containing the input values almost everywhere. -/
theorem tendsto_eLpNorm_sum_clm_apply_sub
    {Ω ι 𝕜 E Y : Type*} [Fintype ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞}
    {d : ι → Ω → E} {A : ι → Ω → E →L[𝕜] Y}
    (hptop : p ≠ ∞) {V : Submodule 𝕜 E} {K : ι → ℝ}
    {κ : Type*} {l : Filter κ} [l.IsCountablyGenerated] {B : ι → κ → Ω → E →L[𝕜] Y}
    (hBm : ∀ i, ∀ᶠ k in l, ∀ x, AEStronglyMeasurable (fun ω ↦ B i k ω x) μ)
    (hB : ∀ i, ∀ᶠ k in l, ∀ᵐ ω ∂μ, ‖(B i k ω).comp V.subtypeL‖ ≤ |K i|)
    (hlim : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ V, Tendsto (fun k ↦ B i k ω x) l (𝓝 (A i ω x)))
    (hd : ∀ i, MemLp (d i) p μ) (hV : ∀ i, ∀ᵐ ω ∂μ, d i ω ∈ V) :
    Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ i, B i k ω (d i ω)) -
      (fun ω ↦ ∑ i, A i ω (d i ω))) p μ) l (𝓝 0) := by
  let f (k : κ) (ω : Ω) := ∑ i, B i k ω (d i ω)
  let g (ω : Ω) := ∑ i, A i ω (d i ω)
  let G (ω : Ω) := ∑ i, |K i| * ‖d i ω‖
  have hG : MemLp G p μ := memLp_finsetSum _ fun i _ ↦ (hd i).norm.const_mul _
  have hf : ∀ᶠ k in l, AEStronglyMeasurable (f k) μ := by
    filter_upwards [eventually_all.mpr hBm] with k hk
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hd i).aestronglyMeasurable.clm_apply_of_forall (A := B i k) (hk i)
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) l (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.mpr hlim, ae_all_iff.mpr hV] with ω hω hωV
    exact tendsto_finsetSum _ fun i _ ↦ hω i _ (hωV i)
  have hle : ∀ᶠ k in l, ∀ᵐ ω ∂μ, ‖f k ω‖ₑ ≤ ‖G ω‖ₑ := by
    filter_upwards [eventually_all.mpr hB] with k hk
    filter_upwards [ae_all_iff.mpr hV, ae_all_iff.mpr hk] with ω hω hBω
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self (G ω)))
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      ((B i k ω).comp V.subtypeL).le_of_opNorm_le (hBω i) ⟨_, hω i⟩
  exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hptop hf hG.eNorm hle ht

end MeasureTheory
