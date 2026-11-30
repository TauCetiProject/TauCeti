/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The row divergence of a matrix field

For a matrix field `K : ℝⁿ → Matrix ι ι ℝ`, its row divergence is the vector field
`gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`, written with `fderiv` as
`g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)`. This file records two
facts about any field `g` given by this formula, with no differentiability assumed on `K`
(`fderiv` is `0` where `K` is not differentiable). The field `g` is measurable, since derivatives
are, and when the entries of `K` are `L`-Lipschitz on a neighbourhood of `x`, each partial
derivative is bounded by `L`, so `‖g x‖ ≤ n² L`.

## Main results

* `TauCeti.aestronglyMeasurable_of_ae_eq_sum_fderiv`: a field that agrees almost everywhere with
  the row divergence of a matrix field is almost everywhere strongly measurable.
* `TauCeti.norm_le_of_eq_sum_fderiv_of_lipschitzOnWith`: the row divergence of a matrix field
  with `L`-Lipschitz entries is bounded by `n² L`.
-/

public section

open MeasureTheory
open scoped NNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- A field that agrees almost everywhere with the row divergence of a matrix field is almost
everywhere strongly measurable: derivatives are measurable. -/
theorem aestronglyMeasurable_of_ae_eq_sum_fderiv {μ : Measure (EuclideanSpace ℝ ι)}
    (hg : ∀ᵐ x ∂μ, ∀ i,
      g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    AEStronglyMeasurable g μ := by
  have hm : Measurable fun x ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦
      ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦
        measurable_fderiv_apply_const ℝ _ _)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hg] with x hx
  ext i
  simp [hx i]

/-- The row divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ` of a matrix field whose entries are `L`-Lipschitz on a
neighbourhood `s` of `x` is bounded at `x` by `n² L`, since each partial derivative is bounded by
`L`. -/
theorem norm_le_of_eq_sum_fderiv_of_lipschitzOnWith {L : ℝ≥0} {s : Set (EuclideanSpace ℝ ι)}
    (hK : ∀ i j, LipschitzOnWith L (fun x ↦ K x i j) s) {x : EuclideanSpace ℝ ι} (hs : s ∈ 𝓝 x)
    (hg : ∀ i, g x i = ∑ j, fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)) :
    ‖g x‖ ≤ Fintype.card ι ^ 2 * L := by
  have hentry : ∀ i j, ‖fderiv ℝ (fun y ↦ K y i j) x (EuclideanSpace.single j 1)‖ ≤ L :=
    fun i j ↦ ((fderiv ℝ (fun y ↦ K y i j) x).le_opNorm _).trans <| by
      simpa using norm_fderiv_le_of_lipschitzOn ℝ hs (hK i j)
  calc ‖g x‖ ≤ ∑ i, ‖g x i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : ι, ∑ _j : ι, (L : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [hg i]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hentry i j)
    _ = Fintype.card ι ^ 2 * L := by simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]

end TauCeti
