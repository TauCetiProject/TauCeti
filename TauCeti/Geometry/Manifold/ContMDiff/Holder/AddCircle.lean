/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuous functions on the circle

The inverse of every extended chart of `AddCircle p` is the quotient map `ℝ → AddCircle p` on its
target (`AddCircle.extChartAt_symm_apply`). Hence a continuous function `g` on the circle whose
lift `g ∘ (↑)` is `α`-Hölder on `ℝ` is `C^{0,α}`
(`AddCircle.contMDiffHolder_of_holderWith_comp_coe`), and more generally a function whose lift is
`C^k` on `ℝ` with `α`-Hölder `k`th derivative is `C^{k,α}`
(`AddCircle.contMDiffHolder_of_contDiff_comp_coe`).
-/

public section

open Set TauCeti
open scoped Manifold NNReal

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous function on `AddCircle p` whose lift to `ℝ` is `α`-Hölder is `C^{0,α}`. -/
theorem contMDiffHolder_of_holderWith_comp_coe {g : AddCircle p → F} {C α : ℝ≥0}
    (hgc : Continuous g) (hg : HolderWith C α (g ∘ ((↑) : ℝ → AddCircle p))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) 0 α g := by
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  set T := (extChartAt 𝓘(ℝ) x).target
  have hT : IsOpen T := isOpen_extChartAt_target x
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ (mem_extChartAt_target x)
  have hrep (y : ℝ) (hy : y ∈ range 𝓘(ℝ) ∩ Metric.ball (extChartAt 𝓘(ℝ) x x) r) :
      writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, F) x g y = g y := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
      PartialEquiv.refl_coe, id_eq, extChartAt_symm_apply x (hrT hy.2)]
  refine ⟨hgc.continuousAt, r, hr, C, fun y hy ↦ ⟨hrT hy.2, by simp⟩, ?_, ?_⟩
  · rw [Nat.cast_zero, contDiffOn_zero]
    exact ((hgc.comp (AddCircle.continuous_mk' p)).continuousOn).congr fun y hy ↦ hrep y hy
  · rw [holderOnWith_iteratedFDerivWithin_zero_iff, holderOnWith_iff_dist_le]
    intro y hy w hw
    rw [hrep y hy, hrep w hw]
    exact hg.dist_le y w

/-- A function on `AddCircle p` whose lift to `ℝ` is `C^k` with `α`-Hölder `k`th derivative is
`C^{k,α}`. -/
theorem contMDiffHolder_of_contDiff_comp_coe {g : AddCircle p → F} {k : ℕ} {C α : ℝ≥0}
    (hg : ContDiff ℝ k (g ∘ ((↑) : ℝ → AddCircle p)))
    (hD : HolderWith C α (iteratedFDeriv ℝ k (g ∘ ((↑) : ℝ → AddCircle p)))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α g := by
  have hgc : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples p)).continuous_iff.2 hg.continuous
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  set T := (extChartAt 𝓘(ℝ) x).target
  have hT : IsOpen T := isOpen_extChartAt_target x
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ (mem_extChartAt_target x)
  set s := range 𝓘(ℝ) ∩ Metric.ball (extChartAt 𝓘(ℝ) x x) r
  have hs : s = Metric.ball (extChartAt 𝓘(ℝ) x x) r := by
    simp [s]
  have hrep : EqOn (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, F) x g) (g ∘ ((↑) : ℝ → AddCircle p)) s :=
    fun y hy ↦ by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
        PartialEquiv.refl_coe, id_eq, extChartAt_symm_apply x (hrT hy.2)]
  have hsopen : IsOpen s := hs ▸ Metric.isOpen_ball
  refine ⟨hgc.continuousAt, r, hr, C, fun y hy ↦ ⟨hrT hy.2, by simp⟩,
    (hg.contDiffOn.congr hrep), ?_⟩
  refine HolderOnWith.of_dist_le fun y hy w hw ↦ ?_
  rw [iteratedFDerivWithin_congr hrep hy, iteratedFDerivWithin_congr hrep hw,
    iteratedFDerivWithin_of_isOpen _ hsopen hy, iteratedFDerivWithin_of_isOpen _ hsopen hw]
  exact hD.dist_le y w

end AddCircle
