/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Holder.MaximalAtlas
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hölder condition with derivatives within the range of the model

`TauCeti.ContMDiffHolderAt` takes the derivatives of a chart representative within a relative ball
`range I ∩ ball z r`, which depends on the radius. For a map that is already `C^k` at the point,
the same condition can be stated with derivatives within the whole range of the model with corners,
which do not depend on the neighbourhood: the `k`-th derivative within `range I` is `α`-Hölder on
`K ∩ range I` for some neighbourhood `K` of the chart point
(`TauCeti.contMDiffHolderAt_iff_exists_mem_nhds`). For maps into a normed space and `α ≤ 1`, the
condition may be tested in any chart of the maximal `C^{k+1}` atlas around the point
(`TauCeti.contMDiffHolderAt_iff_exists_mem_nhds_of_mem_maximalAtlas`).

The class is also preserved by congruence of bilinear forms: if `B` is a `C^{k,α}` field of
continuous bilinear forms and `A₁`, `A₂` are `C^{k,α}` fields of continuous linear maps, then
`y ↦ B y (A₁ y ·) (A₂ y ·)` is `C^{k,α}` (`TauCeti.ContMDiffHolderAt.bilinearComp`).
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ} {α : ℝ≥0} {x : M}

/-- A map that is `C^k` at `x` is `C^{k,α}` at `x` exactly when the `k`-th derivative within
`range I` of its representative in the preferred charts is `α`-Hölder on `K ∩ range I`, for some
neighbourhood `K` of the chart point. -/
theorem contMDiffHolderAt_iff_exists_mem_nhds {f : M → N} (hf : ContMDiffAt I J k f x) :
    ContMDiffHolderAt I J k α f x ↔ ∃ K ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ k (writtenInExtChartAt I J x f) (range I))
        (K ∩ range I) := by
  constructor
  · intro h
    obtain ⟨-, r, hr, C, -, -, hH⟩ := contMDiffHolderAt_iff.1 h
    refine ⟨Metric.ball (extChartAt I x x) r, Metric.ball_mem_nhds _ hr, C, ?_⟩
    rw [inter_comm]
    exact hH.congr fun _ hy ↦ iteratedFDerivWithin_inter_open Metric.isOpen_ball hy.2
  · rintro ⟨K, hK, C, hH⟩
    obtain ⟨R, hR, hdom, hd⟩ := hf.exists_contDiffOn_chartBall (by simp)
    obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1 hK
    exact contMDiffHolderAt_of_holderOnWith_inter_ball hf.continuousAt hR hρ hdom hd <|
      (hH.mono (inter_comm K _ ▸ inter_subset_inter (inter_subset_left) hρK)).congr
        fun _ hy ↦ (iteratedFDerivWithin_inter_open Metric.isOpen_ball hy.1.2).symm

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `α ≤ 1`, a map into a normed space that is `C^k` at `x` is `C^{k,α}` at `x` exactly when,
in any chart `e` of the maximal `C^{k+1}` atlas around `x`, the `k`-th derivative within `range I`
of its representative is `α`-Hölder on `K ∩ range I`, for some neighbourhood `K` of the chart
point. -/
theorem contMDiffHolderAt_iff_exists_mem_nhds_of_mem_maximalAtlas {u : M → F} (hα : α ≤ 1)
    (hu : ContMDiffAt I 𝓘(ℝ, F) k u x) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I (k + 1 : ℕ) M) (hx : x ∈ e.source) :
    ContMDiffHolderAt I 𝓘(ℝ, F) k α u x ↔ ∃ K ∈ 𝓝 (e.extend I x), ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDerivWithin ℝ k (u ∘ (e.extend I).symm) (range I))
        (K ∩ range I) := by
  have hinv : ContMDiffAt I I k e.symm (e x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).of_le (by simp)
  have hu' : ContMDiffAt I 𝓘(ℝ, F) k (u ∘ e.symm) (e x) :=
    ContMDiffAt.comp (e x) (by simpa only [e.left_inv hx] using hu) hinv
  have hchart := contMDiffHolderAt_iff_of_mem_maximalAtlas (J := 𝓘(ℝ, F)) (f := u)
    (e' := OpenPartialHomeomorph.refl F) hα he
    (by simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := (k + 1 : ℕ)) (0 : F))
    hx (mem_univ _)
  rw [hchart, and_iff_right hu.continuousAt]
  change ContMDiffHolderAt I 𝓘(ℝ, F) k α (u ∘ e.symm) (e x) ↔ _
  rw [contMDiffHolderAt_iff_exists_mem_nhds hu']
  simp only [mfld_simps]
  rfl

/-- **Congruence of Hölder fields of bilinear forms.** If `B` is a field of continuous bilinear
forms and `A₁`, `A₂` are fields of continuous linear maps, all `C^{k,α}` at `x` with `α ≤ 1`, then
the field `y ↦ B y (A₁ y ·) (A₂ y ·)` is `C^{k,α}` at `x`. -/
theorem ContMDiffHolderAt.bilinearComp {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {B : M → F₁ →L[ℝ] F₂ →L[ℝ] F} {A₁ : M → E₁ →L[ℝ] F₁} {A₂ : M → E₂ →L[ℝ] F₂} (hα : α ≤ 1)
    (hB : ContMDiffHolderAt I 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F) k α B x)
    (hA₁ : ContMDiffHolderAt I 𝓘(ℝ, E₁ →L[ℝ] F₁) k α A₁ x)
    (hA₂ : ContMDiffHolderAt I 𝓘(ℝ, E₂ →L[ℝ] F₂) k α A₂ x) :
    ContMDiffHolderAt I 𝓘(ℝ, E₁ →L[ℝ] E₂ →L[ℝ] F) k α
      (fun y ↦ (B y).bilinearComp (A₁ y) (A₂ y)) x := by
  -- `B (A₁ ·) (A₂ ·)` is `(· ∘ A₂) ∘ B ∘ A₁`, a composite of two bilinear operations.
  have h₁ := hB.continuousLinearMap_comp₂ (G := E₁ →L[ℝ] F₁) (K := E₁ →L[ℝ] F₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₁ F₁ (F₂ →L[ℝ] F)) hα hA₁
  have h₂ := hA₂.continuousLinearMap_comp (G := (F₂ →L[ℝ] F) →L[ℝ] E₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₂ F₂ F).flip
  exact h₂.continuousLinearMap_comp₂ (G := E₁ →L[ℝ] F₂ →L[ℝ] F)
    (K := E₁ →L[ℝ] E₂ →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E₁ (F₂ →L[ℝ] F) (E₂ →L[ℝ] F)) hα h₁

end NormedSpace

end TauCeti
