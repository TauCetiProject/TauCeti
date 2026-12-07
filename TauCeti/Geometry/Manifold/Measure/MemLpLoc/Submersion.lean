/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.MeasureTheory.Function.MemLpLoc.Submersion

/-!
# Local `Lᵖ` functions pull back along submersions

Let `M` and `N` be manifolds modelled on finite-dimensional real normed spaces, the model of `M`
without boundary, and let `f : M → N` be `C¹` with surjective differential at every point. If
`u : N → F` is locally `Lᵖ` (`TauCeti.MemLpLocM`), then so is `u ∘ f`
(`TauCeti.MemLpLocM.comp_of_surjective_mfderiv`); in particular local `Lᵖ` functions, and the
chart-measurable functions among them, pull back along `C¹` submersions
(`TauCeti.MemLpLocM.comp_isSubmersion`). The map `f` need not be injective, proper or surjective,
and the dimensions of `M` and `N` may differ.

Around each point, `f` reads in a chart of the maximal atlas of `M` and the preferred chart of `N`
as a surjective linear map (`ContMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv`),
which pulls back local `Lᵖ` classes (`TauCeti.MemLpLoc.comp_surjective`). Membership in a chart is
local and does not depend on the chart of the maximal atlas
(`TauCeti.memLpLoc_extend_of_forall_exists`).

Surjectivity of the differential cannot be dropped, even at a single point: `y ↦ y³` on `ℝ` is
smooth with derivative `0` at `0`, and it pulls the locally `L²` function `|y|^{-1/3}` back to
`|x|⁻¹`, which is not locally integrable.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E E' H G M N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasureSpace E']
  [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {n : ℕ∞ω} {f : M → N} {u : N → F}

/-- **Pullback of local `Lᵖ` functions.** If `f : M → N` is `C^n`, `1 ≤ n`, with surjective
differential at every point, the model of `M` being boundaryless, then `u ∘ f` is locally `Lᵖ`
whenever `u` is. -/
theorem MemLpLocM.comp_of_surjective_mfderiv (hu : MemLpLocM J p u) (hf : ContMDiff I J n f)
    (hn : 1 ≤ n) (hs : ∀ x, Surjective (mfderiv I J f x)) : MemLpLocM I p (u ∘ f) := by
  replace hf := hf.of_le hn
  refine memLpLocM_iff.2 fun x ↦ ?_
  refine memLpLoc_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x) fun y _ ↦ ?_
  obtain ⟨φ, L, hyφ, hφ, hsub, hEq⟩ :=
    hf.contMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv isOpen_univ
      (mem_univ y) le_rfl (hs y)
  refine ⟨φ, hφ, hyφ, ?_⟩
  -- In the chart `φ`, `f` reads against the preferred chart at `f y` as a linear surjection.
  let A : E →L[ℝ] E' := (ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap
  have hA : Surjective A := fun v ↦ ⟨L.symm (v, 0), by simp [A]⟩
  have hAeq : ∀ z ∈ (φ.extend I).target, extChartAt J (f y) (f ((φ.extend I).symm z)) = A z :=
    fun z hz ↦ by simpa [A] using hEq hz
  have hsrc : ∀ z ∈ (φ.extend I).target, f ((φ.extend I).symm z) ∈ (extChartAt J (f y)).source :=
    fun z hz ↦ by
      rw [extChartAt_source]
      exact hsub (φ.extend_source (I := I) ▸ (φ.extend I).map_target hz)
  have hcomp := (memLpLocM_iff.1 hu (f y)).comp_surjective (μ₀ := volume) hA
  refine (hcomp.mono_set fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · rw [mem_preimage, ← hAeq z hz]
    exact (extChartAt J (f y)).map_source (hsrc z hz)
  · simp only [comp_apply, ← hAeq z hz, (extChartAt J (f y)).left_inv (hsrc z hz)]

/-- **Pullback along a submersion.** A `C^n` submersion, `1 ≤ n`, between manifolds modelled on
finite-dimensional real normed spaces, the model of the source being boundaryless, pulls locally
`Lᵖ` functions back to locally `Lᵖ` functions. -/
theorem MemLpLocM.comp_isSubmersion (hu : MemLpLocM J p u) (hf : Manifold.IsSubmersion I J n f)
    (hn : 1 ≤ n) : MemLpLocM I p (u ∘ f) :=
  hu.comp_of_surjective_mfderiv hf.contMDiff hn
    (hf.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)))

end TauCeti
