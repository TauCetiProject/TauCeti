/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local right inverses of maps with a split strict derivative

Let `f : E → F` have strict derivative `f'` at `a`, and suppose that `f'` has a continuous linear
right inverse, for instance because `f'` is onto a finite-dimensional space. Then `f` has a local
right inverse near `f a` which tends to `a`
(`HasStrictFDerivAt.exists_tendsto_eventually_apply_eq`). Indeed `f` is open at `a`
(`HasStrictFDerivAt.map_nhds_eq_of_hasRightInverse`), so the distance from `a` to the fibre of `f`
over `y` tends to `0` as `y` tends to `f a`, and the right inverse chooses a point of each fibre
which almost attains this distance. Only `F` needs to be complete, unlike in the implicit function
theorem `HasStrictFDerivAt.implicitFunction`, which also needs `E` to be complete.

If `f` is moreover of class `C^n`, `n ≠ 0`, over the real or complex numbers, then the right inverse
can be chosen of class `C^n`, with value `a` at `f a`
(`ContDiffAt.exists_contDiffAt_eventually_apply_eq`): restrict `f` to the affine subspace
`a + range R`, for a right inverse `R` of the derivative at `a`, and apply the inverse function
theorem.
-/

public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map with a split strict derivative has a convergent local right inverse.** If `f` has
strict derivative `f'` at `a`, `f'` has a continuous linear right inverse and `F` is complete, then
there is a map `g` with `f (g y) = y` for all `y` near `f a` which tends to `a` as `y` tends to
`f a`. The source `E` need not be complete. -/
theorem HasStrictFDerivAt.exists_tendsto_eventually_apply_eq [CompleteSpace F] {f : E → F}
    {f' : E →L[𝕜] F} {a : E} (hf : HasStrictFDerivAt f f' a) (h : f'.HasRightInverse) :
    ∃ g : F → E, Tendsto g (𝓝 (f a)) (𝓝 a) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hmap := hf.map_nhds_eq_of_hasRightInverse h
  -- Since `f` is open at `a`, the fibres of `f` over points near `f a` come close to `a`.
  have hd : Tendsto (fun y ↦ Metric.infDist a (f ⁻¹' {y})) (𝓝 (f a)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have h1 : f '' Metric.ball a ε ∈ 𝓝 (f a) := hmap ▸ image_mem_map (Metric.ball_mem_nhds a hε)
    filter_upwards [h1] with y ⟨x, hx, hxy⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem (show x ∈ f ⁻¹' {y} from hxy)).trans_lt
      (Metric.mem_ball'.1 hx)
  -- Choose in each fibre a point which almost attains the distance to `a`.
  have hex : ∀ᶠ y in 𝓝 (f a), ∃ x, f x = y ∧
      dist x a ≤ Metric.infDist a (f ⁻¹' {y}) + dist y (f a) := by
    have h1 : Set.range f ∈ 𝓝 (f a) := hmap ▸ range_mem_map
    filter_upwards [h1] with y ⟨x, hx⟩
    rcases eq_or_ne y (f a) with rfl | hy
    · exact ⟨a, rfl, by simpa using Metric.infDist_nonneg⟩
    · obtain ⟨x', hx', hlt⟩ := (Metric.infDist_lt_iff (s := f ⁻¹' {y}) ⟨x, hx⟩).1
        (lt_add_of_pos_right (Metric.infDist a (f ⁻¹' {y})) (dist_pos.2 hy))
      exact ⟨x', hx', (dist_comm x' a).trans_le hlt.le⟩
  obtain ⟨g, hg⟩ := hex.choice
  refine ⟨g, tendsto_iff_dist_tendsto_zero.2 ?_, hg.mono fun _ hy ↦ hy.1⟩
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hg.mono fun _ hy ↦ hy.2) ?_
  simpa using hd.add (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 (f a))))

/-- **A `C^n` map with a split derivative has a `C^n` local right inverse.** If `f` is `C^n` at `a`,
`n ≠ 0`, its derivative at `a` has a continuous linear right inverse and `F` is complete, then there
is a map `g`, of class `C^n` at `f a`, with `g (f a) = a` and `f (g y) = y` for all `y` near `f a`.
The source `E` need not be complete. -/
theorem ContDiffAt.exists_contDiffAt_eventually_apply_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {f : E → F} {a : E} {n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f a) (hn : n ≠ 0)
    (h : (fderiv 𝕜 f a).HasRightInverse) :
    ∃ g : F → E, g (f a) = a ∧ ContDiffAt 𝕜 n g (f a) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  obtain ⟨R, hR⟩ := h
  -- Restrict `f` to the affine subspace `a + range R`.
  have hA : ContDiff 𝕜 n fun y ↦ a + R y := contDiff_const.add R.contDiff
  have hf' : ContDiffAt 𝕜 n f (a + R 0) := by simpa using hf
  have hφ : ContDiffAt 𝕜 n (fun y ↦ f (a + R y)) 0 := hf'.comp 0 hA.contDiffAt
  have hd : HasFDerivAt (fun y ↦ f (a + R y))
      ((ContinuousLinearEquiv.refl 𝕜 F : F ≃L[𝕜] F) : F →L[𝕜] F) 0 := by
    have h₁ : HasFDerivAt f (fderiv 𝕜 f a) (a + R 0) := by
      simpa using (hf.differentiableAt hn).hasFDerivAt
    refine (h₁.comp 0 (R.hasFDerivAt.const_add a)).congr_fderiv ?_
    ext y
    exact hR y
  have h0 : f (a + R 0) = f a := by simp
  have hinv := hφ.localInverse_apply_image hd hn
  have hsmooth := hφ.to_localInverse hd hn
  have hright := (hφ.hasStrictFDerivAt hd hn).eventually_right_inverse
  simp only [h0] at hinv hsmooth hright
  exact ⟨fun y ↦ a + R (hφ.localInverse hd hn y), by simp [hinv],
    contDiffAt_const.add (R.contDiff.contDiffAt.comp _ hsmooth), hright⟩
