/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Short curves near a compact set

Let `M` be a manifold with a continuous Riemannian metric, `K` a compact subset and `U` an open
neighbourhood of `K`. A `C¹` curve that starts in `K` cannot leave `U` before its length exceeds a
positive constant depending on `K` and `U` only. Conversely, if `U` lies in the source of a chart of
a manifold without boundary, a point of `K` and a nearby point are joined by a `C¹` curve inside `U`
whose length is at most a fixed multiple of the distance of the points read in the chart: the
segment in the chart, reparametrized so that it is defined and `C¹` on the whole line.

## Main results

* `TauCeti.Manifold.hasDerivAt_extChartAt_comp_continuousLinearMapAt`: the derivative of the chart
  reading of a curve is the coordinate of its velocity.
* `TauCeti.Manifold.exists_forall_mem_of_pathELength_le`: short curves from `K` stay in `U`.
* `TauCeti.Manifold.exists_forall_exists_contMDiff_pathELength_le`: nearby points are joined by
  short curves inside `U`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 2, for the comparison of Riemannian and coordinate lengths over compact sets.
-/

public section

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : ℝ → M} {p : M}

/-- The derivative of the reading of a curve in the preferred chart at `p` is the coordinate of its
velocity in the preferred trivialization of the tangent bundle at `p`. This is
`HasMFDerivAt.hasDerivAt_extChartAt_comp` with the change of coordinates expressed through the
trivialization, in which fibre norms are compared. -/
theorem hasDerivAt_extChartAt_comp_continuousLinearMapAt {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hp : γ t ∈ (chartAt H p).source) :
    HasDerivAt (extChartAt I p ∘ γ)
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) t := by
  have h := hasDerivAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) (x := p) hp) (hasMFDerivAt_curveVelocity hγ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hp]
  rw [curveVelocity_apply] at h
  -- `mvfderiv` and `mfderiv` differ by the identification of `TangentSpace 𝓘(ℝ, E) _` with `E`.
  exact h

/-- **Short curves stay near where they start.** Let `U` be an open neighbourhood of a compact
subset `K` of a manifold with a continuous Riemannian metric. There is `δ > 0` such that every `C¹`
curve on `[0, 1]` that starts in `K` and has length at most `δ` stays in `U`. -/
theorem exists_forall_mem_of_pathELength_le [RegularSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) → γ 0 ∈ K →
      pathELength I γ 0 1 ≤ ENNReal.ofReal δ → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδ, fun γ hγ h0 hL t ht ↦ hδU (mem_cthickening_of_edist_le _ (γ 0) _ _ h0 ?_)⟩
  rw [edist_comm, IsRiemannianManifold.out (I := I)]
  exact ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1).trans
    (pathELength_mono le_rfl ht.2)).trans hL

end General

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- A `C¹` curve whose reading in the preferred chart at `p` is the segment from `y` to `z` has
length at most `C * edist y z` on `[0, 1]`, if the vectors tangent to `M` at its points have norm
at most `C` times that of their coordinates. -/
private theorem pathELength_symm_comp_lineMap_le {p : M} {y z : E} {C : ℝ≥0}
    (hyz : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap y z t ∈ (chartAt E p).target)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖(trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm
        ((chartAt E p).symm (AffineMap.lineMap y z t)) v‖ ≤ C * ‖v‖)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 ((chartAt E p).symm ∘ AffineMap.lineMap y z)
      (Icc (0 : ℝ) 1)) :
    pathELength 𝓘(ℝ, E) ((chartAt E p).symm ∘ AffineMap.lineMap y z) 0 1 ≤ C * edist y z := by
  set φ := chartAt E p
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  set γ : ℝ → M := φ.symm ∘ AffineMap.lineMap y z
  have hspeed (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ ≤ C * edist y z := by
    have ht' := Ioo_subset_Icc_self ht
    have hs : γ t ∈ φ.source := φ.map_target (hyz t ht')
    have hb : γ t ∈ e.baseSet := by simpa [e] using hs
    have hread := hasDerivAt_extChartAt_comp_continuousLinearMapAt (p := p)
      (((hγ t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero) hs
    have hline : HasDerivAt (extChartAt 𝓘(ℝ, E) p ∘ γ) (z - y) t := by
      refine AffineMap.hasDerivAt_lineMap.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      simp only [γ, Function.comp_apply, mfld_simps]
      exact φ.right_inv (hyz u hu)
    have h : ‖e.symm (γ t)
          (e.continuousLinearMapAt ℝ (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)))‖ ≤
        C * ‖e.continuousLinearMapAt ℝ (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))‖ := hC t ht' _
    rw [← e.symmL_apply (R := ℝ) hb, e.symmL_continuousLinearMapAt hb, hread.unique hline] at h
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact ENNReal.coe_le_coe.2 h
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  refine (setLIntegral_mono' measurableSet_Ioo hspeed).trans ?_
  simp

/-- **Nearby points are joined by short curves.** Let `K` be compact and `U ⊇ K` an open subset of
the source of the preferred chart at `p`. There are a constant `C` and `δ > 0` such that any `x ∈ K`
and any `y` in the chart source, read at distance at most `δ`, are the endpoints of a `C¹` curve
`ℝ → U` whose length on `[0, 1]` is at most `C` times the distance of the readings. -/
theorem exists_forall_exists_contMDiff_pathELength_le [FiniteDimensional ℝ E]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {p : M} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUp : U ⊆ (chartAt E p).source) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ (chartAt E p).source,
      dist (chartAt E p x) (chartAt E p y) ≤ δ → ∃ γ : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧
        pathELength 𝓘(ℝ, E) γ 0 1 ≤ C * edist (chartAt E p x) (chartAt E p y) := by
  set φ := chartAt E p
  have hK' : IsCompact (φ '' K) :=
    hK.image_of_continuousOn (φ.continuousOn.mono (hKU.trans hUp))
  -- Points read at distance at most `r` from `K` form a compact subset of `U`.
  obtain ⟨r, hr, hsub⟩ := hK'.exists_cthickening_subset_open
    (φ.isOpen_image_of_subset_source hU hUp) (image_mono hKU)
  have hsymm {w : E} (hw : w ∈ cthickening r (φ '' K)) : w ∈ φ.target ∧ φ.symm w ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hsub hw
    exact ⟨φ.map_source (hUp hx), by rwa [φ.left_inv (hUp hx)]⟩
  have hNc : IsCompact (φ.symm '' cthickening r (φ '' K)) :=
    hK'.cthickening.image_of_continuousOn (φ.continuousOn_symm.mono fun w hw ↦ (hsymm hw).1)
  obtain ⟨C, _, hC⟩ := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)
    |>.exists_norm_symm_le_and_norm_le_of_isCompact ℝ hNc (by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hUp (hsymm hw).2)
  refine ⟨C, r, hr, fun x hx y hy hxy ↦ ?_⟩
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (φ x) (φ y) t ∈ cthickening r (φ '' K) := by
    refine mem_cthickening_of_dist_le _ (φ x) _ _ (mem_image_of_mem φ hx) ?_
    rw [dist_lineMap_left, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hxy
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (φ.symm ∘ AffineMap.lineMap (φ x) (φ y))
      (Icc (0 : ℝ) 1) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := p)).comp
      (ContinuousAffineMap.lineMap (R := ℝ) (φ x) (φ y)).contDiff.contMDiff.contMDiffOn
      fun t ht ↦ (hsymm (hseg t ht)).1
  -- Reparametrize the segment so that it is constant off `[0, 1]`.
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨(φ.symm ∘ AffineMap.lineMap (φ x) (φ y)) ∘ Real.smoothTransition,
    contMDiffOn_univ.1 (hγ.comp (Real.smoothTransition.contDiff (n := 1)).contMDiff.contMDiffOn
      fun t _ ↦ hσ t), ?_, ?_, fun t ↦ (hsymm (hseg _ (hσ t))).2, ?_⟩
  · simp [φ.left_inv (hUp (hKU hx))]
  · simp [φ.left_inv hy]
  · rw [pathELength_comp_of_monotoneOn zero_le_one (Real.smoothTransition.monotone.monotoneOn _)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableOn
      (by simpa using hγ.mdifferentiableOn one_ne_zero),
      Real.smoothTransition.zero, Real.smoothTransition.one]
    exact pathELength_symm_comp_lineMap_le (fun t ht ↦ (hsymm (hseg t ht)).1)
      (fun t ht v ↦ (hC _ (mem_image_of_mem _ (hseg t ht)) v).1) hγ

end TauCeti.Manifold
