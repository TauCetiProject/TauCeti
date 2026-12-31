/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Parallel.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.ShortCurve

/-!
# Parallel sections along short curves

Let `∇` be a continuous connection on a real vector bundle `V → M` over a manifold, possibly with
boundary, with a continuous Riemannian metric. Along a curve of length `ℓ` that starts in a compact
subset of a chart, the coordinates of a parallel section change by at most a constant times `ℓ`
times the norm of their initial value, once `ℓ` is small. The constant does not depend on the
curve or the section.

## Main results

* `CovariantDerivative.exists_forall_isParallelAlong_norm_sectionCoord_sub_le`: the uniform bound on
  the variation of the coordinates of parallel sections along short curves.

## The argument

A short curve stays in a compact subset of the chart
(`IsCompact.exists_forall_mem_of_pathELength_le`), where the Christoffel map `Γ` and the
coordinates of tangent vectors are bounded. Integrating the transport equation `w' = -Γ(w, φ')`
bounds the variation of the coordinates `w` by `C ℓ sup ‖w‖`, and for `C ℓ ≤ 1 / 2` the supremum is
at most `2 ‖w 0‖`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for connections and parallel transport.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace CovariantDerivative

open TauCeti TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V)

section Variation

variable [IsManifold I 1 M]

/-- Integration of the parallel transport equation: if the Christoffel map is bounded by `CΓ` and
the coordinates of tangent vectors by `CT` along the curve, the coordinates `w` of a parallel
section vary by at most `CΓ CT ‖w τ‖` times the length, where `τ` maximizes `‖w‖`. -/
private theorem norm_sectionCoord_sub_le {p : M} {N : Set M} {γ : ℝ → M} {W : ∀ t, V (γ t)}
    (hW : cov.IsParallelAlong γ W 0 1) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N)
    (hNp : N ⊆ (chartAt H p).source) (hNb : N ⊆ (trivializationAt F V p).baseSet) {CT : ℝ≥0}
    {CΓ : ℝ}
    (hCT : ∀ x ∈ N, ∀ v : TangentSpace I x,
      ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v‖ ≤ CT * ‖v‖)
    (hCΓ : ∀ x ∈ N, ‖bundleChristoffelMap (e := trivializationAt F V p) (Module.finBasis ℝ F)
      (trivializationAt E (TangentSpace I) p)
      (cov.isCovariantDerivativeOn (s := (trivializationAt F V p).baseSet)) x‖ ≤ CΓ)
    {τ : ℝ} (hmax : IsMaxOn (fun t ↦ ‖sectionCoord ℝ (F := F) γ W p t‖) (Icc 0 1) τ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hfin : pathELength I γ 0 1 ≠ ⊤) :
    ‖sectionCoord ℝ (F := F) γ W p t - sectionCoord ℝ (F := F) γ W p 0‖ ≤
      (CΓ.toNNReal * CT : ℝ≥0) * ‖sectionCoord ℝ (F := F) γ W p τ‖ *
        (pathELength I γ 0 1).toReal := by
  set w := sectionCoord ℝ (F := F) γ W p
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) :=
    hW.contDiffOn_sectionCoord fun t ht ↦ hNb (hγ t ht)
  set D : ℝ≥0 := CΓ.toNNReal * CT * ‖w τ‖₊
  have hD : ‖w t - w 0‖ₑ ≤ D * pathELength I γ 0 1 := by
    refine (eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
      (hw.mono (Icc_subset_Icc_right ht.2)) ht.1).trans
        (le_trans ?_ (mul_le_mul_right (pathELength_mono le_rfl ht.2) _))
    rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hsN := hγ s (Ioo_subset_Icc_self hs1)
    have hsT : γ s ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      simpa using hNp hsN
    -- The derivative of the chart reading of the curve is the coordinate of its velocity.
    have hφ : deriv (extChartAt I p ∘ γ) s =
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv,
        TangentBundle.continuousLinearMapAt_trivializationAt (hNp hsN)]
      -- The derivative of the chart takes values in `TangentSpace 𝓘(ℝ, E) _`, which is `E`.
      exact ((hW.contMDiffOn_curve s (Ioo_subset_Icc_self hs1)).continuousWithinAt.continuousAt
        (Icc_mem_nhds hs1.1 hs1.2)).fderiv_extChartAt_comp_apply (by simpa using hNp hsN) (1 : ℝ)
    have hd := (hW.hasDerivAt_sectionCoord hs1 (hNb hsN) hsT).deriv
    rw [hφ] at hd
    rw [hd]
    refine (enorm_le_coe_mul_enorm_iff _ _ _).2 ?_
    simp only [D, coe_nnNorm, norm_neg, NNReal.coe_mul]
    calc _ ≤ CΓ.toNNReal * ‖w τ‖ * (CT * ‖mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)‖) := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
              ((hCΓ _ hsN).trans CΓ.le_coe_toNNReal) (hmax (Ioo_subset_Icc_self hs1))
              (norm_nonneg _) (NNReal.coe_nonneg _))) (hCT _ hsN _) (norm_nonneg _) (by positivity))
      _ = _ := (mul_mul_mul_comm _ _ _ _).trans (mul_assoc _ _ _).symm
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hD
  simpa [D, ENNReal.toReal_mul] using h

/-- With the bounds of `norm_sectionCoord_sub_le`, the coordinates `w` of a parallel section along a
curve whose length `ℓ` satisfies `CΓ CT ℓ ≤ 1 / 2` vary by at most `2 CΓ CT ℓ ‖w 0‖`. -/
private theorem norm_sectionCoord_one_sub_zero_le {p : M} {N : Set M} {γ : ℝ → M}
    {W : ∀ t, V (γ t)} (hW : cov.IsParallelAlong γ W 0 1) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N)
    (hNp : N ⊆ (chartAt H p).source) (hNb : N ⊆ (trivializationAt F V p).baseSet) {CT : ℝ≥0}
    {CΓ : ℝ}
    (hCT : ∀ x ∈ N, ∀ v : TangentSpace I x,
      ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v‖ ≤ CT * ‖v‖)
    (hCΓ : ∀ x ∈ N, ‖bundleChristoffelMap (e := trivializationAt F V p) (Module.finBasis ℝ F)
      (trivializationAt E (TangentSpace I) p)
      (cov.isCovariantDerivativeOn (s := (trivializationAt F V p).baseSet)) x‖ ≤ CΓ)
    (hfin : pathELength I γ 0 1 ≠ ⊤)
    (hsmall : (CΓ.toNNReal * CT : ℝ≥0) * (pathELength I γ 0 1).toReal ≤ 1 / 2) :
    ‖sectionCoord ℝ (F := F) γ W p 1 - sectionCoord ℝ (F := F) γ W p 0‖ ≤
      2 * (CΓ.toNNReal * CT : ℝ≥0) * (pathELength I γ 0 1).toReal *
        ‖sectionCoord ℝ (F := F) γ W p 0‖ := by
  set C₀ : ℝ≥0 := CΓ.toNNReal * CT
  set ℓ := (pathELength I γ 0 1).toReal
  set w := sectionCoord ℝ (F := F) γ W p
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) := hW.contDiffOn_sectionCoord fun t ht ↦ hNb (hγ t ht)
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hw.continuousOn.norm
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖w t - w 0‖ ≤ C₀ * ‖w τ‖ * ℓ :=
    norm_sectionCoord_sub_le cov hW hγ hNp hNb hCT hCΓ hmax ht hfin
  have hS : ‖w τ‖ ≤ 2 * ‖w 0‖ := by
    have h := (norm_sub_norm_le _ _).trans (hvar τ hτ)
    nlinarith [norm_nonneg (w τ)]
  calc ‖w 1 - w 0‖ ≤ C₀ * ‖w τ‖ * ℓ := hvar 1 (right_mem_Icc.2 zero_le_one)
    _ ≤ C₀ * (2 * ‖w 0‖) * ℓ := by gcongr
    _ = 2 * C₀ * ℓ * ‖w 0‖ := by ring

end Variation

/-- **Parallel sections along short curves are nearly constant in a chart.** Let `∇` be a continuous
connection on `V`, and `K ⊆ U` with `K` compact and `U` an open set on which the preferred chart and
the preferred trivialization at `p` are defined. There are `C` and `δ > 0` such that, for every
curve `γ` on `[0, 1]` of length `ℓ ≤ δ` starting in `K` and every parallel section `W` along `γ`,
the curve ends in `U`, its endpoints are read at distance at most `C ℓ`, and the coordinates of
`W 1` and `W 0` differ by at most `C ℓ` times the norm of the coordinates of `W 0`. -/
theorem exists_forall_isParallelAlong_norm_sectionCoord_sub_le [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [ContMDiffCovariantDerivative cov 0] {p : M} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUp : U ⊆ (chartAt H p).source)
    (hUb : U ⊆ (trivializationAt F V p).baseSet) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 →
      γ 0 ∈ K → pathELength I γ 0 1 ≤ ENNReal.ofReal δ →
        γ 1 ∈ U ∧
        dist (extChartAt I p (γ 1)) (extChartAt I p (γ 0)) ≤
          C * (pathELength I γ 0 1).toReal ∧
        ‖sectionCoord ℝ (F := F) γ W p 1 - sectionCoord ℝ (F := F) γ W p 0‖ ≤
          C * (pathELength I γ 0 1).toReal * ‖sectionCoord ℝ (F := F) γ W p 0‖ := by
  -- A compact neighbourhood `N` of `K` in `U`, which short curves from `K` do not leave.
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨N, hNc, hKN, hNU⟩ := exists_compact_between hK hU hKU
  obtain ⟨δ, hδ, hN⟩ := hK.exists_forall_mem_of_pathELength_le (I := I) isOpen_interior hKN
  have hNp : N ⊆ (chartAt H p).source := hNU.trans hUp
  have hNT : N ⊆ (trivializationAt E (TangentSpace I) p).baseSet := by simpa using hNp
  -- Bounds on `N` for the coordinates of tangent vectors and for the Christoffel map.
  obtain ⟨CT, hCT⟩ := (trivializationAt E (TangentSpace I) p)
    |>.exists_norm_continuousLinearMapAt_le_of_isCompact (𝕜 := ℝ) hNc hNT
  set Γ := bundleChristoffelMap (e := trivializationAt F V p) (Module.finBasis ℝ F)
    (trivializationAt E (TangentSpace I) p)
    (cov.isCovariantDerivativeOn (s := (trivializationAt F V p).baseSet))
  have hΓ : ContinuousOn Γ N :=
    (cov.continuousOn_bundleChristoffelMap _ _ _).mono (subset_inter (hNU.trans hUb) hNT)
  obtain ⟨CΓ, hCΓ⟩ := hNc.exists_bound_of_continuousOn (f := Γ) hΓ
  set C₀ : ℝ≥0 := CΓ.toNNReal * CT
  refine ⟨CT + 2 * C₀, min δ (1 / (2 * (C₀ + 1))), by positivity, fun γ W hW h0 hL ↦ ?_⟩
  have hγN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ N := interior_subset <|
    hN γ hW.contMDiffOn_curve h0 (hL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) t ht
  have hfin : pathELength I γ 0 1 ≠ ⊤ := (hL.trans_lt ENNReal.ofReal_lt_top).ne
  have hℓ := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hL.trans (ENNReal.ofReal_le_ofReal (min_le_right δ (1 / (2 * (C₀ + 1))))))
  refine ⟨hNU (hγN 1 (right_mem_Icc.2 zero_le_one)), ?_, ?_⟩
  · have h := enorm_extChartAt_sub_le_mul_pathELength p zero_le_one hW.contMDiffOn_curve
      (fun t ht ↦ hNp (hγN t ht)) (C := CT) fun t ht ↦ by
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hNp (hγN t ht))]
        exact (enorm_le_coe_mul_enorm_iff (E := E) _ _ _).2 (hCT _ (hγN t ht) _)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, ← dist_eq_norm] at h'
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    exact_mod_cast le_add_of_nonneg_right (zero_le (a := 2 * C₀))
  · refine (cov.norm_sectionCoord_one_sub_zero_le hW hγN hNp (hNU.trans hUb) hCT hCΓ hfin ?_).trans
      ?_
    · refine (mul_le_mul_of_nonneg_left hℓ C₀.coe_nonneg).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    · gcongr
      exact_mod_cast le_add_of_nonneg_left (zero_le (a := CT))

end CovariantDerivative
