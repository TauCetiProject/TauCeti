/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.KacCounting
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# The Kac–Rice upper bound

Let `F` be a random map from a finite-dimensional real inner product space `E` to itself, `g` a
random mark on `E`, `T` a set of points, `B` a set of marks and `u` a level. Suppose that almost
surely `F` is `C¹` and `g` is continuous on the interior of `T`, and that every solution of
`F t = u` in `T` is an interior point of `T` at which the derivative of `F` is invertible and whose
mark lies off the frontier of `B`. Suppose that the law of `F t`, weighted by `|det DF(t)|` on the
event `g t ∈ B`, is bounded by a kernel: `E[1_A(F t) |det DF(t)| 1_B(g t)] ≤ ∫_A q t v dv` for all
measurable `A`. If `v ↦ ∫_T q t v dt` is upper semicontinuous at `u`, then the expected number of
solutions in `T` with mark in `B` is at most `∫_T q t u dt`.

When the joint law of `F t`, `DF(t)` and `g t` has a density, the kernel
`q t v = p_t(v) E[|det DF(t)| 1_B(g t) | F t = v]` gives the upper half of the Kac–Rice formula.
No bound on the number of solutions at levels near `u` is assumed.

## Main results

* `TauCeti.lintegral_encard_levelSet_le_of_abs_det_fderiv`: the Kac–Rice upper bound for a random
  self-map of a finite-dimensional real inner product space.
* `TauCeti.lintegral_encard_levelSet_le`: the same for random maps of `ℝⁿ`, with the determinant of
  the matrix `TauCeti.derivMatrix` of partial derivatives.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.6, (11.2.13), p. 271.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y]

section Pathwise

variable {F : E → E} {g : E → Y} {U : Set E} {B : Set Y} {u : E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Near a zero of `F - u` with invertible derivative there is no other one. -/
private theorem exists_closedBall_subset_forall_eq (hU : IsOpen U) {t : E} (ht : t ∈ U)
    (hdet : (fderiv ℝ F t).det ≠ 0) :
    ∃ r > 0, closedBall t r ⊆ U ∧ ∀ x ∈ closedBall t r, F x = u → x = t := by
  let e := (fderiv ℝ F t).toContinuousLinearEquivOfDetNeZero hdet
  have hne : ∀ᶠ x in 𝓝[≠] t, F x ≠ u :=
    (differentiableAt_of_isInvertible_fderiv ⟨e, rfl⟩).hasFDerivAt.eventually_ne
      ⟨_, e.antilipschitzWith⟩
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.1 (hne.and (hU.mem_nhds ht))
  exact ⟨r, hr, fun x hx ↦ (h hx).2, fun x hx hxu ↦ by_contra fun hxt ↦ (h hx).1 hxt hxu⟩

/-- A finite set of regular solutions is counted from below by the normalized integrals. -/
private theorem card_le_liminf_lintegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hg : ContinuousOn g U) (hreg : ∀ t ∈ U, F t = u → g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0)
    (s : Finset E) (hs : (s : Set E) ⊆ {t ∈ U | F t = u ∧ g t ∈ B}) :
    (s.card : ℝ≥0∞) ≤ liminf (fun ε ↦ ∫⁻ t in U, (volume (ball u ε))⁻¹ *
      ((ball u ε).indicator 1 (F t) * ENNReal.ofReal |(fderiv ℝ F t).det| *
        (interior B).indicator 1 (g t))) (𝓝[>] 0) := by
  choose! r hr hrU hr_eq using fun t (ht : t ∈ s) ↦
    exists_closedBall_subset_forall_eq (u := u) hU (hs ht).1 (hreg t (hs ht).1 (hs ht).2.1).2
  -- The union `K` of small balls around the points of `s` has no other solution.
  set K := ⋃ t ∈ s, closedBall t (r t)
  have hK : IsCompact K := s.finite_toSet.isCompact_biUnion fun t _ ↦ isCompact_closedBall t (r t)
  have hKU : K ⊆ U := iUnion₂_subset hrU
  have hKs (x : E) (hx : x ∈ K) (hxu : F x = u) : x ∈ s := by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    exact hr_eq t ht x hxt hxu ▸ ht
  have hsK (t : E) (ht : t ∈ s) : t ∈ interior K :=
    interior_maximal (ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun t ↦
      closedBall t (r t)) ht)) isOpen_ball (mem_ball_self (hr t ht))
  obtain ⟨hfin, hkac⟩ := integral_bump_abs_det_fderiv_eq_ncard_levelSet (B := interior B) hK
    (hF.continuousOn.mono hKU) (hF.mono (interior_subset.trans hKU)) (hg.mono hKU)
    fun t ht htu ↦ ⟨hsK t (hKs t ht htu), fun h ↦ (hreg t (hKU ht) htu).1
      (frontier_interior_subset h), (hreg t (hKU ht) htu).2⟩
  have hsub : (s : Set E) ⊆ {t ∈ K | F t = u ∧ g t ∈ interior B} := fun t ht ↦
    ⟨interior_subset (hsK t ht), (hs ht).2.1,
      (mem_interior_iff_notMem_frontier (hs ht).2.2).2 (hreg t (hs ht).1 (hs ht).2.1).1⟩
  have hcard : s.card ≤ {t ∈ K | F t = u ∧ g t ∈ interior B}.ncard := by
    rw [← ncard_coe_finset]
    exact ncard_le_ncard hsub (hfin.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hkac, self_mem_nhdsWithin] with ε hε hε0
  calc (s.card : ℝ≥0∞) ≤ ({t ∈ K | F t = u ∧ g t ∈ interior B}.ncard : ℝ≥0∞) := by
        exact_mod_cast hcard
    _ = ‖({t ∈ K | F t = u ∧ g t ∈ interior B}.ncard : ℝ)‖ₑ := by simp
    _ ≤ ∫⁻ t in K, _ := by rw [← hε]; exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in U, _ := lintegral_mono_set hKU
    _ = _ := lintegral_congr fun t ↦ by
      have hpos : 0 < volume.real (ball u ε) :=
        ENNReal.toReal_pos (measure_ball_pos volume u hε0).ne' measure_ball_lt_top.ne
      by_cases h₁ : F t ∈ ball u ε <;> by_cases h₂ : g t ∈ interior B <;>
        simp [h₁, h₂, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_inv_of_pos hpos, abs_of_pos hpos,
          ofReal_measureReal measure_ball_lt_top.ne]

/-- The number of regular solutions of `F t = u` in an open set with mark in `B` is at most the
lower limit of the normalized integrals of Kac's counting formula. -/
private theorem encard_le_liminf_lintegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hg : ContinuousOn g U)
    (hreg : ∀ t ∈ U, F t = u → g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    ({t ∈ U | F t = u ∧ g t ∈ B}.encard : ℝ≥0∞) ≤
      liminf (fun ε ↦ ∫⁻ t in U, (volume (ball u ε))⁻¹ *
        ((ball u ε).indicator 1 (F t) * ENNReal.ofReal |(fderiv ℝ F t).det| *
          (interior B).indicator 1 (g t))) (𝓝[>] 0) := by
  rcases {t ∈ U | F t = u ∧ g t ∈ B}.finite_or_infinite with hfin | hinf
  · have h := card_le_liminf_lintegral hU hF hg hreg hfin.toFinset (by simp)
    rwa [hfin.encard_eq_coe_toFinset_card]
  · rw [hinf.encard_eq, ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge c
    obtain ⟨s, hs, rfl⟩ := hinf.exists_subset_card_eq n
    exact (by exact_mod_cast hn : (c : ℝ≥0∞) ≤ s.card).trans
      (card_le_liminf_lintegral hU hF hg hreg s hs)

end Pathwise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]

/-- The integrand of Kac's counting formula is jointly measurable. -/
private theorem aemeasurable_bump_mul_abs_det_mul_indicator {F : E → Ω → E} {g : E → Ω → Y}
    {U : Set E} {B : Set Y} (hU : IsOpen U)
    (hFm : AEMeasurable (Function.uncurry F) ((volume.restrict U).prod P))
    (hgm : AEMeasurable (Function.uncurry g) ((volume.restrict U).prod P))
    (hF : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (F · ω) U) (u : E) (ε : ℝ) :
    AEMeasurable (Function.uncurry fun t ω ↦ (volume (ball u ε))⁻¹ *
      ((ball u ε).indicator 1 (F t ω) * ENNReal.ofReal |(fderiv ℝ (F · ω) t).det| *
        (interior B).indicator 1 (g t ω))) ((volume.restrict U).prod P) := by
  -- The determinant is a polynomial in the directional derivatives along an orthonormal basis.
  have hdet : AEMeasurable (fun p : E × Ω ↦ (fderiv ℝ (F · p.2) p.1).det)
      ((volume.restrict U).prod P) := by
    let b := stdOrthonormalBasis ℝ E
    have hdet_eq (A : E →L[ℝ] E) :
        A.det = (Matrix.of fun i j ↦ inner ℝ (b i) (A (b j))).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
      congr with i j
      simp [LinearMap.toMatrix_apply, b.repr_apply_apply]
    simp only [hdet_eq]
    have hcont : Continuous fun M : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ ↦
        (Matrix.of M).det :=
      (continuous_matrix fun i j ↦ by simp only [Matrix.of_apply]; fun_prop).matrix_det
    refine hcont.measurable.comp_aemeasurable (.of_eval fun i ↦ .of_eval fun j ↦ ?_)
    exact ((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_apply_prod hU hFm.aestronglyMeasurable
        (hF.mono fun ω h ↦ h.differentiableOn one_ne_zero) (b j))).aemeasurable
  exact ((((measurable_one.indicator measurableSet_ball).comp_aemeasurable hFm).mul
    (continuous_abs.measurable.comp_aemeasurable hdet).ennreal_ofReal).mul
      ((measurable_one.indicator isOpen_interior.measurableSet).comp_aemeasurable hgm)).const_mul _

/-- **The Kac–Rice upper bound** with marks. Let `F` be a random map from a finite-dimensional real
inner product space to itself and `g` a random mark, both jointly measurable on the interior of a
set `T`, where almost surely `F` is `C¹` and `g` is continuous. Suppose that almost surely every
solution of `F t = u` in `T` is an interior point of `T` whose mark lies off the frontier of `B` and
at which `det DF(t) ≠ 0`; that `E[1_A(F t) |det DF(t)| 1_B(g t)] ≤ ∫_A q t v dv` for almost every
`t` in the interior of `T` and every measurable `A`; and that `v ↦ ∫_T q t v dt` is upper
semicontinuous at `u`. Then the expected number of solutions of `F t = u` in `T` with mark in `B`
is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le_of_abs_det_fderiv {F : E → Ω → E} {g : E → Ω → Y}
    {T : Set E} {B : Set Y} (u : E)
    (hFm : AEMeasurable (Function.uncurry F) ((volume.restrict (interior T)).prod P))
    (hgm : AEMeasurable (Function.uncurry g) ((volume.restrict (interior T)).prod P))
    (hF : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (F · ω) (interior T))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (g · ω) (interior T))
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u →
      t ∈ interior T ∧ g t ω ∉ frontier B ∧ (fderiv ℝ (F · ω) t).det ≠ 0)
    (q : E → E → ℝ≥0∞)
    (hq : AEMeasurable (Function.uncurry q) ((volume.restrict (interior T)).prod volume))
    (hlaw : ∀ᵐ t ∂volume.restrict (interior T), ∀ A : Set E, MeasurableSet A →
      ∫⁻ ω, A.indicator 1 (F t ω) * ENNReal.ofReal |(fderiv ℝ (F · ω) t).det| *
        B.indicator 1 (g t ω) ∂P ≤ ∫⁻ v in A, q t v)
    (husc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  set U := interior T
  let J (ε : ℝ) (t : E) (ω : Ω) : ℝ≥0∞ := (volume (ball u ε))⁻¹ *
    ((ball u ε).indicator 1 (F t ω) * ENNReal.ofReal |(fderiv ℝ (F · ω) t).det| *
      (interior B).indicator 1 (g t ω))
  have hJ (ε : ℝ) : AEMeasurable (Function.uncurry (J ε)) ((volume.restrict U).prod P) :=
    aemeasurable_bump_mul_abs_det_mul_indicator isOpen_interior hFm hgm hF u ε
  -- Kac's formula and Fatou's lemma.
  have hfatou : ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤
      liminf (fun ε ↦ ∫⁻ ω, (∫⁻ t in U, J ε t ω) ∂P) (𝓝[>] 0) := by
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun ε ↦ (hJ ε).lintegral_prod_left)
    filter_upwards [hF, hg, hreg] with ω hFω hgω hω
    have hTU : {t ∈ T | F t ω = u ∧ g t ω ∈ B} ⊆ {t ∈ U | F t ω = u ∧ g t ω ∈ B} :=
      fun t h ↦ ⟨(hω t h.1 h.2.1).1, h.2⟩
    exact (ENat.toENNReal_mono (encard_le_encard hTU)).trans <| encard_le_liminf_lintegral
      isOpen_interior hFω hgω fun t ht htu ↦ (hω t (interior_subset ht) htu).2
  -- Tonelli's theorem and the kernel.
  have hmean {ε : ℝ} (hε : 0 < ε) : ∫⁻ ω, (∫⁻ t in U, J ε t ω) ∂P ≤
      (volume (ball u ε))⁻¹ * ∫⁻ v in ball u ε, ∫⁻ t in T, q t v := by
    have hq' : AEMeasurable (Function.uncurry q)
        ((volume.restrict U).prod (volume.restrict (ball u ε))) :=
      hq.mono_ac (Measure.AbsolutelyContinuous.rfl.prod
        Measure.restrict_le_self.absolutelyContinuous)
    calc ∫⁻ ω, (∫⁻ t in U, J ε t ω) ∂P = ∫⁻ t in U, ∫⁻ ω, J ε t ω ∂P :=
          (lintegral_lintegral_swap (hJ ε)).symm
      _ ≤ ∫⁻ t in U, (volume (ball u ε))⁻¹ * ∫⁻ v in ball u ε, q t v := by
          refine lintegral_mono_ae (hlaw.mono fun t ht ↦ ?_)
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (measure_ball_pos volume u hε).ne')]
          gcongr _ * ?_
          refine (lintegral_mono fun ω ↦ ?_).trans (ht _ measurableSet_ball)
          gcongr
          exact interior_subset
      _ = (volume (ball u ε))⁻¹ * ∫⁻ v in ball u ε, ∫⁻ t in U, q t v := by
          rw [lintegral_const_mul'' _ hq'.lintegral_prod_right, lintegral_lintegral_swap hq']
      _ ≤ _ := by
          gcongr
          exact interior_subset
  refine hfatou.trans (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (husc c hc)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  refine (hmean hε.1).trans ?_
  calc (volume (ball u ε))⁻¹ * ∫⁻ v in ball u ε, ∫⁻ t in T, q t v
      ≤ (volume (ball u ε))⁻¹ * ∫⁻ _v in ball u ε, c := by
        gcongr _ * ?_
        exact setLIntegral_mono' measurableSet_ball fun v hv ↦
          (hball v (ball_subset_ball hε.2.le hv)).le
    _ = c := by
        rw [setLIntegral_const, mul_comm, ENNReal.mul_inv_cancel_right
          (measure_ball_pos volume u hε.1).ne' measure_ball_lt_top.ne]

/-- **The Kac–Rice upper bound** on `ℝⁿ`, with marks. Let `F` be a random map from `ℝⁿ` to `ℝⁿ` and
`g` a random mark, both jointly measurable on the interior of a set `T`, where almost surely `F` is
`C¹` and `g` is continuous. Suppose that almost surely every solution of `F t = u` in `T` is an
interior point of `T` whose mark lies off the frontier of `B` and at which the matrix of partial
derivatives is nonsingular; that `E[1_A(F t) |det (∂ⱼ Fᵢ(t))| 1_B(g t)] ≤ ∫_A q t v dv` for almost
every `t` in the interior of `T` and every measurable `A`; and that `v ↦ ∫_T q t v dt` is upper
semicontinuous at `u`. Then the expected number of solutions of `F t = u` in `T` with mark in `B`
is at most `∫_T q t u dt`. -/
theorem lintegral_encard_levelSet_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Ω → Y} {T : Set (EuclideanSpace ℝ (Fin n))} {B : Set Y}
    (u : EuclideanSpace ℝ (Fin n))
    (hFm : AEMeasurable (Function.uncurry F) ((volume.restrict (interior T)).prod P))
    (hgm : AEMeasurable (Function.uncurry g) ((volume.restrict (interior T)).prod P))
    (hF : ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (F · ω) (interior T))
    (hg : ∀ᵐ ω ∂P, ContinuousOn (g · ω) (interior T))
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ T, F t ω = u → t ∈ interior T ∧ g t ω ∉ frontier B ∧
      (Matrix.of (derivMatrix (F · ω) t)).det ≠ 0)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hq : AEMeasurable (Function.uncurry q) ((volume.restrict (interior T)).prod volume))
    (hlaw : ∀ᵐ t ∂volume.restrict (interior T), ∀ A, MeasurableSet A →
      ∫⁻ ω, A.indicator 1 (F t ω) * ENNReal.ofReal |(Matrix.of (derivMatrix (F · ω) t)).det| *
        B.indicator 1 (g t ω) ∂P ≤ ∫⁻ v in A, q t v)
    (husc : UpperSemicontinuousAt (fun v ↦ ∫⁻ t in T, q t v) u) :
    ∫⁻ ω, ({t ∈ T | F t ω = u ∧ g t ω ∈ B}.encard : ℝ≥0∞) ∂P ≤ ∫⁻ t in T, q t u := by
  simp only [det_derivMatrix] at hreg hlaw
  exact lintegral_encard_levelSet_le_of_abs_det_fderiv u hFm hgm hF hg hreg q hq hlaw husc

end TauCeti
