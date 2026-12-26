/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Geometry.Lie.Tangent.Differential
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Measure.Ball.Ultrametric

/-!
# Haar measure of an analytic Lie group in an ultrametric chart

Let `𝕜` be a nontrivially normed field and `G` an analytic Lie group over `𝕜` modelled on a proper
ultrametric normed space `E`, for instance a Lie group over a nonarchimedean local field. Let `e` be
the chart of `G` at `1` and `x₀ = e 1`.

Left translations by elements near `1` are close to the identity in the chart: on small balls they
approximate a translation. Over an ultrametric space this gives an exact statement. There is
`r > 0` such that for `a` in `closedBall x₀ r` and `t ≤ r`

`e⁻¹ a • e⁻¹ (closedBall x₀ t) = e⁻¹ (closedBall a t)`

(`TauCeti.Lie.exists_smul_image_extChartAt_symm_closedBall`). So a left Haar measure of `G`, read in
the chart, gives the same measure to all closed balls of the same radius in `closedBall x₀ r`, and
is there a constant multiple of an additive Haar measure of `E`
(`TauCeti.Lie.exists_measure_image_extChartAt_symm_eq_mul`).

It follows that a continuous automorphism `φ` of `G` that is analytic at `1` multiplies left Haar
measures of `G` by the factor by which its differential at `1` multiplies additive Haar measures
(`TauCeti.Lie.mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq`). Over a local field this factor is the
normalized absolute value of a determinant; see `TauCeti.Geometry.Lie.Haar.LocalField`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3.
-/

public section

open Set Metric Filter Topology MeasureTheory Measure

open scoped Manifold ContDiff Pointwise NNReal ENNReal

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

section Translation

omit [IsUltrametricDist E] in
variable (I G) in
/-- The group law in the chart at `1` has a strict derivative at the unit. -/
private theorem hasStrictFDerivAt_mul_extChartAt :
    ∃ L : E × E →L[𝕜] E, HasStrictFDerivAt (fun p : E × E ↦ extChartAt I (1 : G)
      ((extChartAt I (1 : G)).symm p.1 * (extChartAt I (1 : G)).symm p.2)) L
        (extChartAt I (1 : G) 1, extChartAt I (1 : G) 1) := by
  set e := extChartAt I (1 : G)
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I ω e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt (extChartAt_target_mem_nhds (1 : G))
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  have hfst : ContMDiffAt 𝓘(𝕜, E × E) I ω (fun p : E × E ↦ e.symm p.1) (e 1, e 1) :=
    ContMDiffAt.comp (I' := 𝓘(𝕜, E)) (e 1, e 1) (g := e.symm) (f := Prod.fst) hsymm
      contDiffAt_fst.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(𝕜, E × E) I ω (fun p : E × E ↦ e.symm p.2) (e 1, e 1) :=
    ContMDiffAt.comp (I' := 𝓘(𝕜, E)) (e 1, e 1) (g := e.symm) (f := Prod.snd) hsymm
      contDiffAt_snd.contMDiffAt
  have hmul := hfst.mul hsnd
  have hchart : ContMDiffAt I 𝓘(𝕜, E) ω e (e.symm (e 1) * e.symm (e 1)) := by
    rw [hinv, mul_one]
    exact contMDiffAt_extChartAt
  have h := ContMDiffAt.comp (e 1, e 1) hchart hmul
  exact ⟨_, (contMDiffAt_iff_contDiffAt.1 h).analyticAt.hasStrictFDerivAt⟩

variable [CompleteSpace E]

variable (I G) in
/-- **Small left translations in an ultrametric chart.** Let `e` be the chart at `1` of an analytic
Lie group modelled on a complete ultrametric space. There is `r > 0` such that the closed ball of
radius `r` around `e 1` is contained in the target of `e` and, for every `a` in this ball and every
`t ≤ r`, left translation by `e⁻¹ a` maps `e⁻¹ (closedBall (e 1) t)` onto `e⁻¹ (closedBall a t)`. -/
theorem exists_smul_image_extChartAt_symm_closedBall :
    ∃ r > 0, closedBall (extChartAt I (1 : G) 1) r ⊆ (extChartAt I (1 : G)).target ∧
      ∀ a ∈ closedBall (extChartAt I (1 : G) 1) r, ∀ t ≤ r,
        (extChartAt I (1 : G)).symm a •
            ((extChartAt I (1 : G)).symm '' closedBall (extChartAt I (1 : G) 1) t) =
          (extChartAt I (1 : G)).symm '' closedBall a t := by
  obtain ⟨L, hL⟩ := hasStrictFDerivAt_mul_extChartAt I G
  set e := extChartAt I (1 : G)
  set F : E × E → E := fun p ↦ e (e.symm p.1 * e.symm p.2) with hF
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  have htarget : e.target ∈ 𝓝 (e 1) := extChartAt_target_mem_nhds (1 : G)
  -- `F (e 1, b) = b`, so the derivative of `F` is the identity in the second variable
  have hLsnd (k : E) : L (0, k) = k := by
    have h₁ : HasFDerivAt (fun b ↦ F (e 1, b)) (L.comp (ContinuousLinearMap.inr 𝕜 E E)) (e 1) :=
      hL.hasFDerivAt.comp (e 1) (hasFDerivAt_prodMk_right (e 1) (e 1))
    have h₂ : (fun b ↦ F (e 1, b)) =ᶠ[𝓝 (e 1)] id := by
      filter_upwards [htarget] with b hb
      simp [hF, hinv, e.right_inv hb]
    exact congrArg (fun T : E →L[𝕜] E ↦ T k)
      ((h₁.congr_of_eventuallyEq h₂.symm).unique (hasFDerivAt_id (e 1)))
  -- choose a square neighbourhood on which `F` is close to `L` and products stay in the chart
  obtain ⟨s, hs, hFs⟩ := hL.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by positivity))
  have hsource : ∀ᶠ p : E × E in 𝓝 (e 1, e 1), e.symm p.1 * e.symm p.2 ∈ e.source := by
    have hc : ContinuousAt e.symm (e 1) := continuousAt_extChartAt_symm (1 : G)
    have hmul : ContinuousAt (fun p : E × E ↦ e.symm p.1 * e.symm p.2) (e 1, e 1) := by
      have := topologicalGroup_of_lieGroup I ω (G := G)
      exact (ContinuousAt.comp (f := Prod.fst) hc continuousAt_fst).mul
        (ContinuousAt.comp (f := Prod.snd) hc continuousAt_snd)
    refine hmul.eventually ?_
    simp only [hinv, mul_one]
    exact extChartAt_source_mem_nhds (1 : G)
  obtain ⟨r, hr, hball⟩ := (nhds_basis_closedBall (x := (e 1, e 1))).mem_iff.1
    (inter_mem (inter_mem hs hsource) (prod_mem_nhds htarget htarget))
  simp only [← closedBall_prod_same] at hball
  have hsub : closedBall (e 1) r ⊆ e.target := fun a ha ↦
    (hball (mk_mem_prod ha (mem_closedBall_self hr.le))).2.1
  refine ⟨r, hr, hsub, fun a ha t ht ↦ ?_⟩
  have hmem (b) (hb : b ∈ closedBall (e 1) t) : (a, b) ∈ closedBall (e 1) r ×ˢ closedBall (e 1) r :=
    mk_mem_prod ha (closedBall_subset_closedBall ht hb)
  -- in the chart, translation by `e⁻¹ a` approximates the identity on the ball
  have happrox : ApproximatesLinearOn (fun b ↦ F (a, b)) (ContinuousLinearMap.id 𝕜 E)
      (closedBall (e 1) t) (1 / 2) := fun b hb c hc ↦ by
    have h := hFs (a, b) (hball (hmem b hb)).1.1 (a, c) (hball (hmem c hc)).1.1
    simpa [hLsnd, Prod.norm_def] using h
  have himage := happrox.image_closedBall_eq_of_isUltrametricDist (by norm_num)
  have hFa : F (a, e 1) = a := by simp [hF, hinv, e.right_inv (hsub ha)]
  rw [hFa] at himage
  rw [← himage, image_image, ← image_smul, image_image]
  refine image_congr fun b hb ↦ ?_
  rw [smul_eq_mul, hF, e.left_inv (hball (hmem b hb)).1.2]

end Translation

section Haar

variable [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]

variable (I) in
/-- **Haar measure in an ultrametric chart.** Let `e` be the chart at `1` of an analytic Lie group
`G` modelled on a proper ultrametric space `E`, `μ` a left Haar measure on `G` and `ν` an additive
Haar measure on `E`. On a small closed ball around `e 1`, the measure `μ` read in the chart is a
positive finite multiple of `ν`. -/
theorem exists_measure_image_extChartAt_symm_eq_mul (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ r > 0, closedBall (extChartAt I (1 : G) 1) r ⊆ (extChartAt I (1 : G)).target ∧
      ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
        ∀ s ⊆ closedBall (extChartAt I (1 : G) 1) r, MeasurableSet s →
          μ ((extChartAt I (1 : G)).symm '' s) = C * ν s := by
  have := topologicalGroup_of_lieGroup I ω (G := G)
  obtain ⟨r, hr, hsub, htrans⟩ := exists_smul_image_extChartAt_symm_closedBall I G
  set e := extChartAt I (1 : G)
  set D := closedBall (e 1) r
  have hcont : ContinuousOn e.symm D := (continuousOn_extChartAt_symm (1 : G)).mono hsub
  have hD : IsOpen D := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have himage (s : Set E) (hs : s ⊆ e.target) : e.symm '' s = e.source ∩ e ⁻¹' s :=
    e.symm_image_eq_source_inter_preimage hs
  have hopen : IsOpen (e.symm '' D) := by
    rw [himage D hsub]
    exact isOpen_extChartAt_preimage' (1 : G) hD
  -- `μ' s = μ (e⁻¹ (s ∩ D))`
  let μ' : Measure E := (μ.restrict (e.symm '' D)).map e
  have he : AEMeasurable e (μ.restrict (e.symm '' D)) :=
    ((continuousOn_extChartAt (1 : G)).mono (by rw [himage D hsub]; exact inter_subset_left)
      ).aemeasurable hopen.measurableSet
  have hμ' (s : Set E) (hs : MeasurableSet s) (hsD : s ⊆ D) : μ' s = μ (e.symm '' s) := by
    rw [map_apply_of_aemeasurable he hs, restrict_apply₀' hopen.measurableSet.nullMeasurableSet]
    congr 1
    rw [himage D hsub, himage s (hsD.trans hsub)]
    ext g
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, hsD h.2⟩⟩
  have hDtop : μ' D ≠ ⊤ := by
    rw [hμ' D hD.measurableSet subset_rfl]
    exact ((isCompact_closedBall _ _).image_of_continuousOn hcont).measure_lt_top.ne
  have hDpos : μ' D ≠ 0 := by
    rw [hμ' D hD.measurableSet subset_rfl]
    exact (hopen.measure_pos μ ⟨_, mem_image_of_mem _ (mem_closedBall_self hr.le)⟩).ne'
  have hνpos : ν D ≠ 0 := (measure_closedBall_pos ν _ hr).ne'
  have hνtop : ν D ≠ ⊤ := measure_closedBall_lt_top.ne
  have hprop := smul_restrict_closedBall_eq_of_isUltrametricDist (μ := μ') (ν := ν) hr hDtop hνtop
    (fun a ha t _ ht ↦ by
      have hball (b) (hb : b ∈ D) : closedBall b t ⊆ D :=
        (closedBall_subset_closedBall ht).trans
          (IsUltrametricDist.closedBall_eq_of_mem hb).symm.subset
      rw [hμ' _ measurableSet_closedBall (hball a ha),
        hμ' _ measurableSet_closedBall (hball _ (mem_closedBall_self hr.le)), ← htrans a ha t ht,
        measure_smul])
    fun a _ t _ _ ↦ by
      rw [← vadd_closedBall_zero t a, measure_vadd, ← vadd_closedBall_zero t (e 1), measure_vadd]
  refine ⟨r, hr, hsub, μ' D / ν D, ENNReal.div_ne_zero.2 ⟨hDpos, hνtop⟩,
    ENNReal.div_ne_top hDtop hνpos, fun s hs hsm ↦ ?_⟩
  have h := congrArg (· s) hprop
  simp only [smul_apply, smul_eq_mul, restrict_apply hsm, inter_eq_left.2 hs] at h
  rw [← hμ' s hsm hs, ENNReal.mul_comm_div, ENNReal.eq_div_iff hνpos hνtop |>.2 h, mul_div_assoc]

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **The Haar scaling factor of an automorphism is that of its differential.** Let `φ` be a
continuous automorphism of an analytic Lie group modelled on a proper ultrametric space `E`. If `φ`
is analytic at `1` and its differential at `1` is the continuous linear equivalence `A`, then `φ`
scales left Haar measures of `G` as `A` scales additive Haar measures of `E`. -/
theorem mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq (φ : G ≃ₜ* G) (hφ : ContMDiffAt I I ω φ 1)
    (A : E ≃L[𝕜] E) (hA : ∀ v : E, A v = (φ : G →* G).groupLieAlgebraMap I I v) :
    mulEquivHaarChar φ = addEquivAddHaarChar A.toContinuousAddEquiv := by
  let μ : Measure G := haar
  let ν : Measure E := addHaar
  obtain ⟨r, hr, hsub, C, hC0, hCtop, hC⟩ := exists_measure_image_extChartAt_symm_eq_mul I μ ν
  set e := extChartAt I (1 : G) with he
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  -- `φ` in the chart, and its strict derivative `A`
  set f : E → E := fun b ↦ e (φ (e.symm b)) with hf
  have hchart : extChartAt I (φ 1) = e := by rw [map_one]
  have hfan : ContDiffAt 𝕜 ω f (e 1) := by
    have h := (contMDiffAt_iff.1 hφ).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ, hchart] at h
  have hfA : HasFDerivAt f (A : E →L[𝕜] E) (e 1) := by
    have h := (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [I.range_eq_univ, hasFDerivWithinAt_univ, writtenInExtChartAt, hchart] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦
      ((hA v).trans (MonoidHom.groupLieAlgebraMap_apply _ _ _)).symm)
  have hstrict : HasStrictFDerivAt f (A : E →L[𝕜] E) (e 1) :=
    hfan.analyticAt.hasStrictFDerivAt.congr_fderiv
      (hfan.analyticAt.hasStrictFDerivAt.hasFDerivAt.unique hfA)
  -- a constant for which `f` maps small balls to translates of their images under `A`
  set c : ℝ≥0 := (‖(A.symm : E →L[𝕜] E)‖₊ + 1)⁻¹
  have hc : 0 < c := by positivity
  have hAc : ‖(A.symm : E →L[𝕜] E)‖₊ * c < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  obtain ⟨s, hs, hfs⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hc)
  -- a ball on which this holds and which `f` maps into the ball where `μ` is uniform
  have hfe : f (e 1) = e 1 := by simp only [hf, hinv, map_one]
  have hball : closedBall (e 1) r ∈ 𝓝 (e 1) := closedBall_mem_nhds _ hr
  have hmaps : ∀ᶠ b in 𝓝 (e 1), f b ∈ closedBall (e 1) r :=
    hstrict.continuousAt.eventually (hfe.symm ▸ hball)
  have hsource : ∀ᶠ b in 𝓝 (e 1), φ (e.symm b) ∈ e.source := by
    refine ((map_continuous φ).continuousAt.comp
      (continuousAt_extChartAt_symm (I := I) (1 : G))).eventually ?_
    simp only [Function.comp_apply, ← he, hinv, map_one]
    exact extChartAt_source_mem_nhds (I := I) (1 : G)
  obtain ⟨t, ht, htball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hs hball) (hmaps.and hsource))
  set B := closedBall (e 1) t
  have hfB : ApproximatesLinearOn f (A : E →L[𝕜] E) B c :=
    hfs.mono_set fun b hb ↦ (htball hb).1.1
  have hfBm : MeasurableSet (f '' B) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hfB.continuousOn).measurableSet
  have himage : φ '' (e.symm '' B) = e.symm '' (f '' B) := by
    rw [image_image, image_image]
    exact image_congr fun b hb ↦ (e.left_inv (htball hb).2.2).symm
  -- compute `μ (φ '' (e.symm '' B))` in two ways
  have h₁ := measure_image_eq_mulEquivHaarChar_mul μ φ (e.symm '' B)
  rw [himage, hC _ (image_subset_iff.2 fun b hb ↦ (htball hb).2.1) hfBm,
    hC _ (fun b hb ↦ (htball hb).1.2) measurableSet_closedBall,
    hfB.measure_image_closedBall_eq_mul_of_isUltrametricDist ν ν hAc
      (measure_image_eq_addEquivAddHaarChar_mul ν A.toContinuousAddEquiv _),
    mul_left_comm] at h₁
  have hB0 : C * ν B ≠ 0 := mul_ne_zero hC0 (measure_closedBall_pos ν _ ht).ne'
  have hBtop : C * ν B ≠ ⊤ := ENNReal.mul_ne_top hCtop measure_closedBall_lt_top.ne
  exact_mod_cast ((ENNReal.mul_left_inj hB0 hBtop).1 h₁).symm

end Haar

end TauCeti.Lie
