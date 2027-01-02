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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless
import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Measure.Ball.Ultrametric

/-!
# Haar measure of an analytic Lie group in an ultrametric chart

Let `𝕜` be a nontrivially normed field and `G` an analytic Lie group over `𝕜` modelled on an
ultrametric normed space `E`, for instance a Lie group over a nonarchimedean local field. Let `e` be
the chart of `G` at `1` and `x₀ = e 1`.

In the chart, left translations by elements near `1` do not increase distances on small balls, as
the norm is ultrametric and their derivatives are close to the identity. So there is
`r > 0` such that for `a` in `closedBall x₀ r` and `t ≤ r`

`e⁻¹ a • e⁻¹ (closedBall x₀ t) = e⁻¹ (closedBall a t)`

(`TauCeti.Lie.exists_smul_image_extChartAt_symm_closedBall`). If `E` is proper, a left Haar
measure of `G`, read in the chart, therefore gives the same measure to all closed balls of the same
radius in `closedBall x₀ r`, and is there a constant multiple of an additive Haar measure of `E`
(`TauCeti.Lie.exists_measure_image_extChartAt_symm_eq_mul`).

Let `f : G → G` with `f 1 = 1` be analytic at `1`, with invertible differential there. It follows
that `1` has arbitrarily small compact neighbourhoods whose left Haar measure `f` multiplies by the
factor by which its differential multiplies additive Haar measures
(`TauCeti.Lie.exists_isCompact_measure_image_eq_addEquivAddHaarChar_mul`).
In particular a continuous automorphism `φ` of `G` that is analytic at `1` multiplies regular left
Haar measures of `G` by the factor by which its differential at `1` multiplies additive Haar
measures (`TauCeti.Lie.mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq`). There the differential is
assumed invertible; `TauCeti.Lie.mulEquivHaarChar_mul_measure_closedBall_le` shows that the image of
the unit ball under the differential of any such `φ` has positive measure. Over a local field the
factor is the normalized absolute value of a determinant; see
`TauCeti.Geometry.Lie.Haar.LocalField`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.2 and Proposition 3.3, for the analytic charts; the construction
  of the measure on pp. 192-196, Theorem 3.71, p. 196, and the calculation of the modulus of an
  automorphism on p. 197, for the Haar measure. The source assumes characteristic zero, which is not
  needed here.
-/

public section

open Set Metric Filter Topology MeasureTheory Measure

open scoped Manifold ContDiff Pointwise NNReal ENNReal

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

section Translation

omit [LieGroup I ω G] in
/-- Let `m : G × G → G` be analytic at `(1, 1)` with `m (1, g) = g`, read in the chart at `1`. Over
an ultrametric space, on a small ball `m` does not increase distances in the second variable. -/
private theorem exists_norm_extChartAt_sub_le [IsManifold I ω G] {m : G × G → G}
    (hm : ContMDiffAt (I.prod I) I ω m (1, 1)) (hm₁ : ∀ g, m (1, g) = g) :
    ∃ r > 0, closedBall (extChartAt I (1 : G) 1) r ⊆ (extChartAt I (1 : G)).target ∧
      ∀ a ∈ closedBall (extChartAt I (1 : G) 1) r, ∀ b ∈ closedBall (extChartAt I (1 : G) 1) r,
        m ((extChartAt I (1 : G)).symm a, (extChartAt I (1 : G)).symm b) ∈
          (extChartAt I (1 : G)).source ∧
        ∀ c ∈ closedBall (extChartAt I (1 : G) 1) r,
          ‖extChartAt I (1 : G) (m ((extChartAt I (1 : G)).symm a, (extChartAt I (1 : G)).symm b)) -
            extChartAt I (1 : G) (m ((extChartAt I (1 : G)).symm a,
              (extChartAt I (1 : G)).symm c))‖ ≤ ‖b - c‖ := by
  set e := extChartAt I (1 : G)
  set F : E × E → E := fun p ↦ e (m (e.symm p.1, e.symm p.2)) with hF
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  have htarget : e.target ∈ 𝓝 (e 1) := extChartAt_target_mem_nhds (1 : G)
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I ω e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt htarget
  have hpair : ContMDiffAt 𝓘(𝕜, E × E) (I.prod I) ω
      (fun p : E × E ↦ (e.symm p.1, e.symm p.2)) (e 1, e 1) :=
    (ContMDiffAt.comp (I' := 𝓘(𝕜, E)) (e 1, e 1) (g := e.symm) (f := Prod.fst) hsymm
      contDiffAt_fst.contMDiffAt).prodMk
    (ContMDiffAt.comp (I' := 𝓘(𝕜, E)) (e 1, e 1) (g := e.symm) (f := Prod.snd) hsymm
      contDiffAt_snd.contMDiffAt)
  have hmpair : ContMDiffAt 𝓘(𝕜, E × E) I ω (fun p : E × E ↦ m (e.symm p.1, e.symm p.2))
      (e 1, e 1) :=
    ContMDiffAt.comp (e 1, e 1) (by simpa only [hinv] using hm) hpair
  have hval : m (e.symm (e 1), e.symm (e 1)) = 1 := by rw [hinv, hm₁]
  have hchart : ContMDiffAt I 𝓘(𝕜, E) ω e (m (e.symm (e 1), e.symm (e 1))) := by
    rw [hval]
    exact contMDiffAt_extChartAt
  have hL := (contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (e 1, e 1) hchart hmpair)).analyticAt.hasStrictFDerivAt
  set L : E × E →L[𝕜] E := fderiv 𝕜 F (e 1, e 1)
  replace hL : HasStrictFDerivAt F L (e 1, e 1) := hL
  -- `F (e 1, b) = b`, so the derivative of `F` is the identity in the second variable
  have hLsnd (k : E) : L (0, k) = k := by
    have h₁ : HasFDerivAt (fun b ↦ F (e 1, b)) (L.comp (ContinuousLinearMap.inr 𝕜 E E)) (e 1) :=
      hL.hasFDerivAt.comp (e 1) (hasFDerivAt_prodMk_right (e 1) (e 1))
    have h₂ : (fun b ↦ F (e 1, b)) =ᶠ[𝓝 (e 1)] id := by
      filter_upwards [htarget] with b hb
      simp [hF, hinv, hm₁, e.right_inv hb]
    exact congrArg (fun T : E →L[𝕜] E ↦ T k)
      ((h₁.congr_of_eventuallyEq h₂.symm).unique (hasFDerivAt_id (e 1)))
  -- choose a square neighbourhood on which `F` is close to `L` and `m` stays in the chart
  obtain ⟨s, hs, hFs⟩ := hL.approximates_deriv_on_nhds (c := 1) (Or.inr one_pos)
  have hsource : ∀ᶠ p : E × E in 𝓝 (e 1, e 1), m (e.symm p.1, e.symm p.2) ∈ e.source := by
    refine hmpair.continuousAt.eventually ?_
    simp only [hval]
    exact extChartAt_source_mem_nhds (1 : G)
  obtain ⟨r, hr, hball⟩ := (nhds_basis_closedBall (x := (e 1, e 1))).mem_iff.1
    (inter_mem (inter_mem hs hsource) (prod_mem_nhds htarget htarget))
  simp only [← closedBall_prod_same] at hball
  refine ⟨r, hr, fun a ha ↦ (hball (mk_mem_prod ha (mem_closedBall_self hr.le))).2.1,
    fun a ha b hb ↦ ⟨(hball (mk_mem_prod ha hb)).1.2, fun c hc ↦ ?_⟩⟩
  have h := hFs (a, b) (hball (mk_mem_prod ha hb)).1.1 (a, c) (hball (mk_mem_prod ha hc)).1.1
  replace h : ‖F (a, b) - F (a, c) - (b - c)‖ ≤ ‖b - c‖ := by
    simpa [hLsnd, Prod.norm_def] using h
  calc ‖F (a, b) - F (a, c)‖ = ‖F (a, b) - F (a, c) - (b - c) + (b - c)‖ := by
        rw [sub_add_cancel]
    _ ≤ max ‖F (a, b) - F (a, c) - (b - c)‖ ‖b - c‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ‖b - c‖ := max_le h le_rfl

variable (I G) in
/-- **Small left translations in an ultrametric chart.** Let `e` be the chart at `1` of an analytic
Lie group modelled on an ultrametric space. There is `r > 0` such that the closed ball of
radius `r` around `e 1` is contained in the target of `e` and, for every `a` in this ball and every
`t ≤ r`, left translation by `e⁻¹ a` maps `e⁻¹ (closedBall (e 1) t)` onto `e⁻¹ (closedBall a t)`. -/
theorem exists_smul_image_extChartAt_symm_closedBall :
    ∃ r > 0, closedBall (extChartAt I (1 : G) 1) r ⊆ (extChartAt I (1 : G)).target ∧
      ∀ a ∈ closedBall (extChartAt I (1 : G) 1) r, ∀ t ≤ r,
        (extChartAt I (1 : G)).symm a •
            ((extChartAt I (1 : G)).symm '' closedBall (extChartAt I (1 : G) 1) t) =
          (extChartAt I (1 : G)).symm '' closedBall a t := by
  -- in the chart, neither `(g, h) ↦ g * h` nor `(g, h) ↦ g⁻¹ * h` increases distances in `h`
  obtain ⟨r₁, hr₁, hsub₁, hmul⟩ := exists_norm_extChartAt_sub_le (I := I)
    (m := fun p : G × G ↦ p.1 * p.2) (contMDiffAt_fst.mul contMDiffAt_snd) one_mul
  obtain ⟨r₂, hr₂, -, hdiv⟩ := exists_norm_extChartAt_sub_le (I := I)
    (m := fun p : G × G ↦ p.1⁻¹ * p.2) (contMDiffAt_fst.inv.mul contMDiffAt_snd) fun g ↦ by simp
  set e := extChartAt I (1 : G)
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  have h₁ : closedBall (e 1) (min r₁ r₂) ⊆ closedBall (e 1) r₁ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : closedBall (e 1) (min r₁ r₂) ⊆ closedBall (e 1) r₂ :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, h₁.trans hsub₁, fun a ha t ht ↦ ?_⟩
  have he₁ : e 1 ∈ closedBall (e 1) (min r₁ r₂) := mem_closedBall_self (lt_min hr₁ hr₂).le
  have hea : e (e.symm a) = a := e.right_inv (hsub₁ (h₁ ha))
  rw [← image_smul, image_image]
  apply Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    have hb' := closedBall_subset_closedBall ht hb
    obtain ⟨hs, hle⟩ := hmul a (h₁ ha) b (h₁ hb')
    refine ⟨e (e.symm a * e.symm b), ?_, e.left_inv hs⟩
    have h := hle (e 1) (h₁ he₁)
    rw [hinv, mul_one, hea] at h
    exact mem_closedBall_iff_norm.2 (h.trans (mem_closedBall_iff_norm.1 hb))
  · rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ closedBall (e 1) (min r₁ r₂) := by
      rw [IsUltrametricDist.closedBall_eq_of_mem ha]
      exact closedBall_subset_closedBall ht hb
    obtain ⟨hs, hle⟩ := hdiv a (h₂ ha) b (h₂ hb')
    refine ⟨e ((e.symm a)⁻¹ * e.symm b), ?_, ?_⟩
    · have h := hle a (h₂ ha)
      rw [inv_mul_cancel] at h
      exact mem_closedBall_iff_norm.2 (h.trans (mem_closedBall_iff_norm.1 hb))
    · simp only [e.left_inv hs, smul_eq_mul, mul_inv_cancel_left]

end Translation

omit [IsUltrametricDist E] [LieGroup I ω G] in
/-- A linear map of the model space that agrees with the differential of a continuous automorphism
`φ` at `1` is the derivative of `φ` at `1` as a map of manifolds. -/
private theorem hasMFDerivAt_of_forall_eq_groupLieAlgebraMap (φ : G ≃ₜ* G)
    (hφ : ContMDiffAt I I ω φ 1) (D : E →L[𝕜] E)
    (hD : ∀ v : E, D v = (φ : G →* G).groupLieAlgebraMap I I v) : HasMFDerivAt I I φ 1 D := by
  have h : MDifferentiableAt I I (φ : G →* G) 1 := by
    simpa only [MonoidHom.coe_ofClass] using hφ.mdifferentiableAt (by simp)
  -- the tangent spaces of `G` at `1` and `φ 1` are the model space `E` by definition
  have h' : HasMFDerivAt I I (φ : G →* G) 1 D :=
    (MonoidHom.hasMFDerivAt_one h).congr_mfderiv (ContinuousLinearMap.ext fun v ↦ (hD v).symm)
  simpa only [MonoidHom.coe_ofClass] using h'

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
  have hprop := smul_restrict_closedBall_eq_of_isUltrametricDist (μ := μ') (ν := ν) hDtop hνtop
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

/-- A map `f` with `f 1 = 1` that is analytic at `1`, read in the chart `e` at `1`, has a strict
derivative. On small balls around `e 1`, a left Haar measure is a multiple of an additive one, and
so is its value on the images under `f`. -/
private theorem hasStrictFDerivAt_and_exists_measure_image_eq_mul (μ : Measure G)
    [μ.IsHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] {f : G → G}
    (hf : ContMDiffAt I I ω f 1) (hf₁ : f 1 = 1) {D : E →L[𝕜] E} (hD : HasMFDerivAt I I f 1 D) :
    let e := extChartAt I (1 : G)
    let F : E → E := fun b ↦ e (f (e.symm b))
    F (e 1) = e 1 ∧ HasStrictFDerivAt F D (e 1) ∧
      ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∃ t₀ > 0, closedBall (e 1) t₀ ⊆ e.target ∧ ∀ t ≤ t₀,
        f '' (e.symm '' closedBall (e 1) t) = e.symm '' (F '' closedBall (e 1) t) ∧
        μ (e.symm '' closedBall (e 1) t) = C * ν (closedBall (e 1) t) ∧
        μ (f '' (e.symm '' closedBall (e 1) t)) = C * ν (F '' closedBall (e 1) t) := by
  intro e F
  obtain ⟨r, hr, hsub, C, hC0, hCtop, hC⟩ := exists_measure_image_extChartAt_symm_eq_mul I μ ν
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  have hchart : extChartAt I (f 1) = e := by rw [hf₁]
  have hFan : ContDiffAt 𝕜 ω F (e 1) := by
    have h := (contMDiffAt_iff.1 hf).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ, hchart] at h
  have hFD : HasFDerivAt F D (e 1) := by
    have h := hD.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ, writtenInExtChartAt, hchart] at h
  have hstrict : HasStrictFDerivAt F D (e 1) :=
    hFan.analyticAt.hasStrictFDerivAt.congr_fderiv
      (hFan.analyticAt.hasStrictFDerivAt.hasFDerivAt.unique hFD)
  have hFe : F (e 1) = e 1 := by simp only [F, hinv, hf₁]
  refine ⟨hFe, hstrict, C, hC0, hCtop, ?_⟩
  -- a ball on which `F` is continuous and which `F` maps into the ball where `μ` is uniform
  obtain ⟨s, hs, hFs⟩ := hstrict.approximates_deriv_on_nhds (c := 1) (Or.inr one_pos)
  have hball : closedBall (e 1) r ∈ 𝓝 (e 1) := closedBall_mem_nhds _ hr
  have hmaps : ∀ᶠ b in 𝓝 (e 1), F b ∈ closedBall (e 1) r :=
    hstrict.continuousAt.eventually (hFe.symm ▸ hball)
  have hsource : ∀ᶠ b in 𝓝 (e 1), f (e.symm b) ∈ e.source := by
    have h₁ : Tendsto e.symm (𝓝 (e 1)) (𝓝 1) := by
      have h : Tendsto e.symm (𝓝 (e 1)) (𝓝 (e.symm (e 1))) := continuousAt_extChartAt_symm (1 : G)
      rwa [hinv] at h
    have h₂ : Tendsto f (𝓝 1) (𝓝 1) := by
      simpa only [ContinuousAt, hf₁] using hf.continuousAt
    exact (h₂.comp h₁).eventually (extChartAt_source_mem_nhds (I := I) (1 : G))
  obtain ⟨t₀, ht₀, htball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hs hball) (hmaps.and hsource))
  refine ⟨t₀, ht₀, fun b hb ↦ hsub (htball hb).1.2, fun t ht ↦ ?_⟩
  set B := closedBall (e 1) t
  replace htball := (closedBall_subset_closedBall ht).trans htball
  have himage : f '' (e.symm '' B) = e.symm '' (F '' B) := by
    rw [image_image, image_image]
    exact image_congr fun b hb ↦ (e.left_inv (htball hb).2.2).symm
  have hFBm : MeasurableSet (F '' B) := ((isCompact_closedBall _ _).image_of_continuousOn
    (hFs.continuousOn.mono fun b hb ↦ (htball hb).1.1)).measurableSet
  refine ⟨himage, hC _ (fun b hb ↦ (htball hb).1.2) measurableSet_closedBall, ?_⟩
  rw [himage, hC _ (image_subset_iff.2 fun b hb ↦ (htball hb).2.1) hFBm]

/-- **An analytic map scales Haar measure near `1` as its differential does.** Let `G` be an
analytic Lie group modelled on a proper ultrametric space `E`, and let `f : G → G` be analytic at
`1`, with `f 1 = 1` and with invertible differential `A` at `1`. Then `1` has arbitrarily small
compact neighbourhoods `V` on which `f` is injective, whose images are neighbourhoods of `1`, and
whose left Haar measure `f` multiplies by the factor by which `A` scales additive Haar measures
of `E`. -/
theorem exists_isCompact_measure_image_eq_addEquivAddHaarChar_mul (μ : Measure G)
    [μ.IsHaarMeasure] {f : G → G} (hf : ContMDiffAt I I ω f 1) (hf₁ : f 1 = 1) (A : E ≃L[𝕜] E)
    (hA : HasMFDerivAt I I f 1 (A : E →L[𝕜] E)) {W : Set G} (hW : W ∈ 𝓝 1) :
    ∃ V ⊆ W, V ∈ 𝓝 1 ∧ IsCompact V ∧ InjOn f V ∧ f '' V ∈ 𝓝 1 ∧
      μ (f '' V) = addEquivAddHaarChar A.toContinuousAddEquiv * μ V := by
  let ν : Measure E := addHaar
  obtain ⟨hFe, hstrict, C, -, -, t₀, ht₀, hsub, hC⟩ :=
    hasStrictFDerivAt_and_exists_measure_image_eq_mul μ ν hf hf₁ hA
  obtain ⟨r, hr, hFr⟩ :=
    hstrict.exists_measure_image_closedBall_eq_mul_of_isUltrametricDist ν ν fun t ↦
      measure_image_eq_addEquivAddHaarChar_mul ν A.toContinuousAddEquiv (closedBall 0 t)
  set e := extChartAt I (1 : G)
  set F : E → E := fun b ↦ e (f (e.symm b))
  have hinv : e.symm (e 1) = 1 := extChartAt_to_inv (1 : G)
  -- images under `e.symm` of neighbourhoods of `e 1` are neighbourhoods of `1`
  have hnhds {s : Set E} (hs : s ∈ 𝓝 (e 1)) : e.symm '' s ∈ 𝓝 1 :=
    map_extChartAt_symm_nhdsWithin_range (I := I) (1 : G) ▸
      image_mem_map (mem_nhdsWithin_of_mem_nhds hs)
  let P := hstrict.toOpenPartialHomeomorph F
  have hPinj : InjOn F P.source := by
    simpa only [P, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using P.injOn
  have hP : P.source ∈ 𝓝 (e 1) := P.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (e 1) :=
    (continuousAt_extChartAt_symm (I := I) (1 : G)).preimage_mem_nhds (by rwa [hinv])
  obtain ⟨t, ht, htball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hP hW')
  let t₁ := min t (min t₀ r)
  have ht₁ : 0 < t₁ := lt_min ht (lt_min ht₀ hr)
  have hB : closedBall (e 1) t₁ ⊆ P.source ∩ e.symm ⁻¹' W :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans htball
  have hBt : closedBall (e 1) t₁ ⊆ e.target :=
    (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))).trans hsub
  obtain ⟨himage, hμ, hμf⟩ := hC t₁ ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨e.symm '' closedBall (e 1) t₁, image_subset_iff.2 fun b hb ↦ (hB hb).2,
    hnhds (closedBall_mem_nhds _ ht₁), (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm (1 : G)).mono hBt), ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
    exact congrArg e.symm (hPinj (hB hb).1 (hB hc).1 (congrArg e h))
  · rw [himage]
    have h := hstrict.map_nhds_eq_of_equiv
    rw [hFe] at h
    exact hnhds (h ▸ image_mem_map (closedBall_mem_nhds _ ht₁))
  · rw [hμf, hFr _ ((min_le_right _ _).trans (min_le_right _ _)), hμ, mul_left_comm]

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **The Haar scaling factor of an automorphism is that of its differential.** Let `φ` be a
continuous automorphism of an analytic Lie group modelled on a proper ultrametric space `E`. If `φ`
is analytic at `1` and its differential at `1` is the continuous linear equivalence `A`, then `φ`
scales regular left Haar measures of `G` as `A` scales additive Haar measures of `E`. -/
theorem mulEquivHaarChar_eq_of_groupLieAlgebraMap_eq (φ : G ≃ₜ* G) (hφ : ContMDiffAt I I ω φ 1)
    (A : E ≃L[𝕜] E) (hA : ∀ v : E, A v = (φ : G →* G).groupLieAlgebraMap I I v) :
    mulEquivHaarChar φ = addEquivAddHaarChar A.toContinuousAddEquiv := by
  let μ : Measure G := haar
  obtain ⟨V, -, hV, hVc, -, -, h⟩ :=
    exists_isCompact_measure_image_eq_addEquivAddHaarChar_mul μ hφ (map_one φ) A
      (hasMFDerivAt_of_forall_eq_groupLieAlgebraMap φ hφ A hA) univ_mem
  rw [measure_image_eq_mulEquivHaarChar_mul μ φ V] at h
  exact_mod_cast (ENNReal.mul_left_inj (measure_pos_of_mem_nhds μ hV).ne' hVc.measure_lt_top.ne).1 h

/-- Let `φ` be a continuous automorphism of an analytic Lie group modelled on a proper ultrametric
space, analytic at `1` with differential `D`. The image under `D` of the closed unit ball has at
least the measure of the unit ball times the Haar scaling factor of `φ`. In particular this image is
not a null set, so `D` cannot be degenerate. -/
theorem mulEquivHaarChar_mul_measure_closedBall_le (ν : Measure E) [ν.IsAddHaarMeasure]
    (φ : G ≃ₜ* G) (hφ : ContMDiffAt I I ω φ 1) (D : E →L[𝕜] E)
    (hD : ∀ v : E, D v = (φ : G →* G).groupLieAlgebraMap I I v) :
    mulEquivHaarChar φ * ν (closedBall 0 1) ≤ ν (D '' closedBall 0 1) := by
  obtain ⟨hfe, hstrict, C, hC0, hCtop, t₀, ht₀, -, hC⟩ :=
    hasStrictFDerivAt_and_exists_measure_image_eq_mul haar ν hφ (map_one φ)
      (hasMFDerivAt_of_forall_eq_groupLieAlgebraMap φ hφ D hD)
  set x := extChartAt I (1 : G) 1
  set f : E → E := fun b ↦ extChartAt I (1 : G) (φ ((extChartAt I (1 : G)).symm b))
  have hν (t : ℝ) (ht : t ≤ t₀) :
      ν (f '' closedBall x t) = mulEquivHaarChar φ * ν (closedBall x t) := by
    obtain ⟨-, hμ, hμf⟩ := hC t ht
    have h := measure_image_eq_mulEquivHaarChar_mul haar φ
      ((extChartAt I (1 : G)).symm '' closedBall x t)
    rw [hμ, mul_left_comm] at h
    exact (ENNReal.mul_right_inj hC0 hCtop).1 (hμf.symm.trans h)
  -- it suffices to bound the left side by the measure of every closed thickening of the image
  refine ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact
    ((isCompact_closedBall 0 1).image D.continuous)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  set S := cthickening ε (D '' closedBall 0 1)
  obtain ⟨s, hs, hfs⟩ := hstrict.approximates_deriv_on_nhds (c := ε.toNNReal)
    (Or.inr (Real.toNNReal_pos.2 hε))
  obtain ⟨t, ht, hts⟩ := nhds_basis_closedBall.mem_iff.1 hs
  -- rescale the ball of radius `‖c‖` to the unit ball
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt 𝕜 (lt_min ht ht₀)
  let u : 𝕜ˣ := Units.mk0 c (norm_pos_iff.1 hc0)
  have hsub : f '' closedBall x ‖c‖ ⊆ x +ᵥ u • S := by
    rintro _ ⟨b, hb, rfl⟩
    have hcb := hfs b (hts (closedBall_subset_closedBall (hc.le.trans (min_le_left _ _)) hb)) x
      (mem_of_mem_nhds hs)
    rw [hfe, Real.coe_toNNReal _ hε.le] at hcb
    refine mem_vadd_set.2 ⟨f b - x, mem_smul_set_iff_inv_smul_mem.2 ?_, by simp⟩
    refine mem_cthickening_of_dist_le _ (D (c⁻¹ • (b - x))) _ _ (mem_image_of_mem _ ?_) ?_
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_iff_norm.1 hb) hc0.le
    · rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, map_smul, dist_eq_norm,
        ← smul_sub, norm_smul, norm_inv, inv_mul_le_iff₀ hc0]
      exact (hcb.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hb) hε.le)).trans_eq
        (mul_comm _ _)
  have hball : closedBall x ‖c‖ = x +ᵥ u • closedBall (0 : E) 1 := by
    rw [Units.smul_def, Units.val_mk0, smul_closedBall' (norm_pos_iff.1 hc0), smul_zero, mul_one,
      vadd_closedBall_zero]
  have h := hν ‖c‖ (hc.le.trans (min_le_right _ _)) ▸ measure_mono hsub
  rw [hball, measure_vadd, measure_vadd, ← distribHaarChar_mul, ← distribHaarChar_mul,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp [distribHaarChar_pos.ne'])
    ENNReal.coe_ne_top).1 h

end Haar

end TauCeti.Lie
