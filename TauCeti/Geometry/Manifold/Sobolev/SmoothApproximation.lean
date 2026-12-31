/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Convergence
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# Smooth approximation of continuous Sobolev functions on a manifold

Let `M` be a σ-compact Hausdorff smooth manifold without boundary, modelled on a finite-dimensional
real normed space, `F` a Banach space, and `p < ∞`. Every continuous `u ∈ W^{1,p}_loc(M; F)`
with weak differential `Du` is approximated by smooth functions `v j : M → F` such that

* `‖v j x - u x‖ < ε j x` at every point, for prescribed positive continuous functions `ε j`;
* the differentials of `v j` converge to `Du` in `Lᵖ_loc` (`TauCeti.TendstoLpLocMFDeriv`).

If `u` is already smooth on an open neighbourhood `V` of a closed set `A`, the `v j` can moreover be
chosen equal to `u` on one neighbourhood of `A`, whose closure lies in `V`. This relative version is
`TauCeti.MemW1pLocM.exists_seq_contMDiff_tendsto_rel`.

For `p < 1` the statement follows from the case `p = 1`, since weak differentials are locally
integrable by definition. For `1 ≤ p` the proof mollifies `u` in charts, multiplies by the functions
of a smooth partition of unity, and adds up. In the differential of the sum, the terms in which a
derivative falls on the partition of unity converge since the mollifications converge uniformly on
compact subsets of the charts. One member of the partition of unity is supported in `V` and there
`u` itself is used; the other members vanish near `A`.

The exponent `p = ∞` is excluded: a locally uniform limit of derivatives of `C¹` functions is
continuous. `TauCeti.Examples.Geometry.Manifold.Sobolev.SmoothApproximation` treats `u(x) = |x|` on
the line.

## Main results

* `TauCeti.MemW1pLocM.exists_seq_contMDiff_tendsto_rel`: smooth approximation relative to a closed
  set, with pointwise error bounds.
* `TauCeti.MemW1pLocM.exists_seq_contMDiff_tendsto`: smooth approximation with pointwise error
  bounds.
* `TauCeti.MemW1pLocM.exists_seq_contMDiff_tendstoUniformly`: smooth approximation, uniform on `M`.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {s : Set E}

/-- The product rule in the limit: if `a j → 0` and `b j → 0` in `Lᵖ(s)` for a compact set `s`, and
`r`, `r'` are continuous on `s`, then `r • a j + r' ⊗ b j → 0` in `Lᵖ(s)`. -/
private theorem tendsto_eLpNorm_smul_add_smulRight (hp : 1 ≤ p) (hs : IsCompact s) {r : E → ℝ}
    {r' : E → E →L[ℝ] ℝ} (hr : ContinuousOn r s) (hr' : ContinuousOn r' s)
    {a : ℕ → E → E →L[ℝ] F} {b : ℕ → E → F}
    (ha : Tendsto (fun j ↦ eLpNorm (a j) p (μ.restrict s)) atTop (𝓝 0))
    (hb : Tendsto (fun j ↦ eLpNorm (b j) p (μ.restrict s)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun y ↦ r y • a j y + (r' y).smulRight (b j y)) p (μ.restrict s))
      atTop (𝓝 0) := by
  have hsm : MeasurableSet s := hs.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hr
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuousOn hr'
  have hlim := (ENNReal.Tendsto.const_mul ha (.inr (ENNReal.ofReal_ne_top (r := C)))).add
    (ENNReal.Tendsto.const_mul hb (.inr (ENNReal.ofReal_ne_top (r := C'))))
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [ha.eventually_ne ENNReal.zero_ne_top, hb.eventually_ne ENNReal.zero_ne_top]
    with j haj hbj
  have ham := aestronglyMeasurable_of_eLpNorm_ne_top haj
  have hbm := aestronglyMeasurable_of_eLpNorm_ne_top hbj
  have h₁ : AEStronglyMeasurable (fun y ↦ r y • a j y) (μ.restrict s) :=
    (hr.aestronglyMeasurable hsm).smul ham
  have h₂ : AEStronglyMeasurable (fun y ↦ (r' y).smulRight (b j y)) (μ.restrict s) :=
    (StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂ (hr'.aestronglyMeasurable hsm) hbm
  refine (eLpNorm_add_le (f := fun y ↦ r y • a j y) hp).trans (add_le_add
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₁ ?_ p) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₂ ?_ p))
  · filter_upwards [ae_restrict_mem hsm] with y hy
    rw [norm_smul]
    gcongr
    exact hC y hy
  · filter_upwards [ae_restrict_mem hsm] with y hy
    rw [ContinuousLinearMap.norm_smulRight_apply]
    gcongr
    exact hC' y hy

end NormedSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : M → F}
  {Du : (x : M) → TangentSpace I x →L[ℝ] F}

variable (I) in
/-- The family `g` approximates `ρ • u`: the functions `g j` are smooth, vanish where `ρ` does,
differ from `ρ • u` by at most `ρ • η j`, and their differentials converge in `Lᵖ_loc` to
`ρ • Du + dρ ⊗ u`. -/
private structure IsLocalizedApprox (p : ℝ≥0∞) (u : M → F)
    (Du : (x : M) → TangentSpace I x →L[ℝ] F) (ρ : M → ℝ) (η : ℕ → M → ℝ) (g : ℕ → M → F) :
    Prop where
  contMDiff : ∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (g j)
  norm_sub_le : ∀ j x, ‖g j x - ρ x • u x‖ ≤ ρ x * η j x
  tendsto : TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (g j) x) atTop
    (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold I ∞ M] in
/-- The chart expression of `ρ • Du + dρ ⊗ u`. -/
private theorem chartWeakMFDeriv_smul_add_smulRight {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {ρ : M → ℝ} {y : E} (hy : y ∈ (e.extend I).target)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ ((e.extend I).symm y)) :
    chartWeakMFDeriv I e (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x)) y =
      (ρ ∘ (e.extend I).symm) y • chartWeakMFDeriv I e Du y +
        (fderiv ℝ (ρ ∘ (e.extend I).symm) y).smulRight ((u ∘ (e.extend I).symm) y) := by
  rw [← chartWeakMFDeriv_mvfderiv he hy hρ]
  simp only [chartWeakMFDeriv_apply]
  exact ContinuousLinearMap.add_comp ..

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The expression `ρ • Du + dρ ⊗ u` vanishes where `ρ` and `dρ` do. -/
private theorem zero_smul_add_zero_smulRight {x : M} (A : TangentSpace I x →L[ℝ] F) (b : F) :
    (0 : ℝ) • A + (0 : TangentSpace I x →L[ℝ] ℝ).smulRight b = 0 := by
  ext v
  simp

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The chart expression vanishes where the field does. -/
private theorem chartWeakMFDeriv_eq_zero {e : OpenPartialHomeomorph M H} {y : E}
    (h : Du ((e.extend I).symm y) = 0) : chartWeakMFDeriv I e Du y = 0 := by
  rw [chartWeakMFDeriv_apply, h]
  exact ContinuousLinearMap.zero_comp _

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The differential of a function vanishes outside its topological support. -/
private theorem mvfderiv_eq_zero_of_notMem_tsupport {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : M → G} {x : M} (hx : x ∉ tsupport f) : mvfderiv I f x = 0 := by
  rw [Filter.EventuallyEq.mvfderiv_eq (notMem_tsupport_iff_eventuallyEq.1 hx)]
  exact mvfderiv_zero

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold I ∞ M] in
/-- The representative in a smooth chart of a smooth function is smooth on the chart target. -/
private theorem contDiffOn_comp_extend_symm {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    ContDiffOn ℝ ∞ (ρ ∘ (e.extend I).symm) (e.extend I).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine hρ.comp_contMDiffOn ((contMDiffOn_extend_symm he).mono ?_)
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact fun y hy ↦ ⟨I.symm y, hy, I.right_inv (I.range_eq_univ ▸ mem_univ y)⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold I ∞ M] in
/-- In a chart `e`, the differential of `ρ • (w ∘ e)` minus `ρ • Du + dρ ⊗ u` is
`ρ • (Dw - Du) + dρ ⊗ (w - u)`. -/
private theorem chartWeakMFDeriv_mvfderiv_smul_sub {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    {w : E → F} (hw : ContDiff ℝ ∞ w)
    (hg : ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ρ x • w (e.extend I x)) {y : E}
    (hy : y ∈ (e.extend I).target) :
    chartWeakMFDeriv I e (fun x ↦ mvfderiv I (fun x ↦ ρ x • w (e.extend I x)) x) y -
        chartWeakMFDeriv I e (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x)) y =
      (ρ ∘ (e.extend I).symm) y • (fderiv ℝ w - chartWeakMFDeriv I e Du) y +
        (fderiv ℝ (ρ ∘ (e.extend I).symm) y).smulRight ((w - u ∘ (e.extend I).symm) y) := by
  have he₁ : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hopen : IsOpen (e.extend I).target := e.isOpen_extend_target
  have hrep : (fun x ↦ ρ x • w (e.extend I x)) ∘ (e.extend I).symm =ᶠ[𝓝 y]
      (ρ ∘ (e.extend I).symm) • w := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    simp only [comp_apply, Pi.smul_apply', (e.extend I).right_inv hz]
  rw [chartWeakMFDeriv_mvfderiv he₁ hy (hg.mdifferentiableAt (by simp)), hrep.fderiv_eq,
    chartWeakMFDeriv_smul_add_smulRight he₁ hy (hρ.mdifferentiableAt (by simp)),
    fderiv_smul (((contDiffOn_comp_extend_symm he hρ).contDiffAt
      (hopen.mem_nhds hy)).differentiableAt (by simp)) (hw.contDiffAt.differentiableAt (by simp))]
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.sub_apply,
    smul_sub]
  abel

/-- **Convergence in one chart.** Let `ρ` be a smooth function with compact support in the source of
a chart `e`. If smooth functions `w j` on the model converge to `u` in `Lᵖ` on the image of the
support, and their derivatives to `Du`, then the differentials of `ρ • (w j ∘ e)` converge in
`Lᵖ_loc` to `ρ • Du + dρ ⊗ u`. -/
private theorem tendstoLpLocMFDeriv_smul_of_chart (hp : 1 ≤ p) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρc : IsCompact (tsupport ρ)) (hρe : tsupport ρ ⊆ e.source) {w : ℕ → E → F}
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hg : ∀ j, ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ρ x • w j (e.extend I x))
    (hwLp : Tendsto (fun j ↦ eLpNorm (w j - u ∘ (e.extend I).symm) p
      (volume.restrict (e.extend I '' tsupport ρ))) atTop (𝓝 0))
    (hwD : Tendsto (fun j ↦ eLpNorm (fderiv ℝ (w j) - chartWeakMFDeriv I e Du) p
      (volume.restrict (e.extend I '' tsupport ρ))) atTop (𝓝 0)) :
    TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (fun x ↦ ρ x • w j (e.extend I x)) x) atTop
      (fun x ↦ ρ x • Du x + (mvfderiv I ρ x).smulRight (u x)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have he₁ : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hsource : tsupport ρ ⊆ (e.extend I).source := by rwa [e.extend_source]
  have hs : IsCompact (e.extend I '' tsupport ρ) :=
    hρc.image_of_continuousOn (e.continuousOn_extend.mono hsource)
  have hst : e.extend I '' tsupport ρ ⊆ (e.extend I).target :=
    ((e.extend I).mapsTo.mono_left hsource).image_subset
  have hopen : IsOpen (e.extend I).target := e.isOpen_extend_target
  have hr := contDiffOn_comp_extend_symm he hρ
  have hlim := tendsto_eLpNorm_smul_add_smulRight (μ := volume) hp hs (hr.continuousOn.mono hst)
    ((hr.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hst) hwD hwLp
  refine tendstoLpLocMFDeriv_of_forall_exists hp fun x ↦ ?_
  by_cases hx : x ∈ e.source
  · refine ⟨e, he₁, hx, (e.extend I).target,
      hopen.mem_nhds ((e.extend I).map_source (e.extend_source (I := I) ▸ hx)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
        fun j ↦ ?_⟩
    -- The difference of the differentials vanishes outside the image of the support of `ρ`.
    refine le_trans (le_of_eq ((eLpNorm_congr_ae ?_).trans
      (eLpNorm_indicator_eq_eLpNorm_restrict hs.isClosed.measurableSet.nullMeasurableSet)))
      (eLpNorm_mono_measure _ (Measure.restrict_mono_measure Measure.restrict_le_self _))
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    refine (chartWeakMFDeriv_mvfderiv_smul_sub he hρ (hw j) (hg j) hy).trans ?_
    by_cases hys : y ∈ e.extend I '' tsupport ρ
    · rw [indicator_of_mem hys]
    · have hr0 : ρ ∘ (e.extend I).symm =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds hy, hs.isClosed.isOpen_compl.mem_nhds hys] with z hz hzs
        exact image_eq_zero_of_notMem_tsupport (f := ρ) fun h ↦
          hzs ⟨_, h, (e.extend I).right_inv hz⟩
      rw [indicator_of_notMem hys, hr0.fderiv_eq, hr0.self_of_nhds]
      ext v
      simp
  · -- Away from the support of `ρ` all differentials vanish.
    have hxρ : x ∉ tsupport ρ := fun h ↦ hx (hρe h)
    have hΩ := (chartAt H x).isOpen_extend_target_inter_preimage (I := I)
      (isClosed_tsupport ρ).isOpen_compl
    refine ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source H x, _,
      hΩ.mem_nhds ⟨mem_extChartAt_target x, by
        simpa only [mem_preimage, mem_compl_iff, ← extChartAt.eq_1, extChartAt_to_inv] using hxρ⟩,
      (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun j ↦ ?_⟩
    refine ((eLpNorm_congr_ae ?_).trans (eLpNorm_zero (ε := E →L[ℝ] F))).symm
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have h₁ := mvfderiv_eq_zero_of_notMem_tsupport (I := I) hy.2
    have h₂ := mvfderiv_eq_zero_of_notMem_tsupport (I := I)
      (f := fun x ↦ ρ x • w j (e.extend I x)) fun h ↦ hy.2 (tsupport_smul_subset_left _ _ h)
    have h₃ := image_eq_zero_of_notMem_tsupport hy.2
    refine (congrArg₂ (· - ·) (chartWeakMFDeriv_eq_zero h₂) (chartWeakMFDeriv_eq_zero ?_)).trans
      (sub_zero 0)
    rw [h₁, h₃]
    exact zero_smul_add_zero_smulRight _ _

/-- **Approximation in one chart.** For a smooth function `ρ` with compact support in the source of
a chart, `ρ • u` is approximated by the products of `ρ` with mollifications of `u` in the chart. -/
private theorem exists_isLocalizedApprox_of_chart [CompleteSpace F] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hu : MemW1pLocM I p u) (hDu : HasWeakMFDerivFun I u Du) (hcont : Continuous u)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : IsCompact (tsupport ρ))
    (hρe : tsupport ρ ⊆ e.source) {η : ℕ → M → ℝ} (hη : ∀ j, Continuous (η j))
    (hηpos : ∀ j x, 0 < η j x) : ∃ g : ℕ → M → F, IsLocalizedApprox I p u Du ρ η g := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have he₁ : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hsource : tsupport ρ ⊆ (e.extend I).source := by rwa [e.extend_source]
  have hs : IsCompact (e.extend I '' tsupport ρ) :=
    hρc.image_of_continuousOn (e.continuousOn_extend.mono hsource)
  have hst : e.extend I '' tsupport ρ ⊆ (e.extend I).target :=
    ((e.extend I).mapsTo.mono_left hsource).image_subset
  -- Mollify `u` in the chart, and pass to a subsequence satisfying the error bounds.
  obtain ⟨w, hw, hwLp, hwD, hwu⟩ := (hu.memW1pLoc_extend he₁).exists_seq_contDiff_tendsto
    (hDu.hasWeakFDerivOn_extend he₁) hp' (hs.isClosed.closure_eq.symm ▸ hs)
    (hs.isClosed.closure_eq.symm ▸ hst)
  have hsub (j : ℕ) : ∃ n ≥ j, ∀ x ∈ tsupport ρ, ‖w n (e.extend I x) - u x‖ ≤ η j x := by
    obtain ⟨c, hc, hcη⟩ : ∃ c > 0, ∀ x ∈ tsupport ρ, c ≤ η j x := by
      rcases (tsupport ρ).eq_empty_or_nonempty with h0 | hne
      · exact ⟨1, one_pos, by simp [h0]⟩
      · obtain ⟨x, -, hx⟩ := hρc.exists_isMinOn hne (hη j).continuousOn
        exact ⟨η j x, hηpos j x, fun z hz ↦ hx hz⟩
    obtain ⟨n, hn, hnj⟩ := ((Metric.tendstoUniformlyOn_iff.1
      (hwu (hcont.comp_continuousOn e.continuousOn_extend_symm)) c hc).and
        (eventually_ge_atTop j)).exists
    refine ⟨n, hnj, fun x hx ↦ ?_⟩
    have h := hn _ (mem_image_of_mem _ hx)
    rw [comp_apply, (e.extend I).left_inv (hsource hx), dist_comm, dist_eq_norm] at h
    exact h.le.trans (hcη x hx)
  choose φ hφj hφ using hsub
  have hφlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφj tendsto_id
  have hg (j : ℕ) : ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ρ x • w (φ j) (e.extend I x) :=
    contMDiff_of_tsupport fun x hx ↦ hρ.contMDiffAt.smul <| (hw _).contMDiff.contMDiffAt.comp x
      (e.contMDiffAt_extend he (hρe (tsupport_smul_subset_left _ _ hx)))
  refine ⟨fun j x ↦ ρ x • w (φ j) (e.extend I x), hg, fun j x ↦ ?_,
    tendstoLpLocMFDeriv_smul_of_chart hp he hρ hρc hρe (fun _ ↦ hw _) hg (hwLp.comp hφlim)
      (hwD.comp hφlim)⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hρ0 x)]
  by_cases hx : ρ x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hφ j x (subset_tsupport ρ hx)) (hρ0 x)

omit [I.Boundaryless] in
/-- **No approximation where `u` is smooth.** If `ρ` is supported in an open set on which `u` is
smooth, then `ρ • u` approximates itself: there the weak differential of `u` is its differential. -/
private theorem isLocalizedApprox_of_contMDiffOn [CompleteSpace F] [T2Space M]
    [SigmaCompactSpace M] (hDu : HasWeakMFDerivFun I u Du) {V : Set M} (hV : IsOpen V)
    (huV : ContMDiffOn I 𝓘(ℝ, F) ∞ u V) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρV : tsupport ρ ⊆ V) {η : ℕ → M → ℝ} (hηpos : ∀ j x, 0 < η j x) :
    IsLocalizedApprox I p u Du ρ η fun _ x ↦ ρ x • u x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have huat {x : M} (hx : x ∈ V) : ContMDiffAt I 𝓘(ℝ, F) ∞ u x := huV.contMDiffAt (hV.mem_nhds hx)
  refine ⟨fun _ ↦ contMDiff_of_tsupport fun x hx ↦
    hρ.contMDiffAt.smul (huat (hρV (tsupport_smul_subset_left _ _ hx))), fun j x ↦ ?_, ?_⟩
  · simpa using mul_nonneg (hρ0 x) (hηpos j x).le
  -- Cut `u` off outside `V`, to a smooth function `v` equal to `u` near the support of `ρ`.
  obtain ⟨W, hW, hρW, hWV⟩ := normal_exists_closure_subset (isClosed_tsupport ρ) hV hρV
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (isClosed_tsupport ρ) (hW.interior_eq.symm ▸ hρW)
  have hχW : support χ ⊆ W := fun x hx ↦ by_contra fun h ↦ hx (hχ0 x h)
  have hχV : tsupport χ ⊆ V := (closure_mono hχW).trans hWV
  have hv : ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ χ x • u x := contMDiff_of_tsupport fun x hx ↦
    χ.contMDiff.contMDiffAt.smul (huat (hχV (tsupport_smul_subset_left _ _ hx)))
  have hvD : HasWeakMFDerivFun I (fun x ↦ χ x • u x) fun x ↦ mvfderiv I (fun x ↦ χ x • u x) x :=
    (hv.of_le (by simp)).hasWeakMFDerivFun_mfderiv.congr_deriv fun _ ↦ rfl
  refine tendstoLpLocMFDeriv_const.congr_ae (fun _ ↦ .of_forall fun _ ↦ rfl) ?_
  filter_upwards [hDu.ae_eq_on_eq hvD] with x hx
  by_cases hxρ : x ∈ tsupport ρ
  · have hnear : (fun x ↦ χ x • u x) =ᶠ[𝓝 x] u := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxρ)] with z hz
      rw [hz, one_smul]
    rw [mvfderiv_fun_smul (hρ.mdifferentiableAt (by simp))
      ((huat (hρV hxρ)).mdifferentiableAt (by simp)), hx hnear.self_of_nhds.symm,
      Filter.EventuallyEq.mvfderiv_eq hnear]
  · rw [mvfderiv_eq_zero_of_notMem_tsupport hxρ, image_eq_zero_of_notMem_tsupport hxρ,
      mvfderiv_eq_zero_of_notMem_tsupport fun h ↦ hxρ (tsupport_smul_subset_left _ _ h)]
    exact (zero_smul_add_zero_smulRight _ _).symm

/-- A finite sum over all indices is the sum over a finite set outside which the terms vanish. -/
private theorem finsum_eq_sum_of_forall_notMem {ι G : Type*} [AddCommMonoid G] {t : Finset ι}
    {f : ι → G} (h : ∀ i ∉ t, f i = 0) : ∑ᶠ i, f i = ∑ i ∈ t, f i :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun hit ↦ hi (h i hit)

/-- **Gluing.** Approximations of `ρ i • u`, for the functions `ρ i` of a smooth partition of
unity, add up to an approximation of `u`. -/
private theorem exists_seq_of_isLocalizedApprox {ι : Type*} (hp : 1 ≤ p)
    (ρ : SmoothPartitionOfUnity ι I M univ) {η : ℕ → M → ℝ} {g : ι → ℕ → M → F}
    (hg : ∀ i, IsLocalizedApprox I p u Du (ρ i) η (g i)) :
    (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∑ᶠ i, g i j x) ∧
      (∀ j x, ‖∑ᶠ i, g i j x - u x‖ ≤ η j x) ∧
      TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (fun x ↦ ∑ᶠ i, g i j x) x) atTop Du := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hg0 {i : ι} {x : M} (j : ℕ) (hx : ρ i x = 0) : g i j x = 0 := by
    simpa [hx] using (hg i).norm_sub_le j x
  have hsupp (j : ℕ) (i : ι) : support (g i j) ⊆ support (ρ i) :=
    fun x hx h ↦ hx (hg0 j h)
  -- Near each point, only the functions with indices in one finite set `t` contribute.
  have hloc (x : M) : ∃ (t : Finset ι) (U : Set M), IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ U, ∀ i ∉ t, ρ i z = 0) ∧ ∀ z ∈ U, ∑ i ∈ t, ρ i z = 1 := by
    obtain ⟨U, hU, hfin⟩ := ρ.locallyFinite x
    have h0 : ∀ z ∈ interior U, ∀ i ∉ hfin.toFinset, ρ i z = 0 := fun z hz i hi ↦
      by_contra fun h ↦ hi (hfin.mem_toFinset.2 ⟨z, h, interior_subset hz⟩)
    exact ⟨hfin.toFinset, interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, h0,
      fun z hz ↦ (finsum_eq_sum_of_forall_notMem (h0 z hz)).symm.trans
        (ρ.sum_eq_one (mem_univ z))⟩
  refine ⟨fun j ↦ contMDiff_finsum (fun i ↦ (hg i).contMDiff j)
    (ρ.locallyFinite.subset (hsupp j)), fun j x ↦ ?_, ?_⟩
  · obtain ⟨t, U, -, hxU, ht, h1⟩ := hloc x
    calc ‖∑ᶠ i, g i j x - u x‖ = ‖∑ i ∈ t, (g i j x - ρ i x • u x)‖ := by
          rw [finsum_eq_sum_of_forall_notMem fun i hi ↦ hg0 j (ht x hxU i hi),
            Finset.sum_sub_distrib, ← Finset.sum_smul, h1 x hxU, one_smul]
      _ ≤ ∑ i ∈ t, ρ i x * η j x := norm_sum_le_of_le _ fun i _ ↦ (hg i).norm_sub_le j x
      _ = η j x := by rw [← Finset.sum_mul, h1 x hxU, one_mul]
  · refine tendstoLpLocMFDeriv_of_forall_exists_eqOn hp fun x ↦ ?_
    obtain ⟨t, U, hU, hxU, ht, h1⟩ := hloc x
    refine ⟨U, hU.mem_nhds hxU, _, _, .finsetSum (s := t) fun i _ ↦ (hg i).tendsto, fun z hz ↦
      ⟨?_, fun j ↦ ?_⟩⟩
    · -- The derivatives of the partition of unity add up to zero.
      have hd : ∑ i ∈ t, mvfderiv I (ρ i) z = 0 := by
        rw [← mvfderiv_fun_sum fun i _ ↦ (ρ i).contMDiff.mdifferentiableAt (by simp),
          Filter.EventuallyEq.mvfderiv_eq (f := fun _ ↦ (1 : ℝ))
            (Filter.eventually_of_mem (hU.mem_nhds hz) h1)]
        exact mvfderiv_const 1
      rw [Finset.sum_apply, Finset.sum_add_distrib, ← Finset.sum_smul, h1 z hz, one_smul]
      have hd' : ∑ i ∈ t, (mvfderiv I (ρ i) z).smulRight (u z) = 0 := by
        ext v
        have := congrArg (fun L : TangentSpace I z →L[ℝ] ℝ ↦ L v) hd
        simp only [sum_apply, zero_apply] at this
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
          ← Finset.sum_smul, this, zero_smul, zero_apply]
      rw [hd', add_zero]
    · rw [Finset.sum_apply, ← mvfderiv_fun_sum fun i _ ↦
        ((hg i).contMDiff j).mdifferentiableAt (by simp)]
      exact Filter.EventuallyEq.mvfderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦
        finsum_eq_sum_of_forall_notMem fun i hi ↦ hg0 j (ht y hy i hi))

variable [T2Space M] [SigmaCompactSpace M]

/-- The relative approximation theorem for `1 ≤ p < ∞`. -/
private theorem exists_seq_contMDiff_tendsto_rel_of_one_le (hu : MemW1pLocM I p u)
    (hDu : HasWeakMFDerivFun I u Du) (hcont : Continuous u) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {A V : Set M} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V)
    (huV : ContMDiffOn I 𝓘(ℝ, F) ∞ u V) {ε : ℕ → M → ℝ} (hε : ∀ j, Continuous (ε j))
    (hεpos : ∀ j x, 0 < ε j x) :
    ∃ v : ℕ → M → F, (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (v j)) ∧ (∀ j x, ‖v j x - u x‖ < ε j x) ∧
      TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (v j) x) atTop Du ∧
      ∃ V' : Set M, IsOpen V' ∧ A ⊆ V' ∧ closure V' ⊆ V ∧ ∀ j, EqOn (v j) u V' := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ ↦ u, fun _ x ↦ hM.elim x, fun _ x ↦ hM.elim x,
      tendstoLpLocMFDeriv_of_forall_exists hp fun x ↦ hM.elim x, univ, isOpen_univ,
      subset_univ A, fun x ↦ hM.elim x, fun _ _ _ ↦ rfl⟩
  have := hDu.completeSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V', hV', hAV', hV'V⟩ := normal_exists_closure_subset hA hV hAV
  -- The cover of `M` by `V` and by relatively compact subsets of charts missing `closure V'`.
  choose K hKc hxK hKe using fun x : M ↦
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  let U : Option M → Set M := fun o ↦ o.elim V fun x ↦ interior (K x) \ closure V'
  have hUo : ∀ o, IsOpen (U o)
    | none => hV
    | some x => isOpen_interior.sdiff isClosed_closure
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo fun x _ ↦ by
    by_cases hx : x ∈ closure V'
    · exact mem_iUnion.2 ⟨none, hV'V hx⟩
    · exact mem_iUnion.2 ⟨some x, hxK x, hx⟩
  have hη (j : ℕ) : Continuous fun x ↦ ε j x / 2 := (hε j).div_const 2
  have hηpos (j : ℕ) (x : M) : 0 < ε j x / 2 := half_pos (hεpos j x)
  have hpiece (o : Option M) : ∃ g : ℕ → M → F,
      IsLocalizedApprox I p u Du (ρ o) (fun j x ↦ ε j x / 2) g ∧
        (o = none → g = fun _ x ↦ ρ o x • u x) := by
    cases o with
    | none => exact ⟨_, isLocalizedApprox_of_contMDiffOn hDu hV huV (ρ none).contMDiff
        (ρ.nonneg none) (hρ none) hηpos, fun _ ↦ rfl⟩
    | some x =>
      have hsub : tsupport (ρ (some x)) ⊆ K x :=
        (hρ (some x)).trans (sdiff_subset.trans interior_subset)
      obtain ⟨g, hg⟩ := exists_isLocalizedApprox_of_chart hp hp' hu hDu hcont
        (IsManifold.chart_mem_maximalAtlas x) (ρ (some x)).contMDiff (ρ.nonneg _)
        ((hKc x).of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans (hKe x)) hη hηpos
      exact ⟨g, hg, nofun⟩
  choose g hg hgnone using hpiece
  obtain ⟨hsmooth, hbound, hlim⟩ := exists_seq_of_isLocalizedApprox hp ρ hg
  refine ⟨_, hsmooth, fun j x ↦ (hbound j x).trans_lt (half_lt_self (hεpos j x)), hlim,
    V', hV', hAV', hV'V, fun j x hx ↦ ?_⟩
  -- On `V'` only the member `none` of the partition of unity is nonzero.
  have hρ0 (y : M) : ρ (some y) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    (hρ (some y) h).2 (subset_closure hx)
  have hg0 (o : Option M) (ho : o ≠ none) : g o j x = 0 := by
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    simpa [hρ0 y] using (hg (some y)).norm_sub_le j x
  have h1 : ρ none x = 1 := by
    rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_single _ none]
    intro o ho
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    exact hρ0 y
  simp only [finsum_eq_single _ none hg0, hgnone none rfl, h1, one_smul]

/-- **Relative smooth approximation of continuous Sobolev functions.** Let `p < ∞`, let
`u ∈ W^{1,p}_loc(M; F)` be continuous with weak differential `Du`, and suppose that `u` is smooth on
an open neighbourhood `V` of a closed set `A`. For positive continuous functions `ε j` there are
smooth functions `v j` with `‖v j x - u x‖ < ε j x` at every point, whose differentials converge to
`Du` in `Lᵖ_loc`, and which all agree with `u` on one open neighbourhood `V'` of `A` with closure in
`V`. -/
theorem MemW1pLocM.exists_seq_contMDiff_tendsto_rel (hu : MemW1pLocM I p u)
    (hDu : HasWeakMFDerivFun I u Du) (hcont : Continuous u) (hp : p ≠ ⊤)
    {A V : Set M} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V)
    (huV : ContMDiffOn I 𝓘(ℝ, F) ∞ u V) {ε : ℕ → M → ℝ} (hε : ∀ j, Continuous (ε j))
    (hεpos : ∀ j x, 0 < ε j x) :
    ∃ v : ℕ → M → F, (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (v j)) ∧ (∀ j x, ‖v j x - u x‖ < ε j x) ∧
      TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (v j) x) atTop Du ∧
      ∃ V' : Set M, IsOpen V' ∧ A ⊆ V' ∧ closure V' ⊆ V ∧ ∀ j, EqOn (v j) u V' := by
  rcases le_total 1 p with h1 | h1
  · exact exists_seq_contMDiff_tendsto_rel_of_one_le hu hDu hcont h1 hp hA hV hAV huV hε hεpos
  · obtain ⟨v, hv, hvu, hlim, hrel⟩ := exists_seq_contMDiff_tendsto_rel_of_one_le hu.memW1pLocM_one
      hDu hcont le_rfl ENNReal.one_ne_top hA hV hAV huV hε hεpos
    exact ⟨v, hv, hvu, hlim.mono_exponent h1, hrel⟩

/-- **Smooth approximation of continuous Sobolev functions.** Let `p < ∞` and let
`u ∈ W^{1,p}_loc(M; F)` be continuous with weak differential `Du`. For positive continuous functions
`ε j` there are smooth functions `v j` with `‖v j x - u x‖ < ε j x` at every point, whose
differentials converge to `Du` in `Lᵖ_loc`. -/
theorem MemW1pLocM.exists_seq_contMDiff_tendsto (hu : MemW1pLocM I p u)
    (hDu : HasWeakMFDerivFun I u Du) (hcont : Continuous u) (hp : p ≠ ⊤)
    {ε : ℕ → M → ℝ} (hε : ∀ j, Continuous (ε j)) (hεpos : ∀ j x, 0 < ε j x) :
    ∃ v : ℕ → M → F, (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (v j)) ∧ (∀ j x, ‖v j x - u x‖ < ε j x) ∧
      TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (v j) x) atTop Du := by
  obtain ⟨v, hv, hvu, hlim, -⟩ := hu.exists_seq_contMDiff_tendsto_rel hDu hcont hp
    isClosed_empty isOpen_empty subset_rfl (fun _ hx ↦ hx.elim) hε hεpos
  exact ⟨v, hv, hvu, hlim⟩

/-- **Uniform smooth approximation of continuous Sobolev functions.** Let `p < ∞` and let
`u ∈ W^{1,p}_loc(M; F)` be continuous with weak differential `Du`. There are smooth functions `v j`
converging to `u` uniformly on `M`, whose differentials converge to `Du` in `Lᵖ_loc`. -/
theorem MemW1pLocM.exists_seq_contMDiff_tendstoUniformly (hu : MemW1pLocM I p u)
    (hDu : HasWeakMFDerivFun I u Du) (hcont : Continuous u) (hp : p ≠ ⊤) :
    ∃ v : ℕ → M → F, (∀ j, ContMDiff I 𝓘(ℝ, F) ∞ (v j)) ∧ TendstoUniformly v u atTop ∧
      TendstoLpLocMFDeriv I p (fun j x ↦ mvfderiv I (v j) x) atTop Du := by
  obtain ⟨v, hv, hvu, hlim⟩ := hu.exists_seq_contMDiff_tendsto hDu hcont hp
    (ε := fun j _ ↦ 1 / ((j : ℝ) + 1)) (fun _ ↦ continuous_const) fun j _ ↦ Nat.one_div_pos_of_nat
  refine ⟨v, hv, Metric.tendstoUniformly_iff.2 fun δ hδ ↦ ?_, hlim⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with j hj x
  rw [dist_comm, dist_eq_norm]
  exact (hvu j x).trans hj

end TauCeti
