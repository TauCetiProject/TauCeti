/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.PolarCompatible

/-!
# An almost complex structure read in a chart

Let `J₀` be a smooth almost complex structure on a manifold `M`. This file reads `J₀` in the chart
`φ` of `M` at a point `q`, written in linear coordinates `L : E ≃L[ℝ] W`
(`TauCeti.SmoothAlmostComplexStructure.chartStructure`), and collects what the localization
arguments of Gromov compactness use about it.

* The structure read in the chart squares to `-1` and is smooth on the chart target
  (`TauCeti.SmoothAlmostComplexStructure.chartStructure_apply_apply`,
  `TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartStructure`).
* For suitable linear coordinates `L` on a Euclidean space, its value at the image of `q` is an
  orthogonal complex structure `J_c`, and on a closed ball about that point it is bounded and tamed
  with constant `1 / 2` by the constant form `⟪J_c ·, ·⟫`
  (`TauCeti.SmoothAlmostComplexStructure.exists_chartStructure_tames`).
* A `J₀`-holomorphic map `u`, read in the chart and in the complex coordinate of its domain, solves
  `∂ₜv = J(v) ∂ₛv` for the structure `J` read in the chart
  (`TauCeti.SmoothTwoForm.contDiffAt_and_fderiv_I_eq_chartStructure`).
* On a compact set of coordinates inside the chart, the energy density `ρ` of a `J₀`-holomorphic
  map and the squared derivative `‖∂ₛ(L ∘ φ ∘ u)‖²` of its coordinate expression bound each other
  up to constant factors
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_fderiv_chart_sq_le`).
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

/-- **Operators near an orthogonal complex structure are tamed.** An operator `T` within `1 / 2`
of an orthogonal complex structure `J` is tamed with constant `1 / 2` by the symplectic form
`⟪J ·, ·⟫`, since `⟪J v, T v⟫ = ‖v‖² + ⟪J v, (T - J) v⟫`. -/
theorem half_mul_norm_sq_le_symplecticForm_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {T T₀ : V →L[ℝ] V} (hT₀ : ∀ v, T₀ v = J v) (hT : ‖T - T₀‖ ≤ 1 / 2) (v : V) :
    1 / 2 * ‖v‖ ^ 2 ≤ J.symplecticForm hJ v (T v) := by
  have hJv : ‖J v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hJ]
  have herr : |⟪J v, (T - T₀) v⟫| ≤ ‖v‖ * (1 / 2 * ‖v‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hJv]
    gcongr
    exact ((T - T₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hsplit : J.symplecticForm hJ v (T v) = ‖v‖ ^ 2 + ⟪J v, (T - T₀) v⟫ := by
    rw [symplecticForm_apply, sub_apply, hT₀, inner_sub_right, hJ, real_inner_self_eq_norm_sq]
    ring
  rw [hsplit]
  nlinarith [neg_abs_le ⟪J v, (T - T₀) v⟫]

end TauCeti.AlmostComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- The structure `J₀` read in the chart of `M` at `q`, at the chart coordinate `L⁻¹ y`, and
written in the linear coordinates `L : E ≃L[ℝ] W`. Outside the chart, that is when
`L⁻¹ y ∉ (extChartAt I q).target`, the value is junk. -/
def chartStructure (J₀ : SmoothAlmostComplexStructure I M) (q : M) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) (y : W) : W →L[ℝ] W :=
  (L : E →L[ℝ] W) ∘L Floer.almostComplexInChartAt I q
    (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) ∘L (L.symm : W →L[ℝ] E)

section ChartStructure

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W)

/-- The structure read in the chart, applied to a vector. -/
theorem chartStructure_apply (y v : W) :
    J₀.chartStructure q L y v = L (Floer.almostComplexInChartAt I q
      (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) (L.symm v)) :=
  (rfl)

/-- Inside the chart, the structure read in the chart squares to `-1`. -/
theorem chartStructure_apply_apply {y : W} (hy : L.symm y ∈ (extChartAt I q).target) (v : W) :
    J₀.chartStructure q L y (J₀.chartStructure q L y v) = -v := by
  simp only [chartStructure_apply, L.symm_apply_apply,
    Floer.almostComplexInChartAt_apply_apply hy, map_neg, L.apply_symm_apply]

/-- The structure read in the chart is smooth on the chart target. -/
theorem contDiffOn_chartStructure {n : ℕ∞} :
    ContDiffOn ℝ n (J₀.chartStructure q L) (L.symm ⁻¹' (extChartAt I q).target) :=
  (contDiffOn_const.clm_comp (((Floer.contDiffOn_almostComplexInChartAt_const J₀ q
    (Q := ℝ × ℝ) (n := n)).comp ((contDiff_const.prodMk contDiff_id).comp
      L.symm.contDiff).contDiffOn fun _ hy ↦ ⟨mem_univ _, hy⟩))).clm_comp contDiffOn_const

end ChartStructure

/-- **A chart in which `J₀` is tamed by a constant form.** Around every point `q` of a manifold,
the structure `J₀`, read in the chart at `q` and in suitable linear coordinates `L` on a Euclidean
space, is at the image of `q` an orthogonal complex structure `J_c`. On a closed ball about that
point, inside the chart, it is bounded and tamed with constant `1 / 2` by the constant form
`⟪J_c ·, ·⟫`. -/
theorem exists_chartStructure_tames [I.Boundaryless]
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) :
    ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r B : ℝ), 0 < r ∧
      closedBall (L (extChartAt I q q)) r ⊆ L.symm ⁻¹' (extChartAt I q).target ∧
      (∀ y ∈ closedBall (L (extChartAt I q q)) r, ‖J₀.chartStructure q L y‖ ≤ B) ∧
      ∀ y ∈ closedBall (L (extChartAt I q q)) r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJc v (J₀.chartStructure q L y v) := by
  set φ := extChartAt I q
  have hq : φ q ∈ φ.target := mem_extChartAt_target q
  let A : AlmostComplexStructure E :=
    ⟨(Floer.almostComplexInChartAt I q (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x)
      (0, φ q)).toLinearMap, LinearMap.ext fun v ↦ by
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.neg_apply,
          LinearMap.id_apply] using Floer.almostComplexInChartAt_apply_apply hq (0 : ℝ × ℝ) v⟩
  obtain ⟨Jc, hJc, L, hL⟩ := A.exists_continuousLinearEquiv_euclideanSpace_conj
  set f := J₀.chartStructure q L
  set y₀ := L (φ q)
  -- At `y₀` the structure in the chart is `J_c`.
  have hcenter (v) : f y₀ v = Jc v := by
    rw [chartStructure_apply, L.symm_apply_apply]
    -- `A` is, by definition, the structure read in the chart at `φ q`.
    exact (hL (L.symm v)).trans (by rw [L.apply_symm_apply])
  have hopen : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hy₀ : y₀ ∈ L.symm ⁻¹' φ.target := by simpa [y₀] using hq
  have hcont : ContinuousAt f y₀ :=
    (contDiffOn_chartStructure J₀ q L (n := 0)).continuousOn.continuousAt (hopen.mem_nhds hy₀)
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ L.symm ⁻¹' φ.target ∧ dist (f y) (f y₀) < 1 / 2 :=
    Filter.Eventually.and (hopen.mem_nhds hy₀) (Metric.tendsto_nhds.1 hcont (1 / 2) one_half_pos)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨Jc, hJc, L, r, ‖f y₀‖ + 1, hr, fun y hy ↦ (hsub hy).1, fun y hy ↦ ?_,
    fun y hy v ↦ ?_⟩
  · have h := (hsub hy).2
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (f y) (f y₀)]
  · have h := (hsub hy).2
    rw [dist_eq_norm] at h
    exact AlmostComplexStructure.half_mul_norm_sq_le_symplecticForm_apply hJc hcenter h.le v

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

open SmoothAlmostComplexStructure

omit [FiniteDimensional ℝ E] in
/-- **A pseudoholomorphic map read in a chart, in the complex coordinate.** Let `u` be `C³` and
`J₀`-holomorphic on an open set `U` of `ℝ × ℝ`, and let `w ∈ ℂ` have real coordinates in `U`, with
`u` there in the source of the chart at `q`. Then the coordinate expression
`v = L ∘ φ ∘ u ∘ equivRealProdCLM` of `u`, for the chart `φ` at `q` and linear coordinates `L`, is
`C³` at `w` and solves `∂ₜv = J(v) ∂ₛv` there, for the structure `J = chartStructure J₀ q L`. -/
theorem contDiffAt_and_fderiv_I_eq_chartStructure [FiniteDimensional ℝ E] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W) {u : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    {w : ℂ} (hw : equivRealProdCLM w ∈ U) (hwq : u (equivRealProdCLM w) ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 3 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w ∧
      fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w Complex.I =
        chartStructure J₀ q L (L (extChartAt I q (u (equivRealProdCLM w))))
          (fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1) := by
  set U' := U ∩ u ⁻¹' (extChartAt I q).source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source q)
  obtain ⟨hcd, heq⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ x ↦ J₀.almostComplexStructureAt x) hU'
    (hu.mono inter_subset_left) (by norm_num) (fun _ hz ↦ hz.2) fun z hz ↦ hhol z hz.1
  have hzU' : equivRealProdCLM w ∈ U' := ⟨hw, hwq⟩
  have hcomp : (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) =
      (L ∘ (extChartAt I q ∘ u)) ∘ equivRealProdCLM := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (L.contDiff.contDiffAt.comp _ (hcd.contDiffAt (hU'.mem_nhds hzU'))).comp w
      equivRealProdCLM.contDiff.contDiffAt
  · have h := heq _ hzU'
    simp only [hamiltonianOneFormInChartAt_stdComplexLineReal,
      hamiltonianOneFormInChartAt_stdComplexLineImag, hamiltonianVectorFieldInChartAt_zero,
      Pi.zero_apply, sub_zero] at h
    rw [hcomp, fderiv_comp_equivRealProdCLM_I, fderiv_comp_equivRealProdCLM_one, L.comp_fderiv,
      chartStructure_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    -- The structure read in the chart does not depend on the domain point.
    rw [Function.comp_apply, Floer.almostComplexInChartAt_const _ _ (0 : ℝ × ℝ)] at h
    exact congrArg L h

/-- **The energy density in a chart.** On a compact set `K` of linear coordinates `L` inside the
chart `φ` at `q`, the energy density `ρ` of a `J₀`-holomorphic map `u` and the squared derivative
`‖∂ₛ(L ∘ φ ∘ u)‖²` of its coordinate expression bound each other up to constant factors. -/
theorem IsNondegenerate.exists_pos_forall_mul_norm_fderiv_chart_sq_le
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (q : M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) {K : Set W}
    (hK : IsCompact K) (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) :
    ∃ c > 0, ∃ C ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, u z ∈ (extChartAt I q).source →
      L (extChartAt I q (u z)) ∈ K → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap →
      c * ‖fderiv ℝ (fun z ↦ L (extChartAt I q (u z))) z stdComplexLineReal‖ ^ 2 ≤
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z ∧
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z ≤
          C * ‖fderiv ℝ (fun z ↦ L (extChartAt I q (u z))) z stdComplexLineReal‖ ^ 2 := by
  set φ := extChartAt I q
  set KE := L.symm '' K
  have hKEt : KE ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKt hy
  -- In the chart, `ρ = ω(ξ, J ξ)` for the tangent coordinate `ξ = ∂ₛ(φ ∘ u)`.
  obtain ⟨c, hc, C, hcC⟩ := hω.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq
    (J := fun (_ : Unit) x ↦ J₀.almostComplexStructureAt x) q isCompact_univ
    (hK.image L.symm.continuous) hKEt
    ((Floer.contDiffOn_almostComplexInChartAt_const J₀ q (Q := Unit) (n := 0)).continuousOn.mono
      (prod_mono subset_rfl hKEt)) fun _ _ _ _ ↦ hJ₀ _
  set nL := ‖(L : E →L[ℝ] W)‖
  set nLs := ‖(L.symm : W →L[ℝ] E)‖
  refine ⟨c / (nL ^ 2 + 1), by positivity, max C 0 * nLs ^ 2, by positivity,
    fun u z hus huK hu h ↦ ?_⟩
  set ξ := fderiv ℝ (φ ∘ u) z stdComplexLineReal
  have hξ : fderiv ℝ (fun z ↦ L (φ (u z))) z stdComplexLineReal = L ξ := by
    -- `ContinuousLinearEquiv.comp_fderiv` is stated for the composition `L ∘ (φ ∘ u)`.
    have hcomp : (fun z ↦ L (φ (u z))) = L ∘ (φ ∘ u) := rfl
    rw [hcomp, L.comp_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hyE : φ (u z) ∈ KE := ⟨L (φ (u z)), huK, L.symm_apply_apply _⟩
  have hρ := ω.floerEnergyDensity_eq_inChartAt (J := fun _ x ↦ J₀.almostComplexStructureAt x) hu
    hus h
  simp only [hamiltonianVectorFieldInChartAt_zero, Pi.zero_apply, sub_zero] at hρ
  rw [ω.inChartAt_apply_almostComplexInChartAt (hKEt hyE) z ξ] at hρ
  obtain ⟨hlow, hup⟩ := hcC () (mem_univ _) _ hyE ξ
  rw [← hρ] at hlow hup
  rw [hξ]
  have hLξ : ‖L ξ‖ ≤ nL * ‖ξ‖ := (L : E →L[ℝ] W).le_opNorm ξ
  have hξL : ‖ξ‖ ≤ nLs * ‖L ξ‖ := by
    simpa using (L.symm : W →L[ℝ] E).le_opNorm (L ξ)
  refine ⟨?_, ?_⟩
  · calc c / (nL ^ 2 + 1) * ‖L ξ‖ ^ 2 ≤ c / (nL ^ 2 + 1) * (nL ^ 2 * ‖ξ‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hLξ 2
      _ ≤ c * ‖ξ‖ ^ 2 := by
          rw [← mul_assoc]
          gcongr
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := hlow
  · calc _ ≤ C * ‖ξ‖ ^ 2 := hup
      _ ≤ max C 0 * ‖ξ‖ ^ 2 := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (nLs ^ 2 * ‖L ξ‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hξL 2
      _ = _ := by ring

end TauCeti.SmoothTwoForm
