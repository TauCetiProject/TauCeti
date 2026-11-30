/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Density
public import TauCeti.Geometry.Manifold.Density.Integral
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.Density.Regularity

/-!
# The Riemannian density

A Riemannian metric on a manifold of dimension `m` determines, with no orientation, a rough
density of degree `m`: at each point it is the volume density of the tangent space,
`v ↦ √(det ⟪vᵢ, vⱼ⟫)`, which takes the value `1` on every orthonormal basis. This is the Riemannian
density `ρ_g`, `TauCeti.riemannianDensity`. On an oriented manifold it is the density of the
Riemannian volume form (`TauCeti.toDensity_riemannianVolumeForm`).

In the chart at `α`, read in the reindexed standard model basis, the coefficient of `ρ_g` is the
chart volume density `√(det g)` (`TauCeti.inChartAt_riemannianDensity`). Consequently, for a
continuous Riemannian metric and a continuous compactly supported function `f`, the density
`f ρ_g` is integrable and its integral is the integral of `f` against the Riemannian volume
measure (`TauCeti.integral_riemannianVolume_eq_integralDensity`):
`∫ f d(vol_g) = ∫ f ρ_g`. This holds without an orientation and on manifolds with boundary.

## Main definitions

* `TauCeti.riemannianDensity I M m`: the Riemannian density of degree `m = dim M`.

## Main results

* `TauCeti.riemannianDensity_apply`, `TauCeti.riemannianDensity_apply_orthonormal`: the value
  `√(det ⟪vᵢ, vⱼ⟫)`, which is `1` on orthonormal bases.
* `TauCeti.toDensity_riemannianVolumeForm`: `ρ_g` is the density of the volume form of any
  orientation.
* `TauCeti.mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame`: the derivative of
  the inverse chart sends the reindexed standard model basis to the coordinate frame.
* `TauCeti.inChartAt_riemannianDensity`: in a chart, the coefficient of `ρ_g` is `√(det g)`.
* `TauCeti.integral_riemannianVolume_eq_integralDensity`: `∫ f d(vol_g) = ∫ f ρ_g` for continuous
  compactly supported `f`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and the Riemannian density).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {m : ℕ} [Fact (finrank ℝ E = m)]

variable (I M m) in
/-- The Riemannian density: at each point, the volume density `v ↦ √(det ⟪vᵢ, vⱼ⟫)` of the tangent
space, which takes the value `1` on every orthonormal basis. -/
def riemannianDensity : RoughDensity I M m := fun x ↦
  haveI := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity (TangentSpace I x) m

/-- The Riemannian density of `v` is the square root of the Gram determinant of `v`. -/
theorem riemannianDensity_apply (x : M) (v : Fin m → TangentSpace I x) :
    riemannianDensity I M m x v = √(Matrix.gram ℝ v).det :=
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity_apply v

/-- The Riemannian density is nonnegative. -/
theorem riemannianDensity_apply_nonneg (x : M) (v : Fin m → TangentSpace I x) :
    0 ≤ riemannianDensity I M m x v :=
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity_apply_nonneg v

/-- The Riemannian density takes the value `1` on every orthonormal basis of a tangent space. -/
@[simp]
theorem riemannianDensity_apply_orthonormal (x : M)
    (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x)) :
    riemannianDensity I M m x b = 1 :=
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  volumeDensity_apply_orthonormal b

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
/-- In the chart at `α`, the derivative of the inverse chart sends the reindexed standard model
basis to the coordinate frame. -/
theorem mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame {ι : Type*}
    (σ : Fin (finrank ℝ E) ≃ ι) (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) (i : ι) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) y ((finBasis ℝ E).reindex σ i) =
      Riemannian.Tensor.chartLocalFrame (I := I) α (σ.symm i) ((extChartAt I α).symm y) := by
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hx,
    (extChartAt I α).right_inv hy, Module.Basis.reindex_apply]
  -- The two sides differ only in the base point named in the type of the tangent space.
  rfl

/-- The Riemannian density is the absolute value of the Riemannian volume form of any
orientation. -/
theorem riemannianDensity_apply_eq_abs_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin m)) (x : M) (v : Fin m → TangentSpace I x) :
    riemannianDensity I M m x v = |riemannianVolumeForm o x v| := by
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  rw [riemannianVolumeForm_apply]
  exact volumeDensity_apply_eq_abs_volumeForm _ v

/-- On an oriented manifold the Riemannian density is the density of the Riemannian volume
form. -/
@[simp]
theorem toDensity_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m)) :
    (riemannianVolumeForm o).toDensity o = riemannianDensity I M m := by
  funext x
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  -- At `x` this is `toDensity_volumeForm` for the tangent orientation, compared on a basis.
  refine (finBasisOfFinrankEq ℝ (TangentSpace I x) Fact.out).density_ext ?_
  rw [RoughForm.toDensity_apply_basis, riemannianVolumeForm_apply,
    ← AlternatingMap.toDensity_apply_basis, toDensity_volumeForm, volumeDensity_apply,
    riemannianDensity_apply]

/-- **The Riemannian density in a chart.** In the chart at `α` and the reindexed standard model
basis, the coefficient of the Riemannian density is the chart volume density `√(det g)`. -/
theorem inChartAt_riemannianDensity (σ : Fin (finrank ℝ E) ≃ Fin m) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    (riemannianDensity I M m).inChartAt ((finBasis ℝ E).reindex σ) α y =
      chartVolumeDensity (I := I) α ((extChartAt I α).symm y) := by
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have hx' : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hframe := funext (mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame σ α hy)
  have hbasis : (fun i ↦
        Riemannian.Tensor.chartLocalFrame (I := I) α (σ.symm i) ((extChartAt I α).symm y)) =
      (trivializationAt E (TangentSpace I) α).basisAt ((finBasis ℝ E).reindex σ) hx' :=
    (Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame σ α hx').symm
  rw [RoughDensity.inChartAt_of_mem_target _ _ α hy, hframe, hbasis, riemannianDensity_apply,
    Riemannian.Tensor.gram_basisAt_finBasis_reindex σ α hx', Matrix.det_submatrix_equiv_self,
    chartVolumeDensity_def]

section Integral

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a continuous metric, `f ρ_g` is an integrable density for every continuous compactly
supported function `f`. -/
theorem integrableDensity_smul_riemannianDensity {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    IntegrableDensity (fun x ↦ f x • riemannianDensity I M m x) := by
  let σ : Fin (finrank ℝ E) ≃ Fin m := finCongr Fact.out
  refine RoughDensity.integrableDensity_of_continuousOn_inChartAt ((finBasis ℝ E).reindex σ)
    (fun α ↦ ?_) (hc.of_isClosed_subset (isClosed_tsupport _) ?_)
  · refine ((hf.comp_continuousOn (continuousOn_extChartAt_symm α)).mul
      (continuousOn_chartVolumeDensity_extChartAt_symm α)).congr fun y hy ↦ ?_
    rw [RoughDensity.inChartAt_fun_smul, inChartAt_riemannianDensity σ α hy,
      Pi.mul_apply, Function.comp_apply]
  · -- `simp` leaves the zero of the fibre at `x` against the value at `x` of the zero density.
    exact closure_mono fun x hx ↦ Function.mem_support.2 fun h ↦ hx (by simp [h]; rfl)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Integration against the Riemannian measure is integration of the Riemannian density.** On a
manifold of any dimension, possibly with boundary and with no orientation, with a continuous
Riemannian metric, the integral of a continuous compactly supported function `f` against the
Riemannian volume measure is the integral of the density `f ρ_g`: `∫ f d(vol_g) = ∫ f ρ_g`. -/
theorem integral_riemannianVolume_eq_integralDensity {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∫ x, f x ∂riemannianVolume I M =
      integralDensity (fun x ↦ f x • riemannianDensity I M m x) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  let σ : Fin (finrank ℝ E) ≃ Fin m := finCongr Fact.out
  set b := (finBasis ℝ E).reindex σ
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hi := integrableDensity_smul_riemannianDensity (I := I) (m := m) hf hc
  -- Compute both integrals on the disjointed pieces of a chart cover of the support of `f`.
  obtain ⟨n, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hc
  have hpiece (i : Fin n) : disjointed u i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hmeas (i : Fin n) : MeasurableSet (disjointed u i) := by
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hu j).1.measurableSet)
  have hsupp : {x | f x • riemannianDensity I M m x ≠ 0} ⊆ ⋃ i, u i := fun x hx ↦
    hcover (subset_tsupport _ fun h ↦ hx (by simp [h]))
  rw [integralDensity_eq_sum_disjointed_chart_integrals hi b α u
      (fun i ↦ (hu i).1.isChartMeasurable) (fun i ↦ (hu i).2.1) hsupp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, disjointed u i) fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by rw [iUnion_disjointed]; exact hcover h),
    integral_iUnion_fintype hmeas (disjoint_disjointed u)
      fun i ↦ (hf.integrable_of_hasCompactSupport hc).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_riemannianVolume_of_subset (by simpa only [extChartAt_source] using hpiece i)
    (hmeas i), Basis.addHaar_reindex]
  refine setIntegral_congr_fun ((hmeas i).image_extChartAt (α i) (hpiece i)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [RoughDensity.inChartAt_fun_smul,
    inChartAt_riemannianDensity σ (α i) ((extChartAt I (α i)).map_source (hpiece i hx))]
  exact mul_comm _ _

end Integral

end TauCeti
