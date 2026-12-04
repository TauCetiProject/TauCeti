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
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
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

/-- The Riemannian density is the absolute value of the Riemannian volume form of any
orientation. -/
theorem riemannianDensity_apply_eq_abs_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin m)) (x : M) (v : Fin m → TangentSpace I x) :
    riemannianDensity I M m x v = |riemannianVolumeForm o x v| := by
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  rw [riemannianVolumeForm_apply]
  exact volumeDensity_apply_eq_abs_volumeForm _ v

omit [Fact (finrank ℝ E = m)] in
/-- The Riemannian Jacobian is the oriented volume of the image of the basis when this
volume is nonnegative. -/
theorem riemannianJacobian_eq_riemannianVolumeForm_of_nonneg
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Manifold.Orientation I M (Fin m)) (b : Basis (Fin m) ℝ F) (f : F → M) (x : F)
    (hx : 0 ≤ riemannianVolumeForm o (f x) (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i))) :
    riemannianJacobian (I := I) b f x =
      riemannianVolumeForm o (f x) (fun i ↦ mfderiv 𝓘(ℝ, F) I f x (b i)) := by
  let : Fact (finrank ℝ E = m) := ⟨o.card_eq.symm.trans (Fintype.card_fin m)⟩
  rw [← abs_of_nonneg hx, ← riemannianDensity_apply_eq_abs_riemannianVolumeForm o,
    riemannianDensity_apply, riemannianJacobian_eq_sqrt_det_gram]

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
  have hframe := funext
    (Riemannian.Tensor.mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame σ α hy)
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
  let σ : Fin (finrank ℝ E) ≃ Fin m := finCongr Fact.out
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine integral_eq_integralDensity_of_forall_setIntegral_eq ((finBasis ℝ E).reindex σ) hf hc
    (integrableDensity_smul_riemannianDensity hf hc) fun α s hs hsub ↦ ?_
  rw [setIntegral_riemannianVolume_of_subset (by simpa only [extChartAt_source] using hsub) hs,
    Basis.addHaar_reindex]
  refine setIntegral_congr_fun (hs.image_extChartAt α hsub) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inChartAt_riemannianDensity σ α ((extChartAt I α).map_source (hsub hx))]
  exact mul_comm _ _

end Integral

end TauCeti
