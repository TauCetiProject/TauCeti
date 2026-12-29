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
public import TauCeti.Geometry.Manifold.VectorBundle.Density
import TauCeti.Geometry.Manifold.Density.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The Riemannian density

A Riemannian metric on a manifold of dimension `m` determines, with no orientation, a rough
density of degree `m`: at each point it is the volume density of the tangent space,
`v ↦ √(det ⟪vᵢ, vⱼ⟫)`, which takes the value `1` on every orthonormal basis. This is the Riemannian
density `ρ_g`, `TauCeti.riemannianDensity`. On an oriented manifold it is the density of the
Riemannian volume form (`TauCeti.toDensity_riemannianVolumeForm`).

In the chart at `α`, read in the reindexed standard model basis, the coefficient of `ρ_g` is the
chart volume density `√(det g)` (`TauCeti.inChartAt_riemannianDensity`). For a `C^n` metric this
coefficient is `C^n`, so `ρ_g` is a `C^n` section of the density line
(`TauCeti.contMDiff_riemannianDensity`) that vanishes nowhere
(`TauCeti.riemannianDensity_ne_zero`); for a smooth metric it is a smooth density section
`TauCeti.riemannianDensitySection`. Consequently, for a continuous Riemannian metric and a
continuous compactly supported function `f`, the density `f ρ_g` is integrable and its integral is
the integral of `f` against the Riemannian volume measure
(`TauCeti.integral_riemannianVolume_eq_integralDensity`): `∫ f d(vol_g) = ∫ f ρ_g`. This holds
without an orientation and on manifolds with boundary.

## Main definitions

* `TauCeti.riemannianDensity I M m`: the Riemannian density of degree `m = dim M`.
* `TauCeti.riemannianDensitySection I M`: for a smooth metric, the Riemannian density as a smooth
  section of the density line.

## Main results

* `TauCeti.riemannianDensity_apply`, `TauCeti.riemannianDensity_apply_orthonormal`: the value
  `√(det ⟪vᵢ, vⱼ⟫)`, which is `1` on orthonormal bases.
* `TauCeti.toDensity_riemannianVolumeForm`: `ρ_g` is the density of the volume form of any
  orientation.
* `TauCeti.inChartAt_riemannianDensity`: in a chart, the coefficient of `ρ_g` is `√(det g)`.
* `TauCeti.integral_riemannianVolume_eq_integralDensity`: `∫ f d(vol_g) = ∫ f ρ_g` for continuous
  compactly supported `f`; for a smooth metric, with the smooth section `ρ_g`, this is
  `TauCeti.integral_riemannianVolume_eq_integralDensity_riemannianDensitySection`.
* `TauCeti.riemannianDensity_ne_zero`: `ρ_g` vanishes nowhere.
* `TauCeti.contMDiff_riemannianDensity`: for a `C^n` metric, `ρ_g` is a `C^n` section of the
  density line `TauCeti.DensityBundle I M`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and the Riemannian density).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff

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

/-- The Riemannian density vanishes nowhere: it takes the value `1` on orthonormal bases. -/
theorem riemannianDensity_ne_zero [FiniteDimensional ℝ E] (x : M) :
    riemannianDensity I M m x ≠ 0 := by
  have := fact_finrank_tangentSpace (𝕜 := ℝ) (I := I) (m := m) x
  intro h
  have h₁ := riemannianDensity_apply_orthonormal (I := I) (M := M) (m := m) x
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr Fact.out))
  rw [h] at h₁
  exact zero_ne_one h₁

section Smooth

-- The Riemannian density of degree `dim M` is a section of the density line `DensityBundle I M`.
local instance : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩

/-- **The Riemannian density is smooth.** For a `C^n` metric, the Riemannian density is a `C^n`
section of the density line `TauCeti.DensityBundle I M`. -/
theorem contMDiff_riemannianDensity {n : ℕ∞ω} [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦
      TotalSpace.mk' ℝ (E := DensityBundle I M) x (riemannianDensity I M (finrank ℝ E) x)) := by
  -- On the preferred local tangent frame at `α`, the Riemannian density is the chart volume
  -- density `√(det g)`, which is `C^n` on the base set of the chart.
  refine CharDensity.contMDiff_section_iff.2 fun α ↦ ?_
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) α)
  refine ContMDiffAt.congr_of_eventuallyEq
    ((contMDiffOn_chartVolumeDensity (I := I) (n := n) α).contMDiffAt hU) ?_
  filter_upwards [hU] with x hx
  have hbasis : (fun i ↦ (trivializationAt E (TangentSpace I) α).symm x (finBasis ℝ E i)) =
      ⇑((trivializationAt E (TangentSpace I) α).basisAt (finBasis ℝ E) hx) := by
    funext i
    rw [TauCeti.Manifold.basisAt_apply, Bundle.Trivialization.symmL_apply _ hx]
  have hgram : Matrix.gram ℝ ((trivializationAt E (TangentSpace I) α).basisAt
      (finBasis ℝ E) hx) = Riemannian.Tensor.chartGramMatrix (I := I) α x := by
    simpa using Riemannian.Tensor.gram_basisAt_finBasis_reindex (Equiv.refl _) α hx
  rw [hbasis, riemannianDensity_apply, hgram, chartVolumeDensity_def]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- For a smooth metric, the Riemannian density `ρ_g` of degree `dim M`, as a smooth section of the
density line `TauCeti.DensityBundle I M`. -/
def riemannianDensitySection : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯ :=
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  ⟨fun x ↦ riemannianDensity I M (finrank ℝ E) x, contMDiff_riemannianDensity⟩

/-- The smooth Riemannian density section evaluates to the Riemannian density. -/
@[simp]
theorem riemannianDensitySection_apply (x : M) :
    riemannianDensitySection I M x = riemannianDensity I M (finrank ℝ E) x :=
  (rfl)

/-- The smooth Riemannian density section vanishes nowhere. -/
theorem riemannianDensitySection_ne_zero (x : M) : riemannianDensitySection I M x ≠ 0 :=
  riemannianDensity_ne_zero x

end Smooth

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
  refine (finBasisOfFinrankEq ℝ (TangentSpace I x) Fact.out).charDensity_ext ?_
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

section SmoothIntegral

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

-- A smooth Riemannian metric is continuous.
local instance instIsContinuousRiemannianBundleTangentSpaceVolumeDensity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **The Riemannian volume is the measure of the Riemannian density section.** For a smooth
metric, the integral of a continuous compactly supported function `f` against the Riemannian volume
measure is the integral of the density `f ρ_g`, for the smooth section `ρ_g` of the density line
given by the Riemannian density (`TauCeti.riemannianDensitySection`). -/
theorem integral_riemannianVolume_eq_integralDensity_riemannianDensitySection {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ x, f x ∂riemannianVolume I M =
      integralDensity (fun x ↦ f x • riemannianDensitySection I M x) := by
  -- The Riemannian density section has degree `dim M`.
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  rw [integral_riemannianVolume_eq_integralDensity (m := finrank ℝ E) hf hc]
  simp

end SmoothIntegral

end TauCeti
