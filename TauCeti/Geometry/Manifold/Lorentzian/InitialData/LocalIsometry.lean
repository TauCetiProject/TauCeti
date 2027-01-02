/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.InitialData.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent

/-!
# Local isometries of initial data sets

A *local isometry* of initial data sets `f : (M, g, k) → (N, g', k')` is a local isometry of the
Riemannian metrics with `f^* k' = k`. All the quantities attached to an initial data set are natural
under such maps: `tr k' ∘ f = tr k`, `|k'|² ∘ f = |k|²`, `μ' ∘ f = μ` and `f^* J' = J`. In
particular isometric initial data sets satisfy the vacuum constraint equations, or the dominant
energy condition, together.

## Main definitions and results

* `TauCeti.InitialDataSet.IsLocalIsometry`: local isometries of initial data sets, with
  `InitialDataSet.IsLocalIsometry.id` and `InitialDataSet.IsLocalIsometry.comp`.
* `InitialDataSet.IsLocalIsometry.energyDensity_map`,
  `InitialDataSet.IsLocalIsometry.momentumDensity_mfderiv`: naturality of the densities, that is of
  the constraint map.
* `InitialDataSet.IsLocalIsometry.isVacuum_iff`,
  `InitialDataSet.IsLocalIsometry.dominantEnergyCondition_iff`, and likewise `isTimeSymmetric_iff`,
  `isMaximal_iff` and `isCMC_iff`: for a surjective local isometry, the source satisfies these
  conditions exactly when the target does.
-/

public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.InitialDataSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A map `f : M → N` is a **local isometry of initial data sets** from `(g, k)` to `(g', k')` if it
is smooth with invertible differentials, `f^* g' = g` and `f^* k' = k`. -/
structure IsLocalIsometry (D : InitialDataSet I M) (D' : InitialDataSet J N) (f : M → N) : Prop
    extends D.metric.toNondegenerateMetric.IsLocalIsometry D'.metric.toNondegenerateMetric f where
  /-- A local isometry of initial data sets pulls the 2-tensor of the target back to the 2-tensor of
  the source. -/
  secondFundamentalForm_mfderiv (x : M) (v w : TangentSpace I x) :
    D'.secondFundamentalForm (f x) (mfderiv I J f x v) (mfderiv I J f x w) =
      D.secondFundamentalForm x v w

namespace IsLocalIsometry

variable {D : InitialDataSet I M} {D' : InitialDataSet J N} {f : M → N}

variable (D) in
/-- The identity is a local isometry of initial data sets. -/
protected theorem id : D.IsLocalIsometry D id where
  toIsLocalIsometry := .id _
  secondFundamentalForm_mfderiv x v w := by
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- The composite of two local isometries of initial data sets is a local isometry. -/
protected theorem comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    {D'' : InitialDataSet K P} {f' : N → P} (hf' : D'.IsLocalIsometry D'' f')
    (hf : D.IsLocalIsometry D' f) : D.IsLocalIsometry D'' (f' ∘ f) where
  toIsLocalIsometry := hf'.toIsLocalIsometry.comp hf.toIsLocalIsometry
  secondFundamentalForm_mfderiv x v w := by
    rw [mfderiv_comp_apply x (hf'.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp_apply x (hf'.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)), Function.comp_apply,
      hf'.secondFundamentalForm_mfderiv, hf.secondFundamentalForm_mfderiv]

/-- The source of a local isometry into time-symmetric data is time-symmetric. -/
theorem isTimeSymmetric (hf : D.IsLocalIsometry D' f) (h : D'.IsTimeSymmetric) :
    D.IsTimeSymmetric := by
  rw [isTimeSymmetric_def] at h ⊢
  intro x
  ext v w
  simp [← hf.secondFundamentalForm_mfderiv, h]

/-- For a surjective local isometry of initial data sets, for example an isometry or a covering, the
source is time-symmetric exactly when the target is. -/
theorem isTimeSymmetric_iff (hf : D.IsLocalIsometry D' f) (hsurj : Function.Surjective f) :
    D.IsTimeSymmetric ↔ D'.IsTimeSymmetric := by
  refine ⟨fun h ↦ ?_, hf.isTimeSymmetric⟩
  rw [isTimeSymmetric_def] at h ⊢
  refine hsurj.forall.2 fun x ↦ ?_
  ext v w
  obtain ⟨v, rfl⟩ := (hf.isInvertible_mfderiv x).surjective v
  obtain ⟨w, rfl⟩ := (hf.isInvertible_mfderiv x).surjective w
  simp [hf.secondFundamentalForm_mfderiv, h]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A local isometry of initial data sets preserves the mean curvature. -/
theorem meanCurvature_map (hf : D.IsLocalIsometry D' f) (x : M) :
    D'.meanCurvature (f x) = D.meanCurvature x := by
  rw [meanCurvature_def, meanCurvature_def]
  exact hf.traceOf_map x fun v w ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hf.secondFundamentalForm_mfderiv x v w

/-- A local isometry of initial data sets preserves the squared norm `|k|²`. -/
theorem normSqSecondFundamentalForm_map (hf : D.IsLocalIsometry D' f) (x : M) :
    D'.normSqSecondFundamentalForm (f x) = D.normSqSecondFundamentalForm x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨D'.metric.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry I J f :=
    (D.metric.isLocalIsometry_toNondegenerateMetric_iff D'.metric).1 hf.toIsLocalIsometry
  obtain ⟨e, he⟩ := hiso.exists_linearIsometryEquiv_eq_mfderiv x
  rw [normSqSecondFundamentalForm_def, normSqSecondFundamentalForm_def]
  refine (ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_of_linearIsometryEquiv_of_norm_eq
    _ _ e e fun v w ↦ ?_).symm
  rw [he, he, hf.secondFundamentalForm_mfderiv]

/-- The source of a local isometry into maximal data is maximal. -/
theorem isMaximal (hf : D.IsLocalIsometry D' f) (h : D'.IsMaximal) : D.IsMaximal :=
  D.isMaximal_def.2 fun x ↦ (hf.meanCurvature_map x).symm.trans (D'.isMaximal_def.1 h (f x))

/-- The source of a local isometry into data of constant mean curvature has constant mean
curvature. -/
theorem isCMC (hf : D.IsLocalIsometry D' f) (h : D'.IsCMC) : D.IsCMC :=
  D.isCMC_def.2 <| (D'.isCMC_def.1 h).imp fun _ hτ x ↦
    (hf.meanCurvature_map x).symm.trans (hτ (f x))

/-- For a surjective local isometry of initial data sets, for example an isometry or a covering, the
source is maximal exactly when the target is. -/
theorem isMaximal_iff (hf : D.IsLocalIsometry D' f) (hsurj : Function.Surjective f) :
    D.IsMaximal ↔ D'.IsMaximal := by
  simp only [isMaximal_def, hsurj.forall, hf.meanCurvature_map]

/-- For a surjective local isometry of initial data sets, for example an isometry or a covering, the
source has constant mean curvature exactly when the target does. -/
theorem isCMC_iff (hf : D.IsLocalIsometry D' f) (hsurj : Function.Surjective f) :
    D.IsCMC ↔ D'.IsCMC := by
  simp only [isCMC_def, hsurj.forall, hf.meanCurvature_map]

variable [T2Space M] [T2Space N]

/-- A local isometry of initial data sets preserves the energy density. -/
theorem energyDensity_map (hf : D.IsLocalIsometry D' f) (x : M) :
    D'.energyDensity (f x) = D.energyDensity x := by
  have hg := D.metric.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp)
  have hg' := D'.metric.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp)
  rw [energyDensity_eq, energyDensity_eq, hf.meanCurvature_map, hf.normSqSecondFundamentalForm_map,
    ← D.metric.scalarCurvature_toNondegenerateMetric _ hg,
    ← D'.metric.scalarCurvature_toNondegenerateMetric _ hg', hf.scalarCurvature_map hg hg']

/-- A local isometry of initial data sets pulls the momentum density of the target back to the
momentum density of the source. -/
theorem momentumDensity_mfderiv (hf : D.IsLocalIsometry D' f) (x : M) (v : TangentSpace I x) :
    D'.momentumDensity (f x) (mfderiv I J f x v) = D.momentumDensity x v := by
  have hH : D.meanCurvature = D'.meanCurvature ∘ f := funext fun y ↦ (hf.meanCurvature_map y).symm
  rw [momentumDensity_eq, momentumDensity_eq, sub_apply, sub_apply, hH,
    mvfderiv_comp_apply x (D'.contMDiff_meanCurvature.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)),
    hf.divergenceBilinearTensor_mfderiv
      (D.metric.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp))
      (D'.metric.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp))
      (.of_forall hf.secondFundamentalForm_mfderiv)
      D'.mdifferentiableAt_secondFundamentalForm_apply]

/-- At points which correspond under a local isometry of initial data sets, the momentum densities
vanish together. -/
theorem momentumDensity_eq_zero_iff (hf : D.IsLocalIsometry D' f) (x : M) :
    D'.momentumDensity (f x) = 0 ↔ D.momentumDensity x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v
  · simp [← hf.momentumDensity_mfderiv, h]
  · obtain ⟨v, rfl⟩ := (hf.isInvertible_mfderiv x).surjective v
    simp [hf.momentumDensity_mfderiv, h]

/-- A local isometry of initial data sets preserves the norm of the momentum density. -/
theorem momentumDensityNorm_map (hf : D.IsLocalIsometry D' f) (x : M) :
    D'.momentumDensityNorm (f x) = D.momentumDensityNorm x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨D'.metric.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry I J f :=
    (D.metric.isLocalIsometry_toNondegenerateMetric_iff D'.metric).1 hf.toIsLocalIsometry
  have h : D.momentumDensity x = (D'.momentumDensity (f x)).comp (mfderiv I J f x) := by
    ext v
    simp [hf.momentumDensity_mfderiv]
  rw [momentumDensityNorm_def, momentumDensityNorm_def, h,
    CotangentBundle.norm_comp_mfderiv_of_isInvertible rfl (hiso.isInvertible_mfderiv x)
      (hiso.inner_mfderiv x)]

/-- The source of a local isometry into a solution of the vacuum constraint equations is a
solution. -/
theorem isVacuum (hf : D.IsLocalIsometry D' f) {Λ : ℝ} (h : D'.IsVacuum Λ) : D.IsVacuum Λ := by
  rw [InitialDataSet.isVacuum_iff] at h ⊢
  exact fun x ↦ ⟨(hf.energyDensity_map x).symm.trans (h (f x)).1,
    (hf.momentumDensity_eq_zero_iff x).1 (h (f x)).2⟩

/-- The source of a local isometry into data satisfying the dominant energy condition satisfies
it. -/
theorem dominantEnergyCondition (hf : D.IsLocalIsometry D' f) (h : D'.DominantEnergyCondition) :
    D.DominantEnergyCondition := by
  rw [dominantEnergyCondition_def] at h ⊢
  intro x
  rw [← hf.momentumDensityNorm_map, ← hf.energyDensity_map]
  exact h (f x)

/-- For a surjective local isometry of initial data sets, for example an isometry or a covering, the
source solves the vacuum constraint equations exactly when the target does. -/
theorem isVacuum_iff (hf : D.IsLocalIsometry D' f) (hsurj : Function.Surjective f) (Λ : ℝ) :
    D.IsVacuum Λ ↔ D'.IsVacuum Λ := by
  simp only [InitialDataSet.isVacuum_iff, hsurj.forall, hf.energyDensity_map,
    hf.momentumDensity_eq_zero_iff]

/-- For a surjective local isometry of initial data sets, for example an isometry or a covering, the
source satisfies the dominant energy condition exactly when the target does. -/
theorem dominantEnergyCondition_iff (hf : D.IsLocalIsometry D' f) (hsurj : Function.Surjective f) :
    D.DominantEnergyCondition ↔ D'.DominantEnergyCondition := by
  simp only [dominantEnergyCondition_def, hsurj.forall, hf.energyDensity_map,
    hf.momentumDensityNorm_map]

end IsLocalIsometry

end TauCeti.InitialDataSet
