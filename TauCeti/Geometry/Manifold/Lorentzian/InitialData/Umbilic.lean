/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.InitialData.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Umbilic initial data sets

For a Riemannian metric `g` on a manifold of dimension `n` and a constant `c`, the data `(g, c g)`
are the initial data of a totally umbilic hypersurface of constant mean curvature `n c`. Their
momentum density vanishes, and

`Φ₀(g, c g) = Scal_g + n (n - 1) c²`.

For `c = 0` these are the time-symmetric data `(g, 0)`. If `g` has constant curvature `κ`, the data
solve the vacuum constraint equations with cosmological constant `n (n - 1) (κ + c²) / 2`. In
particular `(g, g)` is a vacuum data set for a metric of constant curvature `-1`: this is the unit
hyperboloid in Minkowski space.

## Main definitions and results

* `TauCeti.InitialDataSet.umbilic`: the data `(g, c g)`.
* `InitialDataSet.isTimeSymmetric_iff_eq_umbilic`: time-symmetric data are the data `(g, 0)`.
* `InitialDataSet.energyDensity_umbilic`, `InitialDataSet.momentumDensity_umbilic`: the densities.
* `InitialDataSet.isVacuum_umbilic_iff`: the vacuum constraint equations for `(g, c g)`.
* `InitialDataSet.isVacuum_umbilic_of_isConstantCurvatureTensor`: the case of constant curvature.
-/

public section

open Bundle Module TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.InitialDataSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (c : ℝ)

/-- The **umbilic initial data set** `(g, c g)` for a Riemannian metric `g` and a constant `c`. For
`c = 0` this is the time-symmetric data set `(g, 0)`. -/
def umbilic : InitialDataSet I M where
  metric := g
  secondFundamentalFormSection := c • ⟨⟨g.inner, g.contMDiff⟩,
    (mem_symmetricBilinearSections _).2 g.symm⟩

@[simp]
theorem metric_umbilic : (umbilic g c).metric = g := (rfl)

@[simp]
theorem secondFundamentalForm_umbilic (x : M) :
    (umbilic g c).secondFundamentalForm x = c • g.inner x := by
  simp [secondFundamentalForm_def, umbilic]

/-- The data `(g, 0)` are time-symmetric. -/
@[simp]
theorem isTimeSymmetric_umbilic_zero : (umbilic g 0).IsTimeSymmetric := by
  rw [isTimeSymmetric_def]
  intro x
  rw [secondFundamentalForm_umbilic]
  ext v w
  simp

/-- An initial data set is time-symmetric exactly when it is `(g, 0)` for its metric `g`. -/
theorem isTimeSymmetric_iff_eq_umbilic {D : InitialDataSet I M} :
    D.IsTimeSymmetric ↔ D = umbilic D.metric 0 :=
  ⟨fun h ↦ InitialDataSet.ext rfl fun x ↦
      (D.isTimeSymmetric_def.1 h x).trans
        ((isTimeSymmetric_def _).1 (isTimeSymmetric_umbilic_zero D.metric) x).symm,
    fun h ↦ h ▸ isTimeSymmetric_umbilic_zero D.metric⟩

/-- With `g` installed as the fibre inner product, the 2-tensor of `(g, c g)` is `c ⟪v, w⟫`. -/
private theorem secondFundamentalForm_umbilic_apply_eq_inner (x : M) (v w : TangentSpace I x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(umbilic g c).metric.toRiemannianMetric⟩
    (umbilic g c).secondFundamentalForm x v w = c * inner ℝ v w := by
  rw [(umbilic g c).metric.inner_riemannianBundle, secondFundamentalForm_umbilic, metric_umbilic,
    smul_apply, smul_apply, smul_eq_mul]

variable [FiniteDimensional ℝ E]

/-- The mean curvature of `(g, c g)` is `n c`, where `n` is the dimension. -/
@[simp]
theorem meanCurvature_umbilic (x : M) : (umbilic g c).meanCurvature x = finrank ℝ E * c := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(umbilic g c).metric.toRiemannianMetric⟩
  rw [meanCurvature_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [secondFundamentalForm_umbilic_apply_eq_inner, finrank_tangentSpace,
    -secondFundamentalForm_umbilic]

/-- The data `(g, c g)` have constant mean curvature. -/
@[simp]
theorem isCMC_umbilic : (umbilic g c).IsCMC :=
  (isCMC_def _).2 ⟨_, meanCurvature_umbilic g c⟩

/-- The squared norm of the 2-tensor `c g` is `n c²`, where `n` is the dimension. -/
@[simp]
theorem normSqSecondFundamentalForm_umbilic (x : M) :
    (umbilic g c).normSqSecondFundamentalForm x = finrank ℝ E * c ^ 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(umbilic g c).metric.toRiemannianMetric⟩
  rw [normSqSecondFundamentalForm_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [secondFundamentalForm_umbilic_apply_eq_inner, finrank_tangentSpace,
    -secondFundamentalForm_umbilic, OrthonormalBasis.inner_eq_ite]

variable [T2Space M]

/-- The energy density of `(g, c g)` is `(Scal_g + n (n - 1) c²) / 2`, where `n` is the
dimension. -/
@[simp]
theorem energyDensity_umbilic (x : M) :
    (umbilic g c).energyDensity x =
      (g.scalarCurvature x + finrank ℝ E * (finrank ℝ E - 1) * c ^ 2) / 2 := by
  rw [energyDensity_eq, meanCurvature_umbilic, normSqSecondFundamentalForm_umbilic, metric_umbilic]
  ring

/-- The momentum density of `(g, c g)` vanishes. -/
@[simp]
theorem momentumDensity_umbilic (x : M) : (umbilic g c).momentumDensity x = 0 := by
  have hcov := (umbilic g c).metric
    |>.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp)
  have hk : (umbilic g c).secondFundamentalForm =
      fun y ↦ c • (umbilic g c).metric.toNondegenerateMetric y := funext fun y ↦ by
    rw [secondFundamentalForm_umbilic, ContMDiffRiemannianMetric.toNondegenerateMetric_eq_inner,
      metric_umbilic]
  rw [(isCMC_umbilic g c).momentumDensity_eq, hk]
  refine (hcov.isMetricCompatible.divergenceBilinearTensor_smul_self (by simp) (f := fun _ ↦ c)
    mdifferentiableAt_const).trans ?_
  rw [mvfderiv_const]

/-- The data `(g, c g)` solve the vacuum constraint equations with cosmological constant `Λ` exactly
when `Scal_g = 2 Λ - n (n - 1) c²`, where `n` is the dimension. -/
theorem isVacuum_umbilic_iff (Λ : ℝ) :
    (umbilic g c).IsVacuum Λ ↔
      ∀ x, g.scalarCurvature x = 2 * Λ - finrank ℝ E * (finrank ℝ E - 1) * c ^ 2 := by
  rw [isVacuum_iff]
  refine forall_congr' fun x ↦ ?_
  rw [energyDensity_umbilic, and_iff_left (momentumDensity_umbilic g c x),
    div_eq_iff two_ne_zero, eq_sub_iff_add_eq, mul_comm Λ]

/-- For a metric `g` of constant curvature `κ` in dimension `n`, the data `(g, c g)` solve the
vacuum constraint equations with cosmological constant `n (n - 1) (κ + c²) / 2`. -/
theorem isVacuum_umbilic_of_isConstantCurvatureTensor {κ : ℝ}
    (hg : g.IsConstantCurvatureTensor κ) :
    (umbilic g c).IsVacuum (finrank ℝ E * (finrank ℝ E - 1) * (κ + c ^ 2) / 2) := by
  rw [isVacuum_umbilic_iff]
  intro x
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [g.scalarCurvature_def,
    CovariantDerivative.scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub _ x κ
      (hg.curvatureTensor_eq _ _ x), finrank_tangentSpace]
  ring

/-- For a metric `g` of constant curvature `-1`, the data `(g, g)` solve the vacuum constraint
equations. -/
theorem isVacuum_umbilic_one_of_isConstantCurvatureTensor_neg_one
    (hg : g.IsConstantCurvatureTensor (-1)) : (umbilic g 1).IsVacuum 0 := by
  simpa using isVacuum_umbilic_of_isConstantCurvatureTensor g 1 hg

end TauCeti.InitialDataSet
