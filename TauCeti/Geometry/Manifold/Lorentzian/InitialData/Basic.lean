/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Initial data sets and the constraint map

An *initial data set* for the Einstein equations is a manifold `M` with a smooth Riemannian metric
`g` and a smooth symmetric 2-tensor `k`, to be thought of as the induced metric and the second
fundamental form of a spacelike hypersurface of a Lorentzian manifold. The *constraint map* is

`Φ(g, k) = (Scal_g + (tr k)² - |k|², div k - d(tr k))`,

with values in pairs of a function and a covector field. In units in which the Einstein equations
read `G = T`, the energy density of the data is `μ = Φ₀ / 2` and the momentum density is `J = Φ₁`.
The second component carries no factor `2`.

The sign of `k` is the one for which `k(X, Y) = g(∇_X ν, Y)` for the future unit normal `ν`. The
constraint map only sees this sign in the momentum density, which is linear in `k`.

Nothing here refers to an ambient spacetime, and no restriction on the dimension is made.

## Main definitions

* `TauCeti.InitialDataSet`: initial data sets `(g, k)` on a manifold, with the 2-tensor
  `InitialDataSet.secondFundamentalForm`, its trace `InitialDataSet.meanCurvature` and its squared
  norm `InitialDataSet.normSqSecondFundamentalForm`.
* `InitialDataSet.constraintMap`: the constraint map `Φ`, with the densities
  `InitialDataSet.energyDensity` and `InitialDataSet.momentumDensity`.
* `InitialDataSet.IsVacuum`: the vacuum constraint equations `Φ(g, k) = (2 Λ, 0)` with cosmological
  constant `Λ`.
* `InitialDataSet.DominantEnergyCondition`: the dominant energy condition `μ ≥ |J|_g`.
* `InitialDataSet.IsTimeSymmetric`, `InitialDataSet.IsMaximal`, `InitialDataSet.IsCMC`: data with
  `k = 0`, with `tr k = 0`, and with `tr k` constant.

## Main results

* `InitialDataSet.contMDiff_energyDensity`, `InitialDataSet.contMDiff_momentumDensity`: the
  densities are smooth.
* `InitialDataSet.momentumDensity_eq_divergence_sub_smul`: `J = div (k - (tr k) g)`.
* `InitialDataSet.dominantEnergyCondition_iff`: the dominant energy condition without the norm of a
  covector, as `μ ≥ 0` and `|J(v)| ≤ μ |v|` for every tangent vector `v`.
* `InitialDataSet.IsTimeSymmetric.isVacuum_iff`,
  `InitialDataSet.IsTimeSymmetric.dominantEnergyCondition_iff`: for time-symmetric data these are
  conditions on the scalar curvature, `Scal = 2 Λ` and `Scal ≥ 0`.
* `InitialDataSet.IsMaximal.scalarCurvature_nonneg`: a maximal data set which satisfies the dominant
  energy condition has nonnegative scalar curvature.

## References

* R. Bartnik and J. Isenberg, *The constraint equations*, in: The Einstein Equations and the Large
  Scale Behavior of Gravitational Fields, Birkhäuser, 2004.
-/

public section

open Bundle Module TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- An **initial data set** on a manifold `M`: a smooth Riemannian metric `g` and a smooth symmetric
2-tensor `k`. The tensor `k` as a function of the point is
`InitialDataSet.secondFundamentalForm`. -/
@[ext]
structure InitialDataSet where
  /-- The Riemannian metric `g`. -/
  metric : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  /-- The 2-tensor `k`, as a smooth symmetric section. -/
  secondFundamentalFormSection : symmetricBilinearSections (𝕜 := ℝ) (IB := I) (F := E)
    (V := fun x : M ↦ TangentSpace I x) (G := ℝ) (n := ∞)

namespace InitialDataSet

variable (D : InitialDataSet I M) {x : M}

/-- The symmetric 2-tensor `k` of an initial data set `(g, k)`. -/
def secondFundamentalForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  D.secondFundamentalFormSection.val x

/-- The 2-tensor of an initial data set is the value of its section. -/
theorem secondFundamentalForm_def (x : M) :
    D.secondFundamentalForm x = D.secondFundamentalFormSection.val x := (rfl)

/-- The 2-tensor of an initial data set built from a section. -/
@[simp]
theorem secondFundamentalForm_mk (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (k : symmetricBilinearSections (𝕜 := ℝ) (IB := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (G := ℝ) (n := ∞)) (x : M) :
    (mk g k).secondFundamentalForm x = k.val x := (rfl)

/-- Two initial data sets with the same metric and the same 2-tensor are equal. -/
theorem ext_of_secondFundamentalForm {D D' : InitialDataSet I M} (hg : D.metric = D'.metric)
    (hk : ∀ x, D.secondFundamentalForm x = D'.secondFundamentalForm x) : D = D' :=
  InitialDataSet.ext hg (Subtype.ext (ContMDiffSection.ext hk))

/-- The 2-tensor of an initial data set is symmetric. -/
theorem secondFundamentalForm_comm (x : M) (v w : TangentSpace I x) :
    D.secondFundamentalForm x v w = D.secondFundamentalForm x w v :=
  (mem_symmetricBilinearSections _).1 D.secondFundamentalFormSection.property x v w

/-- The 2-tensor of an initial data set is smooth. -/
theorem contMDiff_secondFundamentalForm :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (D.secondFundamentalForm x)) :=
  D.secondFundamentalFormSection.val.contMDiff

/-- The 2-tensor of an initial data set pairs differentiable vector fields to a differentiable
function. -/
theorem mdifferentiableAt_secondFundamentalForm_apply ⦃X Y : Π y : M, TangentSpace I y⦄
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ D.secondFundamentalForm y (X y) (Y y)) x :=
  MDifferentiableAt.clm_bundle_apply₂_trivial
    (D.contMDiff_secondFundamentalForm.mdifferentiableAt (by simp)) hX hY

/-- An initial data set is **time-symmetric** if `k = 0`. -/
def IsTimeSymmetric : Prop := ∀ x, D.secondFundamentalForm x = 0

/-- An initial data set is time-symmetric exactly when its 2-tensor vanishes. -/
theorem isTimeSymmetric_def : D.IsTimeSymmetric ↔ ∀ x, D.secondFundamentalForm x = 0 := Iff.rfl

variable [FiniteDimensional ℝ E]

/-! ### The trace and the norm of the second fundamental form -/

/-- The **mean curvature** `tr k = g^{ij} k_{ij}` of an initial data set. It is the full trace, not
divided by the dimension. -/
def meanCurvature (x : M) : ℝ :=
  (D.metric.toNondegenerateMetric x).toBilinForm.traceOf
    (D.metric.toNondegenerateMetric.nondegenerate x) (D.secondFundamentalForm x).toBilinForm

/-- The mean curvature is the trace of `k` with respect to `g`. -/
theorem meanCurvature_def (x : M) :
    D.meanCurvature x = (D.metric.toNondegenerateMetric x).toBilinForm.traceOf
      (D.metric.toNondegenerateMetric.nondegenerate x)
      (D.secondFundamentalForm x).toBilinForm := (rfl)

/-- In a `g`-orthonormal basis, `tr k = ∑ i, k(e_i, e_i)`. -/
theorem meanCurvature_eq_sum {ι : Type*} [Fintype ι]
    (e : letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩;
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    D.meanCurvature x = ∑ i, D.secondFundamentalForm x (e i) (e i) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  rw [meanCurvature_def, LinearMap.BilinForm.traceOf_eq_metricTrace _ _
    fun v w ↦ (D.metric.toNondegenerateMetric_apply x v w).trans
      (D.metric.inner_riemannianBundle x v w).symm,
    LinearMap.BilinMap.metricTrace_eq_sum _ e]
  rfl

/-- The mean curvature of an initial data set is smooth. -/
theorem contMDiff_meanCurvature : ContMDiff I 𝓘(ℝ) ∞ D.meanCurvature :=
  D.metric.toNondegenerateMetric.contMDiff_traceOf le_rfl D.contMDiff_secondFundamentalForm

/-- The squared norm `|k|² = k_{ij} k^{ij}` of the 2-tensor of an initial data set. -/
def normSqSecondFundamentalForm (x : M) : ℝ :=
  letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  (D.secondFundamentalForm x).bilinearHilbertSchmidtEnergy

/-- The squared norm `|k|²` is the Hilbert–Schmidt energy of `k`, with `g` installed as the fibre
inner product. -/
theorem normSqSecondFundamentalForm_def (x : M) :
    D.normSqSecondFundamentalForm x =
      letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
      (D.secondFundamentalForm x).bilinearHilbertSchmidtEnergy := (rfl)

/-- In a `g`-orthonormal basis, `|k|² = ∑ i, ∑ j, k(e_i, e_j)²`. -/
theorem normSqSecondFundamentalForm_eq_sum {ι : Type*} [Fintype ι]
    (e : letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩;
      OrthonormalBasis ι ℝ (TangentSpace I x)) :
    D.normSqSecondFundamentalForm x = ∑ i, ∑ j, D.secondFundamentalForm x (e i) (e j) ^ 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  rw [normSqSecondFundamentalForm_def, ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum e e]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The squared norm `|k|²` is nonnegative. -/
theorem normSqSecondFundamentalForm_nonneg (x : M) : 0 ≤ D.normSqSecondFundamentalForm x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  exact (D.secondFundamentalForm x).bilinearHilbertSchmidtEnergy_nonneg

/-- The squared norm `|k|²` vanishes exactly where `k` does. -/
@[simp]
theorem normSqSecondFundamentalForm_eq_zero_iff :
    D.normSqSecondFundamentalForm x = 0 ↔ D.secondFundamentalForm x = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  exact (D.secondFundamentalForm x).bilinearHilbertSchmidtEnergy_eq_zero_iff

/-- The squared norm `|k|²` is the trace of the square of the endomorphism `g⁻¹ k`. -/
theorem normSqSecondFundamentalForm_eq_trace (x : M) :
    D.normSqSecondFundamentalForm x = traceCLM ℝ (TangentSpace I x)
      (((D.metric.toNondegenerateMetric x).inverse ∘L D.secondFundamentalForm x) ∘L
        ((D.metric.toNondegenerateMetric x).inverse ∘L D.secondFundamentalForm x)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  set A := (D.metric.toNondegenerateMetric x).inverse ∘L D.secondFundamentalForm x with hA
  have hAk (v w : TangentSpace I x) : inner ℝ (A v) w = D.secondFundamentalForm x v w := by
    rw [D.metric.inner_riemannianBundle, ← D.metric.toNondegenerateMetric_apply, hA,
      ContinuousLinearMap.comp_apply]
    exact D.metric.toNondegenerateMetric.isStrong.apply_inverse_apply x _ w
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [D.normSqSecondFundamentalForm_eq_sum e, traceCLM_apply, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : inner ℝ (e i) (A (A (e i))) = inner ℝ (A (e i)) (A (e i)) := by
    rw [real_inner_comm, hAk, D.secondFundamentalForm_comm, ← hAk]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [h, ← e.sum_inner_mul_inner (A (e i)) (A (e i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (A (e i)) (e j), hAk, sq]

/-- The squared norm `|k|²` is smooth. -/
theorem contMDiff_normSqSecondFundamentalForm :
    ContMDiff I 𝓘(ℝ) ∞ D.normSqSecondFundamentalForm := by
  have hA := D.metric.toNondegenerateMetric.isStrong.contMDiff_inverse.clm_bundle_comp
    D.contMDiff_secondFundamentalForm
  refine ((hA.clm_bundle_comp hA).trace_clm_bundle (b := id)).congr fun x ↦ ?_
  rw [D.normSqSecondFundamentalForm_eq_trace, traceCLM_apply]
  rfl

/-! ### Maximal and constant mean curvature data -/

/-- An initial data set is **maximal** if `tr k = 0`. -/
def IsMaximal : Prop := ∀ x, D.meanCurvature x = 0

/-- An initial data set has **constant mean curvature** (is CMC) if `tr k` is constant. -/
def IsCMC : Prop := ∃ τ : ℝ, ∀ x, D.meanCurvature x = τ

/-- An initial data set is maximal exactly when its mean curvature vanishes. -/
theorem isMaximal_def : D.IsMaximal ↔ ∀ x, D.meanCurvature x = 0 := Iff.rfl

/-- An initial data set is CMC exactly when its mean curvature is a constant function. -/
theorem isCMC_def : D.IsCMC ↔ ∃ τ : ℝ, ∀ x, D.meanCurvature x = τ := Iff.rfl

variable {D}

/-- Time-symmetric data are maximal. -/
theorem IsTimeSymmetric.isMaximal (h : D.IsTimeSymmetric) : D.IsMaximal := fun x ↦ by
  rw [meanCurvature_def, h x]
  exact map_zero _

/-- Maximal data have constant mean curvature. -/
theorem IsMaximal.isCMC (h : D.IsMaximal) : D.IsCMC := ⟨0, h⟩

variable (D)

/-! ### The constraint map -/

variable [T2Space M]

/-- The **constraint map** `Φ(g, k) = (Scal_g + (tr k)² - |k|², div k - d(tr k))` of an initial data
set, with values in pairs of a real number and a covector at each point. -/
def constraintMap (x : M) : ℝ × (TangentSpace I x →L[ℝ] ℝ) :=
  (D.metric.scalarCurvature x + D.meanCurvature x ^ 2 - D.normSqSecondFundamentalForm x,
    D.metric.toNondegenerateMetric.divergenceBilinearTensor D.metric.leviCivitaConnection
      D.secondFundamentalForm x - mvfderiv I D.meanCurvature x)

/-- The **energy density** `μ = Φ₀ / 2` of an initial data set. -/
def energyDensity (x : M) : ℝ := (D.constraintMap x).1 / 2

/-- The **momentum density** `J = Φ₁` of an initial data set, as a covector field. -/
def momentumDensity (x : M) : TangentSpace I x →L[ℝ] ℝ := (D.constraintMap x).2

/-- The energy density is `μ = (Scal_g + (tr k)² - |k|²) / 2`. -/
theorem energyDensity_eq (x : M) :
    D.energyDensity x = (D.metric.scalarCurvature x + D.meanCurvature x ^ 2 -
      D.normSqSecondFundamentalForm x) / 2 := (rfl)

/-- The momentum density is `J = div k - d(tr k)`. -/
theorem momentumDensity_eq (x : M) :
    D.momentumDensity x = D.metric.toNondegenerateMetric.divergenceBilinearTensor
      D.metric.leviCivitaConnection D.secondFundamentalForm x - mvfderiv I D.meanCurvature x :=
  (rfl)

/-- The first component of the constraint map is twice the energy density. -/
@[simp]
theorem fst_constraintMap (x : M) : (D.constraintMap x).1 = 2 * D.energyDensity x :=
  (mul_div_cancel₀ _ two_ne_zero).symm

/-- The second component of the constraint map is the momentum density. -/
@[simp]
theorem snd_constraintMap (x : M) : (D.constraintMap x).2 = D.momentumDensity x := (rfl)

/-- The constraint map in terms of the densities, `Φ(g, k) = (2 μ, J)`. -/
theorem constraintMap_eq (x : M) :
    D.constraintMap x = (2 * D.energyDensity x, D.momentumDensity x) :=
  Prod.ext (D.fst_constraintMap x) (D.snd_constraintMap x)

/-- The momentum density is the divergence `div (k - (tr k) g)`. -/
theorem momentumDensity_eq_divergence_sub_smul (x : M) :
    D.momentumDensity x = D.metric.toNondegenerateMetric.divergenceBilinearTensor
      D.metric.leviCivitaConnection
      (fun y ↦ D.secondFundamentalForm y - D.meanCurvature y • D.metric.inner y) x := by
  have h := D.metric.isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection (by simp)
  rw [D.momentumDensity_eq, ← h.isMetricCompatible.divergenceBilinearTensor_sub_smul (by simp)
    (D.contMDiff_meanCurvature.mdifferentiableAt (by simp))
    D.mdifferentiableAt_secondFundamentalForm_apply]
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_eq_inner]

/-- The energy density of an initial data set is smooth. -/
theorem contMDiff_energyDensity : ContMDiff I 𝓘(ℝ) ∞ D.energyDensity :=
  ((D.metric.contMDiff_scalarCurvature.add (D.contMDiff_meanCurvature.pow 2)).sub
    D.contMDiff_normSqSecondFundamentalForm).div_const 2

/-- The Levi-Civita connection of the metric of an initial data set is smooth. -/
instance instContMDiffCovariantDerivativeLeviCivitaConnection :
    CovariantDerivative.ContMDiffCovariantDerivative D.metric.leviCivitaConnection ∞ := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  rw [D.metric.leviCivitaConnection_def]
  infer_instance

/-- The momentum density of an initial data set is a smooth covector field. -/
theorem contMDiff_momentumDensity :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (D.momentumDensity x)) :=
  (D.metric.toNondegenerateMetric.contMDiff_divergenceBilinearTensor _ le_rfl
    D.contMDiff_secondFundamentalForm).sub_section
    (D.contMDiff_meanCurvature.contMDiff_totalSpaceMk_mvfderiv (n := ∞))

/-! ### The vacuum constraint equations -/

/-- The **vacuum constraint equations** `Φ(g, k) = (2 Λ, 0)` with cosmological constant `Λ`. For
`Λ = 0` these are the vacuum constraint equations `Φ(g, k) = 0`, see
`InitialDataSet.isVacuum_zero_iff`. -/
def IsVacuum (Λ : ℝ) : Prop := ∀ x, D.constraintMap x = (2 * Λ, 0)

/-- The vacuum constraint equations with cosmological constant `Λ` are `Φ(g, k) = (2 Λ, 0)`. -/
theorem isVacuum_def (Λ : ℝ) : D.IsVacuum Λ ↔ ∀ x, D.constraintMap x = (2 * Λ, 0) := Iff.rfl

/-- The vacuum constraint equations without cosmological constant are `Φ(g, k) = 0`. -/
theorem isVacuum_zero_iff : D.IsVacuum 0 ↔ ∀ x, D.constraintMap x = 0 := by
  simp [isVacuum_def, Prod.mk_zero_zero]

/-- The vacuum constraint equations in terms of the densities: `μ = Λ` and `J = 0`. -/
theorem isVacuum_iff (Λ : ℝ) :
    D.IsVacuum Λ ↔ ∀ x, D.energyDensity x = Λ ∧ D.momentumDensity x = 0 := by
  simp [isVacuum_def, Prod.ext_iff]

/-! ### The dominant energy condition -/

/-- The norm `|J|_g` of the momentum density with respect to the metric of the initial data set. -/
def momentumDensityNorm (x : M) : ℝ :=
  letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  ‖D.momentumDensity x‖

/-- The norm `|J|_g` is the dual norm of the covector `J`, with `g` installed as the fibre inner
product. -/
theorem momentumDensityNorm_def (x : M) :
    D.momentumDensityNorm x =
      letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
      ‖D.momentumDensity x‖ := (rfl)

/-- The norm `|J|_g` is nonnegative. -/
theorem momentumDensityNorm_nonneg (x : M) : 0 ≤ D.momentumDensityNorm x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  exact norm_nonneg (D.momentumDensity x)

/-- The norm `|J|_g` vanishes exactly where `J` does. -/
@[simp]
theorem momentumDensityNorm_eq_zero_iff :
    D.momentumDensityNorm x = 0 ↔ D.momentumDensity x = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  exact norm_eq_zero (a := D.momentumDensity x)

/-- For `r ≥ 0`, `|J|_g ≤ r` means that `|J(v)| ≤ r √(g(v, v))` for every tangent vector `v`. -/
theorem momentumDensityNorm_le_iff {r : ℝ} (hr : 0 ≤ r) :
    D.momentumDensityNorm x ≤ r ↔
      ∀ v, |D.momentumDensity x v| ≤ r * √(D.metric.inner x v v) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨D.metric.toRiemannianMetric⟩
  rw [momentumDensityNorm_def, ContinuousLinearMap.opNorm_le_iff hr]
  refine forall_congr' fun v ↦ ?_
  rw [Real.norm_eq_abs, norm_eq_sqrt_real_inner v, D.metric.inner_riemannianBundle]

/-- The **dominant energy condition** `μ ≥ |J|_g` for an initial data set. -/
def DominantEnergyCondition : Prop := ∀ x, D.momentumDensityNorm x ≤ D.energyDensity x

/-- The dominant energy condition is `|J|_g ≤ μ` at every point. -/
theorem dominantEnergyCondition_def :
    D.DominantEnergyCondition ↔ ∀ x, D.momentumDensityNorm x ≤ D.energyDensity x := Iff.rfl

/-- The dominant energy condition says that `μ ≥ 0` and `|J(v)| ≤ μ √(g(v, v))` for every tangent
vector `v`. -/
theorem dominantEnergyCondition_iff :
    D.DominantEnergyCondition ↔ ∀ x, 0 ≤ D.energyDensity x ∧
      ∀ v, |D.momentumDensity x v| ≤ D.energyDensity x * √(D.metric.inner x v v) := by
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ (D.momentumDensityNorm_le_iff h.1).2 h.2⟩
  have h0 := (D.momentumDensityNorm_nonneg x).trans h
  exact ⟨h0, (D.momentumDensityNorm_le_iff h0).1 h⟩

variable {D}

/-- The dominant energy condition implies that the energy density is nonnegative. -/
theorem DominantEnergyCondition.energyDensity_nonneg (h : D.DominantEnergyCondition) (x : M) :
    0 ≤ D.energyDensity x := (D.dominantEnergyCondition_iff.1 h x).1

/-- Where the momentum density vanishes identically, the dominant energy condition says that the
energy density is nonnegative. -/
theorem dominantEnergyCondition_iff_of_momentumDensity_eq_zero
    (h : ∀ x, D.momentumDensity x = 0) :
    D.DominantEnergyCondition ↔ ∀ x, 0 ≤ D.energyDensity x :=
  forall_congr' fun x ↦ by rw [D.momentumDensityNorm_eq_zero_iff.2 (h x)]

/-- Vacuum data with cosmological constant `Λ ≥ 0` satisfy the dominant energy condition. -/
theorem IsVacuum.dominantEnergyCondition {Λ : ℝ} (h : D.IsVacuum Λ) (hΛ : 0 ≤ Λ) :
    D.DominantEnergyCondition := by
  rw [isVacuum_iff] at h
  exact (dominantEnergyCondition_iff_of_momentumDensity_eq_zero fun x ↦ (h x).2).2
    fun x ↦ (h x).1 ▸ hΛ

/-! ### Constraints for time-symmetric, maximal and constant mean curvature data -/

/-- The momentum density of data of constant mean curvature is `J = div k`. -/
theorem IsCMC.momentumDensity_eq (h : D.IsCMC) (x : M) :
    D.momentumDensity x = D.metric.toNondegenerateMetric.divergenceBilinearTensor
      D.metric.leviCivitaConnection D.secondFundamentalForm x := by
  obtain ⟨τ, hτ⟩ := h
  rw [D.momentumDensity_eq, funext hτ, mvfderiv_const, sub_zero]

/-- The energy density of maximal data is `μ = (Scal_g - |k|²) / 2`. -/
theorem IsMaximal.energyDensity_eq (h : D.IsMaximal) (x : M) :
    D.energyDensity x =
      (D.metric.scalarCurvature x - D.normSqSecondFundamentalForm x) / 2 := by
  rw [D.energyDensity_eq, h x]
  ring

/-- Maximal data with nonnegative energy density, in particular maximal data which satisfy the
dominant energy condition, have nonnegative scalar curvature. -/
theorem IsMaximal.scalarCurvature_nonneg (h : D.IsMaximal) (hμ : 0 ≤ D.energyDensity x) :
    0 ≤ D.metric.scalarCurvature x := by
  rw [h.energyDensity_eq] at hμ
  linarith [D.normSqSecondFundamentalForm_nonneg x]

/-- The energy density of time-symmetric data is half the scalar curvature. -/
theorem IsTimeSymmetric.energyDensity_eq (h : D.IsTimeSymmetric) (x : M) :
    D.energyDensity x = D.metric.scalarCurvature x / 2 := by
  rw [h.isMaximal.energyDensity_eq, D.normSqSecondFundamentalForm_eq_zero_iff.2 (h x), sub_zero]

/-- The momentum density of time-symmetric data vanishes. -/
theorem IsTimeSymmetric.momentumDensity_eq_zero (h : D.IsTimeSymmetric) (x : M) :
    D.momentumDensity x = 0 := by
  rw [h.isMaximal.isCMC.momentumDensity_eq, show D.secondFundamentalForm = 0 from funext h,
    ContMDiffNondegenerateMetric.divergenceBilinearTensor_zero]

/-- Time-symmetric data solve the vacuum constraint equations with cosmological constant `Λ` exactly
when the scalar curvature is `2 Λ`. -/
theorem IsTimeSymmetric.isVacuum_iff (h : D.IsTimeSymmetric) (Λ : ℝ) :
    D.IsVacuum Λ ↔ ∀ x, D.metric.scalarCurvature x = 2 * Λ := by
  rw [D.isVacuum_iff]
  refine forall_congr' fun x ↦ ?_
  rw [h.energyDensity_eq, and_iff_left (h.momentumDensity_eq_zero x),
    div_eq_iff two_ne_zero, mul_comm]

/-- Time-symmetric data satisfy the dominant energy condition exactly when the scalar curvature is
nonnegative. -/
theorem IsTimeSymmetric.dominantEnergyCondition_iff (h : D.IsTimeSymmetric) :
    D.DominantEnergyCondition ↔ ∀ x, 0 ≤ D.metric.scalarCurvature x := by
  rw [dominantEnergyCondition_iff_of_momentumDensity_eq_zero h.momentumDensity_eq_zero]
  refine forall_congr' fun x ↦ ?_
  rw [h.energyDensity_eq, le_div_iff₀ two_pos, zero_mul]

end InitialDataSet

end TauCeti
