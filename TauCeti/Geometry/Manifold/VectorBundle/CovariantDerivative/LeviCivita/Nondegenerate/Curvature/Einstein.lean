/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm.Trace

/-!
# Scalar curvature and the Einstein tensor for nondegenerate metrics

The scalar curvature `S = tr_g Ric` and the Einstein tensor `G = Ric - (S / 2) g` of a `C¹`
connection with respect to a nondegenerate metric `g` of any signature, and the vacuum Einstein
equations with cosmological constant `Λ`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `scalarCurvature`, `einsteinTensor`: the scalar curvature and the Einstein tensor.
* `scalarCurvature_eq_sum_div`: `S = ∑ i, Ric(e_i, e_i) / g(e_i, e_i)` in an orthogonal basis.
* `scalarCurvature_eq_of_apply_eq_inner`: if `g` is the inner product of a Riemannian bundle, this
  is the metric trace `CovariantDerivative.scalarCurvature` of the Ricci tensor of the same
  connection, which need not be the Levi-Civita connection. `scalarCurvature_ofRiemannianBundle` is
  the case of the metric of a Riemannian bundle, regarded as a nondegenerate metric.
* `scalarCurvature_rescale`, `einsteinTensor_rescale`: for the same connection, `f g` has scalar
  curvature `S / f` and the same Einstein tensor.
* `contMDiff_scalarCurvature`: the regularity of the scalar curvature of a smooth connection.
* `contMDiffAt_of_eventually_ricciTensor_eq_smul`: for a smooth connection, if `Ric = a g`
  near a point, then `a` is as regular there as the metric, up to `C^∞`.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_toNondegenerateMetric`: for a Riemannian metric
  and a smooth Levi-Civita connection of it, this is the scalar curvature of the metric.
* `einsteinTensor_eq_iff`: in dimension `d ≠ 2` the equation `G = T` is
  `Ric = T - (tr_g T / (d - 2)) g`.
* `IsVacuumEinstein`: the vacuum Einstein equations `G + Λ g = 0`, and
  `isVacuumEinstein_iff_ricciTensor_eq_smul`: in dimension `d ≠ 2` they are
  `Ric = (2 Λ / (d - 2)) g`.
* `isVacuumEinstein_zero_iff`: in dimension `d ≠ 2` the equations with `Λ = 0` say that the
  connection is Ricci-flat (`CovariantDerivative.IsRicciFlat`).
* `ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub` and
  `scalarCurvature_eq_of_curvatureTensor_eq_smul_apply_sub`: the Ricci tensor and the scalar
  curvature of constant curvature.
* `isVacuumEinstein_of_curvatureTensor_eq_smul_apply_sub`: a metric of constant curvature `κ` in
  dimension `d` solves the vacuum Einstein equations with `Λ = κ (d - 1) (d - 2) / 2`.
* `einsteinTensor_isSymm`, `IsMetricCompatible.einsteinTensor_isSymm`: the Einstein tensor is
  symmetric where the Ricci tensor is, so for a torsion-free connection compatible with `g`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
* J. Barzen, F. Leymann, *Mathematics of Spacetime: A Guided Tour Through The Underlying
  Differential Topology and Differential Geometry*,
  [arXiv:2606.02616](https://arxiv.org/abs/2606.02616), Theorem 8, for constant curvature.
-/

public section

open Bundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

section Contraction

variable [CovariantDerivative.ContMDiffCovariantDerivative cov 1]

/-- The **scalar curvature** `S = tr_g Ric` of a `C¹` connection on the tangent bundle with
respect to a nondegenerate metric `g` of any signature. -/
def scalarCurvature (x : M) : ℝ :=
  (g x).toBilinForm.traceOf (g.nondegenerate x) (cov.ricciTensor x)

theorem scalarCurvature_def (x : M) :
    g.scalarCurvature cov x =
      (g x).toBilinForm.traceOf (g.nondegenerate x) (cov.ricciTensor x) := (rfl)

/-- In a `g`-orthogonal basis, `S = ∑ i, Ric(e_i, e_i) / g(e_i, e_i)`. For a `g`-orthonormal basis
this is `∑ i, ε_i Ric(e_i, e_i)` with `ε_i = g(e_i, e_i) ∈ {1, -1}`. -/
theorem scalarCurvature_eq_sum_div {ι : Type*} [Fintype ι] (x : M)
    (b : Basis ι ℝ (TangentSpace I x)) (hb : (g x).toBilinForm.IsOrthoᵢ b) :
    g.scalarCurvature cov x = ∑ i, cov.ricciTensor x (b i) (b i) / g x (b i) (b i) := by
  rw [scalarCurvature_def]
  simpa only [ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, inv_mul_eq_div] using
    (g x).toBilinForm.traceOf_eq_sum_inv_smul (g.nondegenerate x) (cov.ricciTensor x) b hb

/-- The scalar curvature is the endomorphism trace of the Ricci tensor composed with the inverse
metric. -/
theorem scalarCurvature_eq_trace_inverse_ricciTensor (x : M) :
    g.scalarCurvature cov x = traceCLM ℝ (TangentSpace I x)
      ((g x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap) := by
  rw [scalarCurvature_def, (g x).traceCLM_inverse_comp_eq_traceOf (g.nondegenerate x),
    LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap]

/-- With respect to the inner product of a Riemannian bundle, the scalar curvature of a connection
is `CovariantDerivative.scalarCurvature` of the same connection. -/
theorem scalarCurvature_eq_of_apply_eq_inner [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : M} (hg : ∀ v w : TangentSpace I x, g x v w = inner ℝ v w) :
    g.scalarCurvature cov x = cov.scalarCurvature x := by
  rw [scalarCurvature_def, cov.scalarCurvature_apply]
  exact (g x).toBilinForm.traceOf_eq_metricTrace _
    (fun v w ↦ by rw [ContinuousLinearMap.toBilinForm_apply, hg]) _

/-- The scalar curvature with respect to the metric of a Riemannian bundle, regarded as a
nondegenerate metric, is the Riemannian scalar curvature `CovariantDerivative.scalarCurvature`. -/
@[simp]
theorem scalarCurvature_ofRiemannianBundle [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).scalarCurvature cov = cov.scalarCurvature :=
  funext fun x ↦ scalarCurvature_eq_of_apply_eq_inner _ cov (ofRiemannianBundle_apply I M x)

/-- For a fixed connection, multiplying the metric by a nowhere vanishing function `f`, of either
sign, divides the scalar curvature by `f`. For constant `f` the two metrics have the same
Levi-Civita connections. -/
@[simp]
theorem scalarCurvature_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    (x : M) : (g.rescale f hf hf0).scalarCurvature cov x = (f x)⁻¹ * g.scalarCurvature cov x := by
  rw [scalarCurvature_eq_trace_inverse_ricciTensor, scalarCurvature_eq_trace_inverse_ricciTensor,
    rescale_apply_eq_smul, ContinuousLinearMap.inverse_smul, ContinuousLinearMap.smul_comp,
    map_smul, smul_eq_mul]

/-- The **Einstein tensor** `G = Ric - (S / 2) g` of a `C¹` connection on the tangent bundle with
respect to a nondegenerate metric `g` of any signature. -/
def einsteinTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm

theorem einsteinTensor_def (x : M) :
    g.einsteinTensor cov x =
      cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm := (rfl)

@[simp]
theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    g.einsteinTensor cov x u v =
      cov.ricciTensor x u v - g.scalarCurvature cov x / 2 * g x u v := (rfl)

/-- For a fixed connection, the Einstein tensor does not change when the metric is multiplied by a
nowhere vanishing function. -/
@[simp]
theorem einsteinTensor_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    (x : M) : (g.rescale f hf hf0).einsteinTensor cov x = g.einsteinTensor cov x := by
  ext v w
  have := hf0 x
  simp only [einsteinTensor_apply, scalarCurvature_rescale, rescale_apply]
  field_simp

/-- The Einstein tensor is symmetric where the Ricci tensor is. -/
theorem einsteinTensor_isSymm {x : M} (h : (cov.ricciTensor x).IsSymm) :
    (g.einsteinTensor cov x).IsSymm :=
  ⟨fun u v ↦ by
    have hR : cov.ricciTensor x u v = cov.ricciTensor x v u := h.eq u v
    simp only [einsteinTensor_apply, g.apply_comm x u v, hR]⟩

/-- The trace `tr_g G` of the Einstein tensor is `(1 - d / 2) S`. -/
@[simp]
theorem traceOf_einsteinTensor (x : M) :
    (g x).toBilinForm.traceOf (g.nondegenerate x) (g.einsteinTensor cov x) =
      (1 - finrank ℝ E / 2) * g.scalarCurvature cov x := by
  rw [einsteinTensor_def, LinearMap.BilinForm.traceOf_sub, map_smul, ← scalarCurvature_def,
    LinearMap.BilinForm.traceOf_self, TauCeti.finrank_tangentSpace, smul_eq_mul]
  ring

/-- If `Ric = c g` at a point, then `S = d c` there. -/
theorem scalarCurvature_eq_of_ricciTensor_eq_smul {x : M} {c : ℝ}
    (h : cov.ricciTensor x = c • (g x).toBilinForm) :
    g.scalarCurvature cov x = finrank ℝ E * c := by
  rw [scalarCurvature_def, h, map_smul, LinearMap.BilinForm.traceOf_self,
    TauCeti.finrank_tangentSpace, smul_eq_mul, mul_comm]

/-- In dimension `d ≠ 2`, if the Einstein tensor is `T` at a point, then the scalar curvature there
is `-2 (tr_g T) / (d - 2)`. -/
theorem scalarCurvature_eq_of_einsteinTensor_eq (hd : finrank ℝ E ≠ 2) {x : M}
    {T : LinearMap.BilinForm ℝ (TangentSpace I x)} (h : g.einsteinTensor cov x = T) :
    g.scalarCurvature cov x =
      -(2 * (g x).toBilinForm.traceOf (g.nondegenerate x) T / (finrank ℝ E - 2)) := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  rw [← h, traceOf_einsteinTensor]
  field_simp
  ring

/-- **The trace-reversed Einstein equation.** In dimension `d ≠ 2`, the equation `G = T` at a point
is `Ric = T - (tr_g T / (d - 2)) g`, at every signature. -/
theorem einsteinTensor_eq_iff (hd : finrank ℝ E ≠ 2) {x : M}
    {T : LinearMap.BilinForm ℝ (TangentSpace I x)} :
    g.einsteinTensor cov x = T ↔ cov.ricciTensor x =
      T - ((g x).toBilinForm.traceOf (g.nondegenerate x) T / (finrank ℝ E - 2)) •
        (g x).toBilinForm := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    have hG := LinearMap.congr_fun₂ h u v
    rw [einsteinTensor_apply, g.scalarCurvature_eq_of_einsteinTensor_eq cov hd h] at hG
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul]
    linear_combination hG
  · have hS : g.scalarCurvature cov x =
        -(2 * (g x).toBilinForm.traceOf (g.nondegenerate x) T / (finrank ℝ E - 2)) := by
      rw [scalarCurvature_def, h, LinearMap.BilinForm.traceOf_sub, map_smul,
        LinearMap.BilinForm.traceOf_self, TauCeti.finrank_tangentSpace, smul_eq_mul]
      field_simp
      ring
    ext u v
    rw [einsteinTensor_apply, hS, h]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul]
    ring

/-- **The vacuum Einstein equations with cosmological constant.** In dimension `d ≠ 2`, the
equation `G + Λ g = 0` at a point is `Ric = (2 Λ / (d - 2)) g`, at every signature. -/
theorem einsteinTensor_add_smul_eq_zero_iff (hd : finrank ℝ E ≠ 2) (Λ : ℝ) (x : M) :
    g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0 ↔
      cov.ricciTensor x = (2 * Λ / (finrank ℝ E - 2)) • (g x).toBilinForm := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  -- Stated for any module, since `rw` does not find `neg_smul` in the bilinear forms on
  -- `TangentSpace I x`.
  have key {W : Type _} [AddCommGroup W] [Module ℝ W] (A G : W) :
      A + Λ • G = 0 ↔ A = (-Λ) • G := by
    rw [neg_smul, add_eq_zero_iff_eq_neg]
  refine (key (g.einsteinTensor cov x) (g x).toBilinForm).trans ?_
  rw [g.einsteinTensor_eq_iff cov hd, map_smul, LinearMap.BilinForm.traceOf_self,
    TauCeti.finrank_tangentSpace, smul_eq_mul]
  refine Eq.congr_right ?_
  ext u v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The **vacuum Einstein equations** `G + Λ g = 0` with cosmological constant `Λ`, for a `C¹`
connection and a nondegenerate metric `g` of any signature. -/
def IsVacuumEinstein (Λ : ℝ) : Prop :=
  ∀ x, g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0

theorem isVacuumEinstein_def (Λ : ℝ) :
    g.IsVacuumEinstein cov Λ ↔ ∀ x, g.einsteinTensor cov x + Λ • (g x).toBilinForm = 0 :=
  Iff.rfl

/-- In dimension `d ≠ 2`, the vacuum Einstein equations with cosmological constant `Λ` are
`Ric = (2 Λ / (d - 2)) g`. -/
theorem isVacuumEinstein_iff_ricciTensor_eq_smul (hd : finrank ℝ E ≠ 2) (Λ : ℝ) :
    g.IsVacuumEinstein cov Λ ↔
      ∀ x, cov.ricciTensor x = (2 * Λ / (finrank ℝ E - 2)) • (g x).toBilinForm :=
  forall_congr' fun x ↦ g.einsteinTensor_add_smul_eq_zero_iff cov hd Λ x

/-- In dimension `d ≠ 2`, the vacuum Einstein equations without cosmological constant say that the
connection is Ricci-flat. In dimension two they hold for the Levi-Civita connection of every
Riemannian metric, so there the two conditions differ. -/
theorem isVacuumEinstein_zero_iff (hd : finrank ℝ E ≠ 2) :
    g.IsVacuumEinstein cov 0 ↔ cov.IsRicciFlat := by
  simp [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov hd, cov.isRicciFlat_iff]

variable {cov}

/-- The Einstein tensor of a torsion-free connection compatible with a nondegenerate metric is a
symmetric bilinear form. -/
theorem IsMetricCompatible.einsteinTensor_isSymm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) :
    (g.einsteinTensor cov x).IsSymm :=
  g.einsteinTensor_isSymm cov (hcov.ricciTensor_isSymm hk ht x)

/-- The Einstein tensor of a torsion-free connection compatible with a nondegenerate metric is
symmetric. -/
theorem IsMetricCompatible.einsteinTensor_comm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M)
    (u v : TangentSpace I x) : g.einsteinTensor cov x u v = g.einsteinTensor cov x v u :=
  (hcov.einsteinTensor_isSymm hk ht x).eq u v

/-- A Ricci-flat connection has zero scalar curvature with respect to every nondegenerate
metric. -/
theorem scalarCurvature_eq_zero_of_isRicciFlat (h : cov.IsRicciFlat) (x : M) :
    g.scalarCurvature cov x = 0 := by
  rw [scalarCurvature_def, cov.isRicciFlat_iff.1 h x, map_zero]

/-- A Ricci-flat connection satisfies the vacuum Einstein equations without cosmological constant,
in every dimension and for every nondegenerate metric. -/
theorem isVacuumEinstein_zero_of_isRicciFlat (h : cov.IsRicciFlat) :
    g.IsVacuumEinstein cov 0 := fun x ↦ by
  ext u v
  simp [cov.isRicciFlat_iff.1 h x, g.scalarCurvature_eq_zero_of_isRicciFlat h]

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at a point, then `Ric = (d - 1) κ g` there. -/
theorem ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub {x : M} {κ : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    cov.ricciTensor x = ((finrank ℝ E - 1 : ℝ) * κ) • (g x).toBilinForm := by
  rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (κ • (g x).toBilinForm)
    fun u v w ↦ by simp [h, smul_sub, smul_smul], TauCeti.finrank_tangentSpace, smul_smul]

/-- If `R(u, v)w = κ (g(v, w) u - g(u, w) v)` at a point, then `S = d (d - 1) κ` there. -/
theorem scalarCurvature_eq_of_curvatureTensor_eq_smul_apply_sub {x : M} {κ : ℝ}
    (h : ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.scalarCurvature cov x = finrank ℝ E * (finrank ℝ E - 1) * κ := by
  rw [g.scalarCurvature_eq_of_ricciTensor_eq_smul cov
    (g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub h), mul_assoc]

/-- A nondegenerate metric of constant curvature `κ` in dimension `d` solves the vacuum Einstein
equations with cosmological constant `κ (d - 1) (d - 2) / 2`. -/
theorem isVacuumEinstein_of_curvatureTensor_eq_smul_apply_sub {κ : ℝ}
    (h : ∀ x (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.IsVacuumEinstein cov (κ * ((finrank ℝ E - 1) * (finrank ℝ E - 2)) / 2) := by
  rw [isVacuumEinstein_def]
  intro x
  rw [einsteinTensor_def, g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub (h x),
    g.scalarCurvature_eq_of_curvatureTensor_eq_smul_apply_sub (h x)]
  module

end Contraction

section Smooth

variable [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The scalar curvature of a smooth connection with respect to a `C^k` nondegenerate metric is
`C^n` for every `n ≤ k` that is at most `∞`. -/
theorem contMDiff_scalarCurvature {n : ℕ∞ω} (hn : n ≤ k) (hn' : n ≤ ∞) :
    ContMDiff I 𝓘(ℝ) n (g.scalarCurvature cov) := by
  simpa only [← scalarCurvature_def, LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] using
    g.contMDiff_traceOf hn (cov.contMDiff_ricciTensor.of_le hn')

/-- If the Ricci tensor of a smooth connection is `a g` near `x`, for a `C^k` nondegenerate metric
`g`, then `a` is `C^n` at `x` for every `n ≤ k` that is at most `∞`: it is the scalar curvature
divided by the dimension, and in dimension zero every function is smooth. -/
theorem contMDiffAt_of_eventually_ricciTensor_eq_smul {n : ℕ∞ω} {a : M → ℝ} {x : M}
    (hn : n ≤ k) (hn' : n ≤ ∞)
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • (g y).toBilinForm) :
    ContMDiffAt I 𝓘(ℝ) n a x := by
  by_cases h0 : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.mp h0
    have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    exact contMDiff_of_discreteTopology.contMDiffAt
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast h0
  refine ((g.contMDiff_scalarCurvature cov hn hn').div_const
    (finrank ℝ E : ℝ)).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ha] with y hy
  rw [g.scalarCurvature_eq_of_ricciTensor_eq_smul cov hy, mul_div_cancel_left₀ _ hd]

end Smooth

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The scalar curvature of a Riemannian metric, regarded as a nondegenerate metric with a smooth
Levi-Civita connection, is its Riemannian scalar curvature. -/
theorem scalarCurvature_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : g.toNondegenerateMetric.IsLeviCivitaConnection cov) (x : M) :
    g.toNondegenerateMetric.scalarCurvature cov x = g.scalarCurvature x := by
  -- The two trace formulas are stated over `TangentSpace I x` and over `E`, which are equal by
  -- definition.
  exact (g.toNondegenerateMetric.scalarCurvature_eq_trace_inverse_ricciTensor cov x).trans
    (g.scalarCurvature_eq_trace_inverse_ricciTensor cov hcov x).symm

end Bundle.ContMDiffRiemannianMetric
