/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bundled coordinate metric jets

The bundled two-jet stores the metric matrix and its first and second derivatives.
Its Ricci trace agrees with the native Ricci tensor in a chart frame.
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold Riemannian.Tensor
open scoped BigOperators ContDiff Matrix.Norms.Frobenius Manifold Topology

namespace TauCeti.Manifold

variable {ι : Type*}

/-- A value and its first two spatial matrix-jet slots in one chart. -/
structure MetricTwoJet (ι : Type*) where
  /-- The metric coefficient matrix at the base point. -/
  value : Matrix (ι) (ι) ℝ
  /-- The first derivatives of the coefficient matrix in the chart directions. -/
  first : ι → Matrix (ι) (ι) ℝ
  /-- The second derivatives, with the outer derivative direction indexed first. -/
  second : ι → ι → Matrix (ι) (ι) ℝ

/-- The actual coordinate two-jet of a matrix coefficient field. -/
def coordinateMetricJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) (G : V → Matrix (ι) (ι) ℝ) (y : V) :
    MetricTwoJet ι :=
  { value := G y
    first := fun a i j ↦ fderiv ℝ (fun z ↦ G z i j) y (e a)
    second := fun a b i j ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) y (e a) }

section Projections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : ι → V) (G : V → Matrix ι ι ℝ) (y : V)

/-- The value of a coordinate metric jet is the original matrix at the base point. -/
@[simp] theorem coordinateMetricJet_value : (coordinateMetricJet e G y).value = G y := by
  simp only [coordinateMetricJet]

/-- The first slot is the first entrywise derivative in the given direction. -/
@[simp] theorem coordinateMetricJet_first (a i j : ι) :
    (coordinateMetricJet e G y).first a i j = fderiv ℝ (fun z ↦ G z i j) y (e a) := by
  simp only [coordinateMetricJet]

/-- The second slot is the iterated entrywise derivative, outer direction first. -/
@[simp] theorem coordinateMetricJet_second (a b i j : ι) :
    (coordinateMetricJet e G y).second a b i j =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) y (e a) := by
  simp only [coordinateMetricJet]

end Projections

/-- The second derivatives of two identical metric entries agree. -/
theorem coordinateMetricJet_second_eq_swap_entries
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) {G : V → Matrix (ι) (ι) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm) (a b i j : ι) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second a b j i := by
  have heq : (fun z ↦ G z i j) =ᶠ[𝓝 y] fun z ↦ G z j i :=
    hG.mono fun z h ↦ h.apply j i
  have hfirst : (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ (fun w ↦ G w j i) z (e b) :=
    heq.fderiv.mono fun _ h ↦ congrArg (fun D : V →L[ℝ] ℝ ↦ D (e b)) h
  exact congrArg (fun D : V →L[ℝ] ℝ ↦ D (e a)) hfirst.fderiv_eq

/-- The second coordinate derivatives of a twice differentiable metric entry commute. -/
theorem coordinateMetricJet_second_eq_swap_directions
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) {G : V → Matrix (ι) (ι) ℝ} {y : V} {i j : ι}
    (hG : ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (a b : ι) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second b a i j := by
  simpa only [coordinateMetricJet] using
    TauCeti.fderiv_fderiv_apply_comm hG (by simp [minSmoothness_of_isRCLikeNormedField])
      (e b) (e a)

/-- Remove the second spatial jet while retaining the value and first jet. -/
def eraseSecondJet (q : MetricTwoJet ι) : MetricTwoJet ι :=
  { value := q.value, first := q.first, second := 0 }

/-- Erasing the second derivatives preserves the metric value. -/
@[simp] theorem eraseSecondJet_value (q : MetricTwoJet ι) :
    (eraseSecondJet q).value = q.value := by simp only [eraseSecondJet]

/-- Erasing the second derivatives preserves the first derivatives. -/
@[simp] theorem eraseSecondJet_first (q : MetricTwoJet ι) :
    (eraseSecondJet q).first = q.first := by simp only [eraseSecondJet]

/-- The erased jet has zero second derivatives. -/
@[simp] theorem eraseSecondJet_second (q : MetricTwoJet ι) :
    (eraseSecondJet q).second = 0 := by simp only [eraseSecondJet]

/-- The erased jet depends only on the metric value and first derivatives. -/
theorem eraseSecondJet_eq_of_value_eq_of_first_eq {q r : MetricTwoJet ι}
    (hvalue : q.value = r.value) (hfirst : q.first = r.first) :
    eraseSecondJet q = eraseSecondJet r := by
  cases q
  cases r
  simp only [eraseSecondJet, MetricTwoJet.mk.injEq]
  exact ⟨hvalue, hfirst, trivial⟩

variable [Fintype ι] [DecidableEq ι]

/-- First spatial derivative of the inverse metric, from `g * g⁻¹ = 1`. -/
def inverseFirst (q : MetricTwoJet ι) (a k l : ι) : ℝ :=
  -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l

/-- The inverse derivative is the negative contraction with two inverse metric factors. -/
theorem inverseFirst_def (q : MetricTwoJet ι) (a k l : ι) :
    inverseFirst q a k l = -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l := by
  simp only [inverseFirst]

/-- The coordinate Ricci tensor evaluated on a metric two-jet. -/
def ricciJet (q : MetricTwoJet ι) (i j : ι) : ℝ :=
  ∑ k, riemannOfJet q.value (fun a u v ↦ q.first a u v) (fun a b u v ↦ q.second a b u v) k i j k

/-- The Ricci jet is the trace of the curvature jet. -/
theorem ricciJet_def (q : MetricTwoJet ι) (i j : ι) :
    ricciJet q i j =
      ∑ k, riemannOfJet q.value (fun a u v ↦ q.first a u v)
        (fun a b u v ↦ q.second a b u v) k i j k := by
  simp only [ricciJet]

/-- The first inverse-metric derivative depends only on the first jet. -/
@[simp] theorem inverseFirst_eraseSecondJet
    (q : MetricTwoJet ι) (a i j : ι) :
    inverseFirst (eraseSecondJet q) a i j = inverseFirst q a i j := by
  simp only [inverseFirst, eraseSecondJet]


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : ι → V) {G : V → Matrix ι ι ℝ} {x : V}

/-- The first derivative of the inverse metric is the negative product of the inverse, the
metric derivative, and the inverse. -/
theorem fderiv_inverse_metric_entry
    (hG : DifferentiableAt ℝ G x) (hdet : (G x).det ≠ 0) (a k l : ι) :
    fderiv ℝ (fun z ↦ (G z)⁻¹ k l) x (e a) = inverseFirst (coordinateMetricJet e G x) a k l := by
  have h := hG.hasFDerivAt.matrix_inv hdet
  rw [h.differentiableAt.fderiv_matrix_entry]
  refine (congrArg (fun L : V →L[ℝ] Matrix (ι) (ι) ℝ ↦ L (e a) k l)
    h.fderiv).trans ?_
  -- Evaluate the composed derivative before expanding the matrix entries.
  change (-((ContinuousLinearMap.mulLeftRight ℝ _ (G x)⁻¹ (G x)⁻¹)
    (fderiv ℝ G x (e a)))) k l = _
  simp only [inverseFirst_def, coordinateMetricJet_value, coordinateMetricJet_first,
    Matrix.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hG.fderiv_matrix_entry,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end TauCeti.Manifold

namespace Module.Basis

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (b : Module.Basis ι ℝ V) {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- The matrix field of a bilinear-form field in a fixed model-space basis. -/
def metricMatrix (b : Module.Basis (ι) ℝ V) (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (z : V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ g z (b i) (b j)

/-- An entry of the metric matrix is the bilinear form applied to the two basis vectors. -/
@[simp] theorem metricMatrix_apply (g : V → V →L[ℝ] V →L[ℝ] ℝ) (z : V) (i j : ι) :
    b.metricMatrix g z i j = g z (b i) (b j) := by
  simp only [metricMatrix, Matrix.of_apply]

/-- The metric matrix is the bilinear-form matrix in the chosen basis. -/
theorem metricMatrix_eq_toMatrix₂ [Fintype ι] [DecidableEq ι]
    (g : V → V →L[ℝ] V →L[ℝ] ℝ) (z : V) :
    b.metricMatrix g z = LinearMap.toMatrix₂ b b (g z).toBilinForm := by
  ext i j
  rw [metricMatrix_apply, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]

/-- The matrix field is differentiable when the bilinear-form field is. -/
theorem differentiableAt_metricMatrix (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (metricMatrix b g) x := by
  let A : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.apply ℝ _ (b i))
  have hA : A ∘ g = metricMatrix b g := by
    funext z
    ext i j
    rw [metricMatrix_apply]
    rfl
  rw [← hA]
  let _ : AddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.addCommGroup
  exact ContinuousLinearMap.comp_differentiableAt
    (F := V →L[ℝ] V →L[ℝ] ℝ) (G := Matrix ι ι ℝ) A (f := g) hg

end Module.Basis

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  {x₀ y : M}

local notation "b" => Module.finBasis ℝ E
local notation "e" => trivializationAt E (TangentSpace I) x₀
local notation "χ" => extChartAt I x₀
local notation "G" => g.toNondegenerateMetric.chartMetric x₀

/-- The canonical chart Gram matrix is the matrix of the chart metric in the model basis. -/
theorem chartGramMatrix_eq_metricMatrix (hy : y ∈ (χ).source) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    chartGramMatrix (I := I) x₀ y = Module.Basis.metricMatrix b G (χ y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hbase : y ∈ (e).baseSet := by simpa using hy
  have hgram : Matrix.gram ℝ ((e).basisAt b hbase) = chartGramMatrix (I := I) x₀ y := by
    simpa using gram_basisAt_finBasis_reindex (Equiv.refl _) x₀ hbase
  rw [Module.Basis.metricMatrix_eq_toMatrix₂]
  exact hgram.symm.trans (g.gram_basisAt_eq_chartMetric b hy)

variable [T2Space M]

/-- The native Ricci tensor in the chart frame is the trace of the chart metric's curvature jet. -/
theorem ricciTensor_basisAt_eq_ricciJet (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : Fin (Module.finrank ℝ E)) :
    let hbase : y ∈ (e).baseSet := by simpa using hy
    let d := (e).basisAt b hbase
    g.ricciTensor y (d i) (d j) =
      ricciJet (coordinateMetricJet b (Module.Basis.metricMatrix b G) (χ y)) i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let hbase : y ∈ (e).baseSet := by simpa using hy
  let d := (e).basisAt b hbase
  dsimp only
  rw [ricciTensor_def, CovariantDerivative.ricciTensor_eq_sum _ y d (d i) (d j)]
  unfold ricciJet
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [coordinateMetricJet_value, coordinateMetricJet_first, coordinateMetricJet_second,
    Module.Basis.metricMatrix_apply, Module.Basis.metricMatrix_eq_toMatrix₂] using
      g.curvatureTensor_basisAt_repr_eq_riemannOfJet b hy hint k i j k

end Bundle.ContMDiffRiemannianMetric
