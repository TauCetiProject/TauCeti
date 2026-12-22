/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Archon Horizon (claude+codex), Axel Delaval, Chunlei Liu,
Jinxuan Chen, Wanxu Yang, Zekun Sheng, Yuxuan Liao, Jie Xu
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Det
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.LinearAlgebra.Matrix.Trace.NonsingularInverse

/-!
# Chart Gram matrices of a Riemannian metric

This file constructs the Gram matrix of the metric supplied by a `RiemannianBundle` instance in
the local frame induced by a tangent-bundle trivialization and proves that its entries and the
entries of its inverse are smooth on the trivialization base set. The construction uses
`Bundle.Trivialization.localFrame` and `Bundle.Trivialization.basisAt`, so it applies unchanged
when the model space has dimension zero.

The Gram-matrix and inverse-matrix declarations are adapted from stages 1--5 of the Apache-2.0
Poincare-Conjecture source file
`DoCarmoLib/Riemannian/TensorBundle/MusicalIso.lean`, revision
`24f32e4d600878bfaac6bc2f2f9324175571c321`. That source uses an explicit metric and a custom
chart frame; here the metric supplied by Mathlib's `RiemannianBundle` instance and its local-frame
API replace them.

## Main definitions and results

* `Riemannian.Tensor.chartLocalFrame` and `Riemannian.Tensor.chartLocalFrame_def`: the frame
  induced by the tangent trivialization at a chart centre and `Module.finBasis`, and its
  identification with that trivialization's local frame.
* `Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame`: on the base set, the frame is the
  basis of the tangent space given by the trivialization.
* `Riemannian.Tensor.coe_map_linearEquivAt_symm_eq_chartLocalFrame`: on the base set, the frame
  is the basis of the model space carried to the tangent space by the inverse trivialization.
* `Riemannian.Tensor.chartLocalFrame_eq_symmL`: the frame is the inverse trivialization applied to
  the basis of the model space.
* `Riemannian.Tensor.mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame`: the
  derivative of the inverse chart sends the reindexed basis of the model space to the frame.
* `Riemannian.Tensor.mvfderiv_chartLocalFrame`: on a boundaryless manifold, differentiating along
  the frame is taking coordinate partial derivatives in the chart.
* `Riemannian.Tensor.contMDiffAt_chartLocalFrame` and
  `Riemannian.Tensor.mdifferentiableAt_chartLocalFrame`: smoothness and differentiability of the
  frame.
* `Riemannian.Tensor.chartGramMatrix`: the metric Gram matrix in this frame.
* `Riemannian.Tensor.chartGramMatrix_eq_toMatrix`: on the base set, it is the matrix of the fiber
  inner product in the basis given by the trivialization.
* `Riemannian.Tensor.gram_basisAt_finBasis_reindex`: it is the Gram matrix of the basis of the
  tangent space given by the trivialization and a reindexing of the basis of the model space.
* `Riemannian.Tensor.chartMetricForm`, `Riemannian.Tensor.chartMetricForm_apply` and
  `Riemannian.Tensor.toMatrix_chartMetricForm`: the
  metric read in the chart as a bilinear form on the model space, whose matrix in
  `Module.finBasis ℝ E` is the chart Gram matrix at every point.
* `Riemannian.Tensor.posDef_chartGramMatrix`: positive-definiteness on the base set.
* `Riemannian.Tensor.chartGramMatrix_det_pos`: strict positivity of its determinant there.
* `Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry`: smoothness of Gram-matrix entries.
* `Riemannian.Tensor.chartInvGramMatrix`: the inverse Gram matrix.
* `Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry`: smoothness of inverse entries.
* `Riemannian.Tensor.chartDualFrame`: the metric-dual chart frame, identified with the dual
  basis on the chart domain by `Riemannian.Tensor.dualBasis_basisAt_eq_chartDualFrame`.
* `Riemannian.Tensor.metricTrace_eq_sum_chartInvGramMatrix`: on the chart domain, the metric
  trace of a (vector-valued) bilinear map is the contraction `gⁱʲ B(eᵢ, eⱼ)` in the chart-local
  frame.
* `Riemannian.Tensor.metricTrace_eq_sum_chartDualFrame` and
  `Riemannian.Tensor.eventually_metricTrace_eq_sum_chartDualFrame`: equivalently, it is
  `∑ᵢ B(Fᵢ, Dᵢ)`, the chart-local frame paired with its metric-dual frame, pointwise on the
  chart domain and locally near any point of it.
* `Riemannian.Tensor.inner_chartDualFrame` and
  `Riemannian.Tensor.sum_inner_chartDualFrame_smul`: duality and vector expansion in the frames.
* `Riemannian.Tensor.contMDiffAt_chartDualFrame` and
  `Riemannian.Tensor.mdifferentiableAt_chartDualFrame`: regularity and differentiability of the
  metric-dual frame.
* `Riemannian.Tensor.mvfderiv_chartGramMatrix_apply`,
  `Riemannian.Tensor.mvfderiv_det_chartGramMatrix`: the derivatives of the Gram matrix and of its
  determinant for a metric-compatible connection, `dG = Pᵀ G + G P` and
  `d (det G) = 2 det G trace P`, where `P` is the matrix of the connection form in the chart frame.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 2.
* Poincare-Conjecture, `DoCarmoLib/Riemannian/TensorBundle/MusicalIso.lean`, stages 1--5,
  revision `24f32e4d600878bfaac6bc2f2f9324175571c321` (Apache-2.0).

-/

noncomputable section
public section

open Bundle FiberBundle Manifold Set
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian
namespace Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The chart-local frame obtained from the tangent-bundle trivialization centred at `α` and
the chosen `Module.finBasis` basis of the model space. Outside the trivialization base set it has
Mathlib's standard junk value `0`. -/
def chartLocalFrame (α : M) :
    Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x :=
  (trivializationAt E (TangentSpace I) α).localFrame (Module.finBasis ℝ E)

/-- The chart-local frame is the local frame of the tangent trivialization at `α` for the
`Module.finBasis` basis. This unfolds `Riemannian.Tensor.chartLocalFrame` outside the module where
it is defined. -/
theorem chartLocalFrame_def (α : M) :
    chartLocalFrame (I := I) α =
      (trivializationAt E (TangentSpace I) α).localFrame (Module.finBasis ℝ E) := (rfl)

/-- On the chart source, the local frame agrees with the basis supplied by the tangent
trivialization. The source membership is the simplified form of the trivialization base set. -/
@[simp]
theorem chartLocalFrame_apply_of_mem_chart_source (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    chartLocalFrame (I := I) α i x =
      (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E)
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) i := by
  simpa only [chartLocalFrame, TangentBundle.trivializationAt_baseSet] using
    (trivializationAt E (TangentSpace I) α).localFrame_apply_of_mem_baseSet
      (Module.finBasis ℝ E) (i := i) (by
        simpa only [TangentBundle.trivializationAt_baseSet] using hx)

/-- On the trivialization base set, the basis of the tangent space given by the trivialization at
`α`, reindexed along `σ`, is the reindexed chart-local frame. -/
theorem coe_basisAt_reindex_eq_chartLocalFrame {ι : Type*} (σ : Fin (Module.finrank ℝ E) ≃ ι)
    (α : M) {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ⇑(((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx).reindex σ) =
      fun i ↦ chartLocalFrame (I := I) α (σ.symm i) x := by
  funext i
  rw [Module.Basis.reindex_apply, chartLocalFrame_apply_of_mem_chart_source α
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)]

/-- On the trivialization base set, the reindexed `Module.finBasis` basis of the model space,
carried to the tangent space by the inverse of the trivialization at `α`, is the reindexed
chart-local frame. -/
theorem coe_map_linearEquivAt_symm_eq_chartLocalFrame {ι : Type*}
    (σ : Fin (Module.finrank ℝ E) ≃ ι) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ⇑(((Module.finBasis ℝ E).reindex σ).map
        ((trivializationAt E (TangentSpace I) α).linearEquivAt (R := ℝ) x hx).symm) =
      fun i ↦ chartLocalFrame (I := I) α (σ.symm i) x := by
  rw [← coe_basisAt_reindex_eq_chartLocalFrame σ α hx, Trivialization.basisAt]
  funext i
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    Module.Basis.map_apply]

/-- The chart-local frame is the inverse tangent trivialization at `α` applied to the
`Module.finBasis` basis of the model space. Both sides vanish off the trivialization base set, so
no membership hypothesis is needed. -/
theorem chartLocalFrame_eq_symmL (α x : M) (i : Fin (Module.finrank ℝ E)) :
    chartLocalFrame (I := I) α i x =
      (trivializationAt E (TangentSpace I) α).symmL ℝ x (Module.finBasis ℝ E i) := by
  rw [chartLocalFrame_def, TauCeti.Manifold.symmL_basis_eq_localFrame]

/-- In the chart at `α`, the derivative of the inverse chart sends the reindexed
`Module.finBasis` basis of the model space to the reindexed chart-local frame. -/
theorem mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame {ι : Type*}
    (σ : Fin (Module.finrank ℝ E) ≃ ι) (α : M) {y : E} (hy : y ∈ (extChartAt I α).target)
    (i : ι) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) y
        ((Module.finBasis ℝ E).reindex σ i) =
      chartLocalFrame (I := I) α (σ.symm i) ((extChartAt I α).symm y) := by
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hx,
    (extChartAt I α).right_inv hy, Module.Basis.reindex_apply]
  -- The two sides differ only in the base point named in the type of the tangent space.
  rfl

/-- Each member of `chartLocalFrame` is `C^n` on the tangent-trivialization base set. -/
theorem contMDiffOn_chartLocalFrame {n : ℕ∞ω} [IsManifold I (n + 1) M]
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
      (fun x ↦ TotalSpace.mk' E x (chartLocalFrame (I := I) α i x))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
    (n := n) (Module.finBasis ℝ E) i

/-- Each member of `chartLocalFrame α` is `C^n` at the base point `α`. -/
theorem contMDiffAt_chartLocalFrame {n : ℕ∞ω} [IsManifold I (n + 1) M]
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun x ↦ TotalSpace.mk' E x (chartLocalFrame (I := I) α i x)) α :=
  (contMDiffOn_chartLocalFrame α i).contMDiffAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds (by simp))

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Gram matrix of `chartLocalFrame α` for the fiber inner product supplied by the
`RiemannianBundle` instance at `x`. Its entries are the coordinate metric coefficients used in
do Carmo, *Riemannian Geometry*, Chapter 2. -/
def chartGramMatrix (α : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.gram ℝ fun i ↦ chartLocalFrame (I := I) α i x

/-- An entry of the chart Gram matrix is the inner product of the corresponding frame vectors. -/
@[simp]
theorem chartGramMatrix_apply (α : M) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix (I := I) α x i j =
      inner ℝ (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x) := (rfl)

/-- The chart Gram matrix, reindexed along `σ`, is the Gram matrix of the basis of the tangent
space given by the trivialization at `α` and the reindexed basis `Module.finBasis ℝ E`. -/
theorem gram_basisAt_finBasis_reindex {ι : Type*} (σ : Fin (Module.finrank ℝ E) ≃ ι) (α : M)
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    Matrix.gram ℝ ((trivializationAt E (TangentSpace I) α).basisAt
      ((Module.finBasis ℝ E).reindex σ) hx) =
      (chartGramMatrix (I := I) α x).submatrix σ.symm σ.symm := by
  ext i j
  simp [Matrix.gram_apply, TauCeti.Manifold.basisAt_apply, chartLocalFrame_eq_symmL]

/-- On the chart domain, the Gram matrix at `α` is the matrix of the inner product in the basis
of the tangent space given by the trivialization at `α`. -/
theorem chartGramMatrix_eq_toMatrix (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartGramMatrix (I := I) α x = LinearMap.BilinForm.toMatrix
      ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx)
      (innerₗ (TangentSpace I x)) := by
  ext i j
  have hx' : x ∈ (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  simp only [chartGramMatrix_apply, chartLocalFrame_apply_of_mem_chart_source α hx',
    LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply]

/-- The metric at `x`, read in the coordinates of the tangent trivialization at `α`: the bilinear
form on the model space `E` pulled back along the inverse trivialization at `x`. -/
def chartMetricForm (α x : M) : LinearMap.BilinForm ℝ E :=
  (innerₗ (TangentSpace I x)).compl₁₂
    ((trivializationAt E (TangentSpace I) α).symmL ℝ x).toLinearMap
    ((trivializationAt E (TangentSpace I) α).symmL ℝ x).toLinearMap

omit [FiniteDimensional ℝ E] in
/-- The metric read in the chart pairs two vectors of the model space through the inner product of
their images under the inverse trivialization. -/
@[simp]
theorem chartMetricForm_apply (α x : M) (u v : E) :
    chartMetricForm (I := I) α x u v =
      inner ℝ ((trivializationAt E (TangentSpace I) α).symmL ℝ x u)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x v) := (rfl)

/-- At every point, including outside the chart domain, the chart Gram matrix is the matrix of
the metric read in the chart, in the basis `Module.finBasis ℝ E`. -/
theorem toMatrix_chartMetricForm (α x : M) :
    LinearMap.BilinForm.toMatrix (Module.finBasis ℝ E) (chartMetricForm (I := I) α x) =
      chartGramMatrix (I := I) α x := by
  ext i j
  simp [chartLocalFrame_eq_symmL, LinearMap.BilinForm.toMatrix_apply]

/-- The Gram matrix of the chart-local frame is positive-definite on the tangent-trivialization
base set. -/
theorem posDef_chartGramMatrix (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (chartGramMatrix (I := I) α x).PosDef :=
  Matrix.posDef_gram_of_linearIndependent <|
    ((trivializationAt E (TangentSpace I) α).isLocalFrameOn_localFrame_baseSet
      I 0 (Module.finBasis ℝ E)).linearIndependent hx

/-- The determinant of the chart Gram matrix is nonnegative, including outside the chart domain. -/
theorem chartGramMatrix_det_nonneg (α x : M) :
    0 ≤ (chartGramMatrix (I := I) α x).det :=
  (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- The determinant of the chart Gram matrix is strictly positive on the tangent-trivialization
base set. -/
theorem chartGramMatrix_det_pos (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    0 < (chartGramMatrix (I := I) α x).det :=
  (posDef_chartGramMatrix (I := I) α hx).det_pos

/-- Smoothness of a matrix determinant follows from smoothness of all matrix entries. -/
private lemma contMDiffOn_matrix_det_of_entries
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
    {n : ℕ∞ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : X → Matrix ι ι ℝ} {s : Set X}
    (hA : ∀ i j, ContMDiffOn IB 𝓘(ℝ) n (fun x ↦ A x i j) s) :
    ContMDiffOn IB 𝓘(ℝ) n (fun x ↦ (A x).det) s := by
  classical
  have hexp :
      (fun x : X ↦ (A x).det) =
        fun x : X ↦ ∑ σ : Equiv.Perm ι,
          (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum fun σ _ ↦ ?_
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  refine contMDiffOn_finsetProd fun i _ ↦ ?_
  exact hA (σ i) i

section Smooth

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- Every entry of the chart Gram matrix is `C^n` on the tangent-trivialization base set. -/
theorem contMDiffOn_chartGramMatrix_entry
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ chartGramMatrix (I := I) α x i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  exact ContMDiffOn.inner_bundle (IB := I) (n := n) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
    (contMDiffOn_chartLocalFrame (I := I) (n := n) α i)
    (contMDiffOn_chartLocalFrame (I := I) (n := n) α j)

/-- The determinant of the coordinate metric is `C^n` on the tangent-trivialization base set. -/
theorem contMDiffOn_chartGramMatrix_det (α : M) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (chartGramMatrix (I := I) α x).det)
      (trivializationAt E (TangentSpace I) α).baseSet :=
  contMDiffOn_matrix_det_of_entries (contMDiffOn_chartGramMatrix_entry α)

/-- Every adjugate entry of the chart Gram matrix is `C^n` on the tangent-trivialization base
set. -/
private lemma contMDiffOn_adjugate_chartGramMatrix_entry
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) n
      (fun x : M ↦ (chartGramMatrix (I := I) α x).adjugate i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hexp :
      (fun x : M ↦ (chartGramMatrix (I := I) α x).adjugate i j) =
        fun x : M ↦ ((chartGramMatrix (I := I) α x).updateRow j
          (Pi.single i (1 : ℝ))).det := by
    funext x
    exact Matrix.adjugate_apply _ _ _
  rw [hexp]
  apply contMDiffOn_matrix_det_of_entries
  intro k l
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contMDiffOn_const
  · simp only [Matrix.updateRow_apply, hkj, ite_false]
    exact contMDiffOn_chartGramMatrix_entry (I := I) (n := n) α k l

end Smooth

/-- The inverse coordinate-metric matrix from do Carmo, *Riemannian Geometry*, Chapter 2. On the
tangent-trivialization base set this is the inverse of a positive-definite matrix. -/
def chartInvGramMatrix (α : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  (chartGramMatrix (I := I) α x)⁻¹

/-- The inverse coordinate-metric matrix is the matrix inverse of the chart Gram matrix. This
unfolds `Riemannian.Tensor.chartInvGramMatrix` outside the module where it is defined. -/
theorem chartInvGramMatrix_def (α x : M) :
    chartInvGramMatrix (I := I) α x = (chartGramMatrix (I := I) α x)⁻¹ := (rfl)

/-- The frame metric-dual to the chart-local frame at `α`: `Dᵢ = ∑ⱼ (G⁻¹)ᵢⱼ Fⱼ`, where `G` is the
Gram matrix of the chart-local frame `Fᵢ`. -/
def chartDualFrame (α : M) (i : Fin (Module.finrank ℝ E)) :
    (y : M) → TangentSpace I y :=
  fun y ↦ ∑ j, chartInvGramMatrix (I := I) α y i j • chartLocalFrame (I := I) α j y

/-- A metric-dual chart vector is the inverse-Gram linear combination of chart-frame vectors. -/
theorem chartDualFrame_apply (α : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    chartDualFrame (I := I) α i y =
      ∑ j, chartInvGramMatrix (I := I) α y i j • chartLocalFrame (I := I) α j y := (rfl)

/-- On the tangent-trivialization base set, the metric dual basis is the metric-dual chart frame. -/
theorem dualBasis_basisAt_eq_chartDualFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    LinearMap.BilinForm.dualBasis (innerₗ (TangentSpace I y)) TauCeti.nondegenerate_inner
      ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy) i =
      chartDualFrame (I := I) α i y := by
  have hgram : Matrix.gram ℝ
      ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy) =
      chartGramMatrix (I := I) α y := by
    simpa using gram_basisAt_finBasis_reindex (I := I) (Equiv.refl _) α hy
  rw [Module.Basis.dualBasis_innerₗ_eq_sum, hgram, ← chartInvGramMatrix_def,
    chartDualFrame_apply]
  simp only [chartLocalFrame_eq_symmL, TauCeti.Manifold.basisAt_apply]

/-- On the chart source, the inverse Gram matrix is a left inverse. -/
@[simp]
theorem chartInvGramMatrix_mul_chartGramMatrix (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartInvGramMatrix (I := I) α x * chartGramMatrix (I := I) α x = 1 := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hdet_unit : IsUnit (chartGramMatrix (I := I) α x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (chartGramMatrix_det_pos (I := I) α hx'))
  unfold chartInvGramMatrix
  exact Matrix.nonsing_inv_mul _ hdet_unit

/-- On the chart source, the inverse Gram matrix is a right inverse. -/
@[simp]
theorem chartGramMatrix_mul_chartInvGramMatrix (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartGramMatrix (I := I) α x * chartInvGramMatrix (I := I) α x = 1 := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hdet_unit : IsUnit (chartGramMatrix (I := I) α x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (chartGramMatrix_det_pos (I := I) α hx'))
  unfold chartInvGramMatrix
  exact Matrix.mul_nonsing_inv _ hdet_unit

/-- On the chart domain, the metric trace of a bilinear map `B` with values in a real vector space
`N` is `∑ᵢ B(Fᵢ, Dᵢ)`, where `Fᵢ` is the chart-local frame at `α` and `Dᵢ` its metric-dual frame. -/
theorem metricTrace_eq_sum_chartDualFrame (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) {N : Type*} [AddCommMonoid N] [Module ℝ N]
    (B : LinearMap.BilinMap ℝ (TangentSpace I x) N) :
    LinearMap.BilinMap.metricTrace B =
      ∑ i, B (chartLocalFrame (I := I) α i x) (chartDualFrame (I := I) α i x) := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [LinearMap.BilinMap.metricTrace_eq_sum_dualBasis _
    ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx')]
  simp only [dualBasis_basisAt_eq_chartDualFrame, chartLocalFrame_apply_of_mem_chart_source α hx]

/-- Near a point `x` of the chart domain, the metric trace of a family of bilinear maps `B` with
values in a family of real vector spaces `N` is `∑ᵢ B(Fᵢ, Dᵢ)`, where `Fᵢ` is the chart-local
frame at `α` and `Dᵢ` its metric-dual frame. -/
theorem eventually_metricTrace_eq_sum_chartDualFrame (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) {N : M → Type*}
    [∀ y, AddCommMonoid (N y)] [∀ y, Module ℝ (N y)]
    (B : Π y : M, LinearMap.BilinMap ℝ (TangentSpace I y) (N y)) :
    ∀ᶠ y in 𝓝 x, LinearMap.BilinMap.metricTrace (B y) =
      ∑ i, B y (chartLocalFrame (I := I) α i y) (chartDualFrame (I := I) α i y) := by
  filter_upwards [(chartAt H α).open_source.mem_nhds hx] with y hy
  exact metricTrace_eq_sum_chartDualFrame α hy (B y)

/-- On the chart domain, the metric trace of a bilinear map `B` with values in a real vector space
`N` is the contraction `gⁱʲ B(eᵢ, eⱼ)` of its coefficients in the chart-local frame `eᵢ` at `α`
against the inverse Gram matrix. The frame need not be orthonormal. -/
theorem metricTrace_eq_sum_chartInvGramMatrix (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) {N : Type*} [AddCommMonoid N] [Module ℝ N]
    (B : LinearMap.BilinMap ℝ (TangentSpace I x) N) :
    LinearMap.BilinMap.metricTrace B = ∑ i, ∑ j, chartInvGramMatrix (I := I) α x i j •
      B (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x) := by
  rw [metricTrace_eq_sum_chartDualFrame α hx B]
  simp only [chartDualFrame_apply, map_sum, map_smul]

/-- On the chart domain, the dual frame pairs with the chart-local frame to the identity
matrix. -/
theorem inner_chartDualFrame (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (i j : Fin (Module.finrank ℝ E)) :
    inner ℝ (chartDualFrame (I := I) α i y) (chartLocalFrame (I := I) α j y) =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun (chartInvGramMatrix_mul_chartGramMatrix (I := I) α hy) i) j
  simp only [Matrix.mul_apply, chartGramMatrix_apply, Matrix.one_apply] at h
  simp only [chartDualFrame_apply, sum_inner, real_inner_smul_left, h]

/-- On the chart domain, every tangent vector expands in the chart-local frame with the dual
frame giving its coefficients, and in the dual frame with the chart-local frame giving its
coefficients. -/
theorem sum_inner_chartDualFrame_smul (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (w : TangentSpace I y) :
    ∑ j, inner ℝ (chartDualFrame (I := I) α j y) w • chartLocalFrame (I := I) α j y = w ∧
      ∑ j, inner ℝ (chartLocalFrame (I := I) α j y) w • chartDualFrame (I := I) α j y = w := by
  have hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
  have hb (i : Fin (Module.finrank ℝ E)) : b i = chartLocalFrame (I := I) α i y :=
    (chartLocalFrame_apply_of_mem_chart_source (I := I) α hy i).symm
  have hdual (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartDualFrame (I := I) α i y) (b j) = if i = j then 1 else 0 := by
    rw [hb]
    exact inner_chartDualFrame α hy i j
  constructor
  · -- Both sides have the same coefficients in the basis `b`.
    conv_rhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hb]
    congr 1
    conv_lhs => rw [← b.sum_repr w]
    simp only [inner_sum, real_inner_smul_right, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · -- Both sides have the same inner products with the basis `b`.
    refine InnerProductSpace.ext_inner_right_basis b fun k ↦ ?_
    simp only [hb, sum_inner, real_inner_smul_left, inner_chartDualFrame α hy, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, real_inner_comm w]

section Smooth

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- Every entry of the inverse chart Gram matrix is `C^n` on the tangent-trivialization base set. -/
theorem contMDiffOn_chartInvGramMatrix_entry
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) n (fun x : M ↦ chartInvGramMatrix (I := I) α x i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hcongr : ∀ x ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      chartInvGramMatrix (I := I) α x i j =
        ((chartGramMatrix (I := I) α x).det)⁻¹ *
          (chartGramMatrix (I := I) α x).adjugate i j := by
    intro x _
    unfold chartInvGramMatrix
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have hdet_smooth := contMDiffOn_matrix_det_of_entries
    (fun k l ↦ contMDiffOn_chartGramMatrix_entry (I := I) (n := n) α k l)
  refine ContMDiffOn.congr (ContMDiffOn.mul (hdet_smooth.inv₀ ?_) ?_) hcongr
  · intro x hx
    exact ne_of_gt (chartGramMatrix_det_pos (I := I) α hx)
  · exact contMDiffOn_adjugate_chartGramMatrix_entry (I := I) α i j

/-- Each metric-dual chart vector is `C^n` at every point of the tangent-trivialization base set. -/
theorem contMDiffAt_chartDualFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun z ↦ TotalSpace.mk' E z (chartDualFrame (I := I) α i z)) y := by
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy
  simp only [chartDualFrame_apply]
  exact ContMDiffAt.sum_section fun j _ ↦
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := n) α i j).contMDiffAt hU).smul_section
      ((contMDiffOn_chartLocalFrame (I := I) (n := n) α j).contMDiffAt hU)

end Smooth

end Tensor
end Riemannian

namespace Riemannian
namespace Tensor

section Derivative

/-! The derivative formulas assume a `C²` manifold; the `C¹` structure that the chart frame and
the Gram matrix ask for is derived from it. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Each member of `chartLocalFrame α` is differentiable at every point of the
tangent-trivialization base set. -/
theorem mdifferentiableAt_chartLocalFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (chartLocalFrame (I := I) α i)) y := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  exact ((contMDiffOn_chartLocalFrame (n := 1) α i).contMDiffAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
      one_ne_zero

/-- Each metric-dual chart vector is differentiable at every point of the tangent-trivialization
base set. -/
theorem mdifferentiableAt_chartDualFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (chartDualFrame (I := I) α i)) y := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  exact (contMDiffAt_chartDualFrame (n := 1) α hy i).mdifferentiableAt one_ne_zero

/-- **The derivative of the chart metric.** For a connection `∇` compatible with the metric, the
derivative along `v` of the metric coefficient `gᵢⱼ = ⟪eᵢ, eⱼ⟫` in the chart frame at `α` is
`⟪∇ᵥ eᵢ, eⱼ⟫ + ⟪eᵢ, ∇ᵥ eⱼ⟫`. -/
theorem mvfderiv_chartGramMatrix_apply
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (α : M) {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TangentSpace I y) (i j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (fun z ↦ chartGramMatrix (I := I) α z i j) y v =
      inner ℝ (cov (chartLocalFrame (I := I) α i) y v) (chartLocalFrame (I := I) α j y) +
        inner ℝ (chartLocalFrame (I := I) α i y) (cov (chartLocalFrame (I := I) α j) y v) := by
  have := hcov.mvfderiv_inner_eq (extend E v)
    (mdifferentiableAt_chartLocalFrame (I := I) α hy i)
    (mdifferentiableAt_chartLocalFrame (I := I) α hy j)
  simpa only [extend_apply_self, chartGramMatrix_apply] using this

/-- **The derivative of the Gram determinant.** For a connection `∇` compatible with the metric,
the derivative along `v` of the determinant of the chart Gram matrix at `α` is `2 det G` times the
trace `∑ₖ (∇ᵥ eₖ)ᵏ` of the connection form in the chart frame. -/
theorem mvfderiv_det_chartGramMatrix
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (α : M) {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ (chartGramMatrix (I := I) α z).det) y v =
      2 * (chartGramMatrix (I := I) α y).det *
        ∑ k, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (cov (chartLocalFrame (I := I) α k) y v) := by
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  let G := chartGramMatrix (I := I) α y
  -- The matrix `P` of the connection form along `v`: `∇ᵥ eᵢ = ∑ₖ Pₖᵢ eₖ`.
  let P : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun k i ↦ e.localFrameCoeff I b k y (cov (chartLocalFrame (I := I) α i) y v)
  have hexp (i : Fin (Module.finrank ℝ E)) :
      cov (chartLocalFrame (I := I) α i) y v = ∑ k, P k i • chartLocalFrame (I := I) α k y := by
    simpa [P, chartLocalFrame_def] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
        (s := fun _ ↦ cov (chartLocalFrame (I := I) α i) y v) hy
  -- Metric compatibility says `dG = Pᵀ G + G P`.
  have hdG : (Matrix.of fun i j ↦ mvfderiv I (fun z ↦ chartGramMatrix (I := I) α z i j) y v) =
      Pᵀ * G + G * P := by
    ext i j
    rw [Matrix.of_apply, mvfderiv_chartGramMatrix_apply hcov α hy v i j, hexp i, hexp j,
      sum_inner, inner_sum]
    simp [Matrix.mul_apply, G, inner_smul_left, inner_smul_right, mul_comm]
  have hGdet : IsUnit G.det := (chartGramMatrix_det_pos α hy).ne'.isUnit
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ) (fun z ↦ chartGramMatrix (I := I) α z i j) y :=
    ((contMDiffOn_chartGramMatrix_entry (n := 1) α i j).contMDiffAt
      (e.open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  -- Jacobi's formula: `d (det G) = det G * trace (G⁻¹ (Pᵀ G + G P)) = 2 det G * trace P`.
  rw [TauCeti.mvfderiv_det_apply hentry hGdet, hdG,
    Matrix.trace_nonsing_inv_mul_transpose_mul_add_mul hGdet]
  simp [P, Matrix.trace, e, b, mul_assoc, mul_left_comm]

end Derivative

end Tensor
end Riemannian
